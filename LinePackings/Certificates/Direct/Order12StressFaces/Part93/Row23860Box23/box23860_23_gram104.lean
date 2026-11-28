module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box23.Bounds

/-! # Gram checks for row 23860 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_23_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram103_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
private def box23860_23_gram104_run0 : Option (Grid 12) := box23860_23_gram104_run0Rows.map Grid.ofRows
private theorem box23860_23_gram104_run0_eq : (box23860_23_gram103_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_23_gram104_run0 := by decide +kernel

private theorem box23860_23_gram104_run : box23860_23_gram103_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_23_gram104_run0 :=
  box23860_23_gram104_run0_eq

private def box23860_23_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram104_run0 0 0 0 5 (187753047391564) false).map Grid.toRows)
private def box23860_23_gram104_left : Option (Grid 12) := box23860_23_gram104_leftRows.map Grid.ofRows
private theorem box23860_23_gram104_left_eq : splitChild? row23860Orientation.signs box23860_23_gram104_run0 0 0 0 5 (187753047391564) false = box23860_23_gram104_left := by decide +kernel

private def box23860_23_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram104_run0 0 0 0 5 (187753047391564) true).map Grid.toRows)
private def box23860_23_gram104_right : Option (Grid 12) := box23860_23_gram104_rightRows.map Grid.ofRows
private theorem box23860_23_gram104_right_eq : splitChild? row23860Orientation.signs box23860_23_gram104_run0 0 0 0 5 (187753047391564) true = box23860_23_gram104_right := by decide +kernel

private def box23860_23_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram104_left.bind (run row23860Orientation.signs 2 0x73852150))).map Grid.toRows)
private def box23860_23_gram105_run0 : Option (Grid 12) := box23860_23_gram105_run0Rows.map Grid.ofRows
private theorem box23860_23_gram105_run0_eq : (box23860_23_gram104_left.bind (run row23860Orientation.signs 2 0x73852150)) = box23860_23_gram105_run0 := by decide +kernel

private theorem box23860_23_gram105_run : box23860_23_gram104_left.bind (run row23860Orientation.signs 2 0x73852150) = box23860_23_gram105_run0 :=
  box23860_23_gram105_run0_eq

private def box23860_23_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram105_run0 0 0 1 11 (125774854376433) false).map Grid.toRows)
private def box23860_23_gram105_left : Option (Grid 12) := box23860_23_gram105_leftRows.map Grid.ofRows
private theorem box23860_23_gram105_left_eq : splitChild? row23860Orientation.signs box23860_23_gram105_run0 0 0 1 11 (125774854376433) false = box23860_23_gram105_left := by decide +kernel

private def box23860_23_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram105_run0 0 0 1 11 (125774854376433) true).map Grid.toRows)
private def box23860_23_gram105_right : Option (Grid 12) := box23860_23_gram105_rightRows.map Grid.ofRows
private theorem box23860_23_gram105_right_eq : splitChild? row23860Orientation.signs box23860_23_gram105_run0 0 0 1 11 (125774854376433) true = box23860_23_gram105_right := by decide +kernel

private def box23860_23_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram105_left.bind (run row23860Orientation.signs 17 0x21303210605221b06540b26164b021b06052b2614251405161b554b1b05121303210))).map Grid.toRows)
private def box23860_23_gram106_run0 : Option (Grid 12) := box23860_23_gram106_run0Rows.map Grid.ofRows
private theorem box23860_23_gram106_run0_eq : (box23860_23_gram105_left.bind (run row23860Orientation.signs 17 0x21303210605221b06540b26164b021b06052b2614251405161b554b1b05121303210)) = box23860_23_gram106_run0 := by decide +kernel

private theorem box23860_23_gram106_run : box23860_23_gram105_left.bind (run row23860Orientation.signs 17 0x21303210605221b06540b26164b021b06052b2614251405161b554b1b05121303210) = box23860_23_gram106_run0 :=
  box23860_23_gram106_run0_eq

private def box23860_23_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram106_run0 0 0 0 5 (177519014076492) false).map Grid.toRows)
private def box23860_23_gram106_left : Option (Grid 12) := box23860_23_gram106_leftRows.map Grid.ofRows
private theorem box23860_23_gram106_left_eq : splitChild? row23860Orientation.signs box23860_23_gram106_run0 0 0 0 5 (177519014076492) false = box23860_23_gram106_left := by decide +kernel

private def box23860_23_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram106_run0 0 0 0 5 (177519014076492) true).map Grid.toRows)
private def box23860_23_gram106_right : Option (Grid 12) := box23860_23_gram106_rightRows.map Grid.ofRows
private theorem box23860_23_gram106_right_eq : splitChild? row23860Orientation.signs box23860_23_gram106_run0 0 0 0 5 (177519014076492) true = box23860_23_gram106_right := by decide +kernel

private def box23860_23_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram106_left.bind (run row23860Orientation.signs 32 0x74a994a7978597a498b395b385b39562b3527532b2619231b3217321532194b091b061b0b96092609160742071206120b2104210321021b590b3b352605260427032b2614261b061b351b2514251b051405164b061b0b96032502150213053103210))).map Grid.toRows)
private def box23860_23_gram107_run0 : Option (Grid 12) := box23860_23_gram107_run0Rows.map Grid.ofRows
private theorem box23860_23_gram107_run0_eq : (box23860_23_gram106_left.bind (run row23860Orientation.signs 32 0x74a994a7978597a498b395b385b39562b3527532b2619231b3217321532194b091b061b0b96092609160742071206120b2104210321021b590b3b352605260427032b2614261b061b351b2514251b051405164b061b0b96032502150213053103210)) = box23860_23_gram107_run0 := by decide +kernel

private def box23860_23_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram107_run0.bind (run row23860Orientation.signs 17 0x74a994a7978597a498b395b385b39562b3527532b2619231b3217321532194b091b0))).map Grid.toRows)
private def box23860_23_gram107_run32 : Option (Grid 12) := box23860_23_gram107_run32Rows.map Grid.ofRows
private theorem box23860_23_gram107_run32_eq : (box23860_23_gram107_run0.bind (run row23860Orientation.signs 17 0x74a994a7978597a498b395b385b39562b3527532b2619231b3217321532194b091b0)) = box23860_23_gram107_run32 := by decide +kernel

private theorem box23860_23_gram107_run : box23860_23_gram106_left.bind (run row23860Orientation.signs 49 0x74a994a7978597a498b395b385b39562b3527532b2619231b3217321532194b091b061b0b96092609160742071206120b2104210321021b590b3b352605260427032b2614261b061b351b2514251b051405164b061b0b96032502150213053103210) = box23860_23_gram107_run32 :=
  run_from_eq row23860Orientation.signs 32 17 0x74a994a7978597a498b395b385b39562b3527532b2619231b3217321532194b091b061b0b96092609160742071206120b2104210321021b590b3b352605260427032b2614261b061b351b2514251b051405164b061b0b96032502150213053103210 box23860_23_gram107_run0_eq (box23860_23_gram107_run32_eq)

def box23860_23_gram107 : Tree 12 := .close 49 0x74a994a7978597a498b395b385b39562b3527532b2619231b3217321532194b091b061b0b96092609160742071206120b2104210321021b590b3b352605260427032b2614261b061b351b2514251b051405164b061b0b96032502150213053103210
private theorem box23860_23_gram107_checked : box23860_23_gram107.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram106_left = true :=
  Tree.checkToFrom_close_eq box23860_23_gram107_run (by decide +kernel)

private def box23860_23_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram106_right.bind (run row23860Orientation.signs 32 0x106363a96352a640a340a072a243a3b9a0b9a39494b0b9609460ba40a072a243a37260527032654164b061b04260321021b57385a243a3726052b261b3514351b051426042502150654053103210))).map Grid.toRows)
private def box23860_23_gram108_run0 : Option (Grid 12) := box23860_23_gram108_run0Rows.map Grid.ofRows
private theorem box23860_23_gram108_run0_eq : (box23860_23_gram106_right.bind (run row23860Orientation.signs 32 0x106363a96352a640a340a072a243a3b9a0b9a39494b0b9609460ba40a072a243a37260527032654164b061b04260321021b57385a243a3726052b261b3514351b051426042502150654053103210)) = box23860_23_gram108_run0 := by decide +kernel

private def box23860_23_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram108_run0.bind (run row23860Orientation.signs 7 0x106363a96352a640a340a072a243))).map Grid.toRows)
private def box23860_23_gram108_run32 : Option (Grid 12) := box23860_23_gram108_run32Rows.map Grid.ofRows
private theorem box23860_23_gram108_run32_eq : (box23860_23_gram108_run0.bind (run row23860Orientation.signs 7 0x106363a96352a640a340a072a243)) = box23860_23_gram108_run32 := by decide +kernel

private theorem box23860_23_gram108_run : box23860_23_gram106_right.bind (run row23860Orientation.signs 39 0x106363a96352a640a340a072a243a3b9a0b9a39494b0b9609460ba40a072a243a37260527032654164b061b04260321021b57385a243a3726052b261b3514351b051426042502150654053103210) = box23860_23_gram108_run32 :=
  run_from_eq row23860Orientation.signs 32 7 0x106363a96352a640a340a072a243a3b9a0b9a39494b0b9609460ba40a072a243a37260527032654164b061b04260321021b57385a243a3726052b261b3514351b051426042502150654053103210 box23860_23_gram108_run0_eq (box23860_23_gram108_run32_eq)

def box23860_23_gram108 : Tree 12 := .close 39 0x106363a96352a640a340a072a243a3b9a0b9a39494b0b9609460ba40a072a243a37260527032654164b061b04260321021b57385a243a3726052b261b3514351b051426042502150654053103210
private theorem box23860_23_gram108_checked : box23860_23_gram108.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram106_right = true :=
  Tree.checkToFrom_close_eq box23860_23_gram108_run (by decide +kernel)

def box23860_23_gram106 : Tree 12 := .split 17 0x21303210605221b06540b26164b021b06052b2614251405161b554b1b05121303210 0 5 (177519014076492) box23860_23_gram107 box23860_23_gram108
private theorem box23860_23_gram106_checked : box23860_23_gram106.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram105_left = true :=
  Tree.checkToFrom_split_eq box23860_23_gram106_run box23860_23_gram106_left_eq box23860_23_gram106_right_eq box23860_23_gram107_checked box23860_23_gram108_checked

private def box23860_23_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram105_right.bind (run row23860Orientation.signs 16 0x521021b5b261502121b0612021b5b26121b061b521b56052b261b05121303210))).map Grid.toRows)
private def box23860_23_gram109_run0 : Option (Grid 12) := box23860_23_gram109_run0Rows.map Grid.ofRows
private theorem box23860_23_gram109_run0_eq : (box23860_23_gram105_right.bind (run row23860Orientation.signs 16 0x521021b5b261502121b0612021b5b26121b061b521b56052b261b05121303210)) = box23860_23_gram109_run0 := by decide +kernel

private theorem box23860_23_gram109_run : box23860_23_gram105_right.bind (run row23860Orientation.signs 16 0x521021b5b261502121b0612021b5b26121b061b521b56052b261b05121303210) = box23860_23_gram109_run0 :=
  box23860_23_gram109_run0_eq

def box23860_23_gram109 : Tree 12 := .close 16 0x521021b5b261502121b0612021b5b26121b061b521b56052b261b05121303210
private theorem box23860_23_gram109_checked : box23860_23_gram109.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram105_right = true :=
  Tree.checkToFrom_close_eq box23860_23_gram109_run (by decide +kernel)

def box23860_23_gram105 : Tree 12 := .split 2 0x73852150 1 11 (125774854376433) box23860_23_gram106 box23860_23_gram109
private theorem box23860_23_gram105_checked : box23860_23_gram105.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram104_left = true :=
  Tree.checkToFrom_split_eq box23860_23_gram105_run box23860_23_gram105_left_eq box23860_23_gram105_right_eq box23860_23_gram106_checked box23860_23_gram109_checked

private def box23860_23_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram104_right.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23860_23_gram110_run0 : Option (Grid 12) := box23860_23_gram110_run0Rows.map Grid.ofRows
private theorem box23860_23_gram110_run0_eq : (box23860_23_gram104_right.bind (run row23860Orientation.signs 1 0x5310)) = box23860_23_gram110_run0 := by decide +kernel

private theorem box23860_23_gram110_run : box23860_23_gram104_right.bind (run row23860Orientation.signs 1 0x5310) = box23860_23_gram110_run0 :=
  box23860_23_gram110_run0_eq

private def box23860_23_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram110_run0 0 0 1 11 (125774854376433) false).map Grid.toRows)
private def box23860_23_gram110_left : Option (Grid 12) := box23860_23_gram110_leftRows.map Grid.ofRows
private theorem box23860_23_gram110_left_eq : splitChild? row23860Orientation.signs box23860_23_gram110_run0 0 0 1 11 (125774854376433) false = box23860_23_gram110_left := by decide +kernel

private def box23860_23_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram110_run0 0 0 1 11 (125774854376433) true).map Grid.toRows)
private def box23860_23_gram110_right : Option (Grid 12) := box23860_23_gram110_rightRows.map Grid.ofRows
private theorem box23860_23_gram110_right_eq : splitChild? row23860Orientation.signs box23860_23_gram110_run0 0 0 1 11 (125774854376433) true = box23860_23_gram110_right := by decide +kernel

private def box23860_23_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram110_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_23_gram111_run0 : Option (Grid 12) := box23860_23_gram111_run0Rows.map Grid.ofRows
private theorem box23860_23_gram111_run0_eq : (box23860_23_gram110_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_23_gram111_run0 := by decide +kernel

private theorem box23860_23_gram111_run : box23860_23_gram110_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_23_gram111_run0 :=
  box23860_23_gram111_run0_eq

private def box23860_23_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram111_run0 0 0 0 5 (197987080706635) false).map Grid.toRows)
private def box23860_23_gram111_left : Option (Grid 12) := box23860_23_gram111_leftRows.map Grid.ofRows
private theorem box23860_23_gram111_left_eq : splitChild? row23860Orientation.signs box23860_23_gram111_run0 0 0 0 5 (197987080706635) false = box23860_23_gram111_left := by decide +kernel

private def box23860_23_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram111_run0 0 0 0 5 (197987080706635) true).map Grid.toRows)
private def box23860_23_gram111_right : Option (Grid 12) := box23860_23_gram111_rightRows.map Grid.ofRows
private theorem box23860_23_gram111_right_eq : splitChild? row23860Orientation.signs box23860_23_gram111_run0 0 0 0 5 (197987080706635) true = box23860_23_gram111_right := by decide +kernel

private def box23860_23_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram111_left.bind (run row23860Orientation.signs 32 0xa3b9957697a59543904376a2a072a532b9a094a0a690ba40a640a340a243a043a072a3b9a543a243ba40a3b9a39697a4a072a6904260ba40a6406340a2407420a0b9a07260526541a6b0a2b061b04260ba40a0b9a0726052654161b0ba40a0b9a2436052a0b16541ba40a1b4a372a072ba40a243a372a0724260a243a3724253a243a3729562703294b064b092b061b0b96032107385b25342536052b261b3514351b251b05180514051325021505310))).map Grid.toRows)
private def box23860_23_gram112_run0 : Option (Grid 12) := box23860_23_gram112_run0Rows.map Grid.ofRows
private theorem box23860_23_gram112_run0_eq : (box23860_23_gram111_left.bind (run row23860Orientation.signs 32 0xa3b9957697a59543904376a2a072a532b9a094a0a690ba40a640a340a243a043a072a3b9a543a243ba40a3b9a39697a4a072a6904260ba40a6406340a2407420a0b9a07260526541a6b0a2b061b04260ba40a0b9a0726052654161b0ba40a0b9a2436052a0b16541ba40a1b4a372a072ba40a243a372a0724260a243a3724253a243a3729562703294b064b092b061b0b96032107385b25342536052b261b3514351b251b05180514051325021505310)) = box23860_23_gram112_run0 := by decide +kernel

private def box23860_23_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram112_run0.bind (run row23860Orientation.signs 32 0xa3b9957697a59543904376a2a072a532b9a094a0a690ba40a640a340a243a043a072a3b9a543a243ba40a3b9a39697a4a072a6904260ba40a6406340a2407420a0b9a07260526541a6b0a2b061b04260ba40a0b9a0726052654161b0ba40a0b9a2436052a0b16541ba40a1b4a372a072))).map Grid.toRows)
private def box23860_23_gram112_run32 : Option (Grid 12) := box23860_23_gram112_run32Rows.map Grid.ofRows
private theorem box23860_23_gram112_run32_eq : (box23860_23_gram112_run0.bind (run row23860Orientation.signs 32 0xa3b9957697a59543904376a2a072a532b9a094a0a690ba40a640a340a243a043a072a3b9a543a243ba40a3b9a39697a4a072a6904260ba40a6406340a2407420a0b9a07260526541a6b0a2b061b04260ba40a0b9a0726052654161b0ba40a0b9a2436052a0b16541ba40a1b4a372a072)) = box23860_23_gram112_run32 := by decide +kernel

private def box23860_23_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram112_run32.bind (run row23860Orientation.signs 24 0xa3b9957697a59543904376a2a072a532b9a094a0a690ba40a640a340a243a043a072a3b9a543a243ba40a3b9a39697a4))).map Grid.toRows)
private def box23860_23_gram112_run64 : Option (Grid 12) := box23860_23_gram112_run64Rows.map Grid.ofRows
private theorem box23860_23_gram112_run64_eq : (box23860_23_gram112_run32.bind (run row23860Orientation.signs 24 0xa3b9957697a59543904376a2a072a532b9a094a0a690ba40a640a340a243a043a072a3b9a543a243ba40a3b9a39697a4)) = box23860_23_gram112_run64 := by decide +kernel

private theorem box23860_23_gram112_run : box23860_23_gram111_left.bind (run row23860Orientation.signs 88 0xa3b9957697a59543904376a2a072a532b9a094a0a690ba40a640a340a243a043a072a3b9a543a243ba40a3b9a39697a4a072a6904260ba40a6406340a2407420a0b9a07260526541a6b0a2b061b04260ba40a0b9a0726052654161b0ba40a0b9a2436052a0b16541ba40a1b4a372a072ba40a243a372a0724260a243a3724253a243a3729562703294b064b092b061b0b96032107385b25342536052b261b3514351b251b05180514051325021505310) = box23860_23_gram112_run64 :=
  run_from_eq row23860Orientation.signs 32 56 0xa3b9957697a59543904376a2a072a532b9a094a0a690ba40a640a340a243a043a072a3b9a543a243ba40a3b9a39697a4a072a6904260ba40a6406340a2407420a0b9a07260526541a6b0a2b061b04260ba40a0b9a0726052654161b0ba40a0b9a2436052a0b16541ba40a1b4a372a072ba40a243a372a0724260a243a3724253a243a3729562703294b064b092b061b0b96032107385b25342536052b261b3514351b251b05180514051325021505310 box23860_23_gram112_run0_eq (run_from_eq row23860Orientation.signs 32 24 0xa3b9957697a59543904376a2a072a532b9a094a0a690ba40a640a340a243a043a072a3b9a543a243ba40a3b9a39697a4a072a6904260ba40a6406340a2407420a0b9a07260526541a6b0a2b061b04260ba40a0b9a0726052654161b0ba40a0b9a2436052a0b16541ba40a1b4a372a072 box23860_23_gram112_run32_eq (box23860_23_gram112_run64_eq))

private def box23860_23_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram112_run64 0 0 1 11 (120234130438990) false).map Grid.toRows)
private def box23860_23_gram112_left : Option (Grid 12) := box23860_23_gram112_leftRows.map Grid.ofRows
private theorem box23860_23_gram112_left_eq : splitChild? row23860Orientation.signs box23860_23_gram112_run64 0 0 1 11 (120234130438990) false = box23860_23_gram112_left := by decide +kernel

private def box23860_23_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram112_run64 0 0 1 11 (120234130438990) true).map Grid.toRows)
private def box23860_23_gram112_right : Option (Grid 12) := box23860_23_gram112_rightRows.map Grid.ofRows
private theorem box23860_23_gram112_right_eq : splitChild? row23860Orientation.signs box23860_23_gram112_run64 0 0 1 11 (120234130438990) true = box23860_23_gram112_right := by decide +kernel

private def box23860_23_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram112_left.bind (run row23860Orientation.signs 32 0x90b88097709698a597a5a87590a498b3a54395439043a072a5324351405194b0b9a094a0b9609760b310a3b9957697a576a5a253a543a043904376a2a53254b1b351b051b9a094a0ba90a690b960))).map Grid.toRows)
private def box23860_23_gram113_run0 : Option (Grid 12) := box23860_23_gram113_run0Rows.map Grid.ofRows
private theorem box23860_23_gram113_run0_eq : (box23860_23_gram112_left.bind (run row23860Orientation.signs 32 0x90b88097709698a597a5a87590a498b3a54395439043a072a5324351405194b0b9a094a0b9609760b310a3b9957697a576a5a253a543a043904376a2a53254b1b351b051b9a094a0ba90a690b960)) = box23860_23_gram113_run0 := by decide +kernel

private def box23860_23_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram113_run0.bind (run row23860Orientation.signs 7 0x90b88097709698a597a5a87590a4))).map Grid.toRows)
private def box23860_23_gram113_run32 : Option (Grid 12) := box23860_23_gram113_run32Rows.map Grid.ofRows
private theorem box23860_23_gram113_run32_eq : (box23860_23_gram113_run0.bind (run row23860Orientation.signs 7 0x90b88097709698a597a5a87590a4)) = box23860_23_gram113_run32 := by decide +kernel

private theorem box23860_23_gram113_run : box23860_23_gram112_left.bind (run row23860Orientation.signs 39 0x90b88097709698a597a5a87590a498b3a54395439043a072a5324351405194b0b9a094a0b9609760b310a3b9957697a576a5a253a543a043904376a2a53254b1b351b051b9a094a0ba90a690b960) = box23860_23_gram113_run32 :=
  run_from_eq row23860Orientation.signs 32 7 0x90b88097709698a597a5a87590a498b3a54395439043a072a5324351405194b0b9a094a0b9609760b310a3b9957697a576a5a253a543a043904376a2a53254b1b351b051b9a094a0ba90a690b960 box23860_23_gram113_run0_eq (box23860_23_gram113_run32_eq)

def box23860_23_gram113 : Tree 12 := .close 39 0x90b88097709698a597a5a87590a498b3a54395439043a072a5324351405194b0b9a094a0b9609760b310a3b9957697a576a5a253a543a043904376a2a53254b1b351b051b9a094a0ba90a690b960
private theorem box23860_23_gram113_checked : box23860_23_gram113.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram112_left = true :=
  Tree.checkToFrom_close_eq box23860_23_gram113_run (by decide +kernel)

private def box23860_23_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram112_right.bind (run row23860Orientation.signs 32 0x30b8b3a8b0a880977096a07697a576a5a895a395a875a5b4609480b3985395439043a5627532435140516541a6b094b064b061b094a0ba90a690b960ba40b31090baa0b97096957698a597a576a573a5a875a253a543954390436052a53254b1b051654194b061b094a0ba90a690b960ba40a340))).map Grid.toRows)
private def box23860_23_gram114_run0 : Option (Grid 12) := box23860_23_gram114_run0Rows.map Grid.ofRows
private theorem box23860_23_gram114_run0_eq : (box23860_23_gram112_right.bind (run row23860Orientation.signs 32 0x30b8b3a8b0a880977096a07697a576a5a895a395a875a5b4609480b3985395439043a5627532435140516541a6b094b064b061b094a0ba90a690b960ba40b31090baa0b97096957698a597a576a573a5a875a253a543954390436052a53254b1b051654194b061b094a0ba90a690b960ba40a340)) = box23860_23_gram114_run0 := by decide +kernel

private def box23860_23_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram114_run0.bind (run row23860Orientation.signs 26 0x30b8b3a8b0a880977096a07697a576a5a895a395a875a5b4609480b3985395439043a5627532435140516541a6b094b064b061b0))).map Grid.toRows)
private def box23860_23_gram114_run32 : Option (Grid 12) := box23860_23_gram114_run32Rows.map Grid.ofRows
private theorem box23860_23_gram114_run32_eq : (box23860_23_gram114_run0.bind (run row23860Orientation.signs 26 0x30b8b3a8b0a880977096a07697a576a5a895a395a875a5b4609480b3985395439043a5627532435140516541a6b094b064b061b0)) = box23860_23_gram114_run32 := by decide +kernel

private theorem box23860_23_gram114_run : box23860_23_gram112_right.bind (run row23860Orientation.signs 58 0x30b8b3a8b0a880977096a07697a576a5a895a395a875a5b4609480b3985395439043a5627532435140516541a6b094b064b061b094a0ba90a690b960ba40b31090baa0b97096957698a597a576a573a5a875a253a543954390436052a53254b1b051654194b061b094a0ba90a690b960ba40a340) = box23860_23_gram114_run32 :=
  run_from_eq row23860Orientation.signs 32 26 0x30b8b3a8b0a880977096a07697a576a5a895a395a875a5b4609480b3985395439043a5627532435140516541a6b094b064b061b094a0ba90a690b960ba40b31090baa0b97096957698a597a576a573a5a875a253a543954390436052a53254b1b051654194b061b094a0ba90a690b960ba40a340 box23860_23_gram114_run0_eq (box23860_23_gram114_run32_eq)

def box23860_23_gram114 : Tree 12 := .close 58 0x30b8b3a8b0a880977096a07697a576a5a895a395a875a5b4609480b3985395439043a5627532435140516541a6b094b064b061b094a0ba90a690b960ba40b31090baa0b97096957698a597a576a573a5a875a253a543954390436052a53254b1b051654194b061b094a0ba90a690b960ba40a340
private theorem box23860_23_gram114_checked : box23860_23_gram114.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram112_right = true :=
  Tree.checkToFrom_close_eq box23860_23_gram114_run (by decide +kernel)

def box23860_23_gram112 : Tree 12 := .split 88 0xa3b9957697a59543904376a2a072a532b9a094a0a690ba40a640a340a243a043a072a3b9a543a243ba40a3b9a39697a4a072a6904260ba40a6406340a2407420a0b9a07260526541a6b0a2b061b04260ba40a0b9a0726052654161b0ba40a0b9a2436052a0b16541ba40a1b4a372a072ba40a243a372a0724260a243a3724253a243a3729562703294b064b092b061b0b96032107385b25342536052b261b3514351b251b05180514051325021505310 1 11 (120234130438990) box23860_23_gram113 box23860_23_gram114
private theorem box23860_23_gram112_checked : box23860_23_gram112.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram111_left = true :=
  Tree.checkToFrom_split_eq box23860_23_gram112_run box23860_23_gram112_left_eq box23860_23_gram112_right_eq box23860_23_gram113_checked box23860_23_gram114_checked

private def box23860_23_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram111_right.bind (run row23860Orientation.signs 30 0xa1b4ba40a072a243a372a243a3727032321042532153a243a37264b0b96032102153ba64a243a37232107385425321534351b0514051325021505310))).map Grid.toRows)
private def box23860_23_gram115_run0 : Option (Grid 12) := box23860_23_gram115_run0Rows.map Grid.ofRows
private theorem box23860_23_gram115_run0_eq : (box23860_23_gram111_right.bind (run row23860Orientation.signs 30 0xa1b4ba40a072a243a372a243a3727032321042532153a243a37264b0b96032102153ba64a243a37232107385425321534351b0514051325021505310)) = box23860_23_gram115_run0 := by decide +kernel

private theorem box23860_23_gram115_run : box23860_23_gram111_right.bind (run row23860Orientation.signs 30 0xa1b4ba40a072a243a372a243a3727032321042532153a243a37264b0b96032102153ba64a243a37232107385425321534351b0514051325021505310) = box23860_23_gram115_run0 :=
  box23860_23_gram115_run0_eq

private def box23860_23_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram115_run0 0 0 1 11 (120234130438990) false).map Grid.toRows)
private def box23860_23_gram115_left : Option (Grid 12) := box23860_23_gram115_leftRows.map Grid.ofRows
private theorem box23860_23_gram115_left_eq : splitChild? row23860Orientation.signs box23860_23_gram115_run0 0 0 1 11 (120234130438990) false = box23860_23_gram115_left := by decide +kernel

private def box23860_23_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram115_run0 0 0 1 11 (120234130438990) true).map Grid.toRows)
private def box23860_23_gram115_right : Option (Grid 12) := box23860_23_gram115_rightRows.map Grid.ofRows
private theorem box23860_23_gram115_right_eq : splitChild? row23860Orientation.signs box23860_23_gram115_run0 0 0 1 11 (120234130438990) true = box23860_23_gram115_right := by decide +kernel

private def box23860_23_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram115_left.bind (run row23860Orientation.signs 32 0xa96494b064b094a0a690b960a6409043a072604294a0a243a043a072a3b94253a243b960ba403240a3b9a0b9a3964253ba40a64063403240a0b9a072a24360424351405164b0b960ba40a0b9425354b1a0b1b351b051))).map Grid.toRows)
private def box23860_23_gram116_run0 : Option (Grid 12) := box23860_23_gram116_run0Rows.map Grid.ofRows
private theorem box23860_23_gram116_run0_eq : (box23860_23_gram115_left.bind (run row23860Orientation.signs 32 0xa96494b064b094a0a690b960a6409043a072604294a0a243a043a072a3b94253a243b960ba403240a3b9a0b9a3964253ba40a64063403240a0b9a072a24360424351405164b0b960ba40a0b9425354b1a0b1b351b051)) = box23860_23_gram116_run0 := by decide +kernel

private def box23860_23_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram116_run0.bind (run row23860Orientation.signs 11 0xa96494b064b094a0a690b960a6409043a072604294a0))).map Grid.toRows)
private def box23860_23_gram116_run32 : Option (Grid 12) := box23860_23_gram116_run32Rows.map Grid.ofRows
private theorem box23860_23_gram116_run32_eq : (box23860_23_gram116_run0.bind (run row23860Orientation.signs 11 0xa96494b064b094a0a690b960a6409043a072604294a0)) = box23860_23_gram116_run32 := by decide +kernel

private theorem box23860_23_gram116_run : box23860_23_gram115_left.bind (run row23860Orientation.signs 43 0xa96494b064b094a0a690b960a6409043a072604294a0a243a043a072a3b94253a243b960ba403240a3b9a0b9a3964253ba40a64063403240a0b9a072a24360424351405164b0b960ba40a0b9425354b1a0b1b351b051) = box23860_23_gram116_run32 :=
  run_from_eq row23860Orientation.signs 32 11 0xa96494b064b094a0a690b960a6409043a072604294a0a243a043a072a3b94253a243b960ba403240a3b9a0b9a3964253ba40a64063403240a0b9a072a24360424351405164b0b960ba40a0b9425354b1a0b1b351b051 box23860_23_gram116_run0_eq (box23860_23_gram116_run32_eq)

def box23860_23_gram116 : Tree 12 := .close 43 0xa96494b064b094a0a690b960a6409043a072604294a0a243a043a072a3b94253a243b960ba403240a3b9a0b9a3964253ba40a64063403240a0b9a072a24360424351405164b0b960ba40a0b9425354b1a0b1b351b051
private theorem box23860_23_gram116_checked : box23860_23_gram116.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram115_left = true :=
  Tree.checkToFrom_close_eq box23860_23_gram116_run (by decide +kernel)

private def box23860_23_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram115_right.bind (run row23860Orientation.signs 32 0x613063a960a99043a07294b094a0b960a640a340a243a0439043a072604294b064b094a0a3b94253a243a043a0726042b960ba40a2403240a3b9a0b94253a372a0726042b960ba403240a0b94253a243604243514051b960ba40a0b961b54253605254b1a0b1b351b051654161b0))).map Grid.toRows)
private def box23860_23_gram117_run0 : Option (Grid 12) := box23860_23_gram117_run0Rows.map Grid.ofRows
private theorem box23860_23_gram117_run0_eq : (box23860_23_gram115_right.bind (run row23860Orientation.signs 32 0x613063a960a99043a07294b094a0b960a640a340a243a0439043a072604294b064b094a0a3b94253a243a043a0726042b960ba40a2403240a3b9a0b94253a372a0726042b960ba403240a0b94253a243604243514051b960ba40a0b961b54253605254b1a0b1b351b051654161b0)) = box23860_23_gram117_run0 := by decide +kernel

private def box23860_23_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram117_run0.bind (run row23860Orientation.signs 23 0x613063a960a99043a07294b094a0b960a640a340a243a0439043a072604294b064b094a0a3b94253a243a043a072))).map Grid.toRows)
private def box23860_23_gram117_run32 : Option (Grid 12) := box23860_23_gram117_run32Rows.map Grid.ofRows
private theorem box23860_23_gram117_run32_eq : (box23860_23_gram117_run0.bind (run row23860Orientation.signs 23 0x613063a960a99043a07294b094a0b960a640a340a243a0439043a072604294b064b094a0a3b94253a243a043a072)) = box23860_23_gram117_run32 := by decide +kernel

private theorem box23860_23_gram117_run : box23860_23_gram115_right.bind (run row23860Orientation.signs 55 0x613063a960a99043a07294b094a0b960a640a340a243a0439043a072604294b064b094a0a3b94253a243a043a0726042b960ba40a2403240a3b9a0b94253a372a0726042b960ba403240a0b94253a243604243514051b960ba40a0b961b54253605254b1a0b1b351b051654161b0) = box23860_23_gram117_run32 :=
  run_from_eq row23860Orientation.signs 32 23 0x613063a960a99043a07294b094a0b960a640a340a243a0439043a072604294b064b094a0a3b94253a243a043a0726042b960ba40a2403240a3b9a0b94253a372a0726042b960ba403240a0b94253a243604243514051b960ba40a0b961b54253605254b1a0b1b351b051654161b0 box23860_23_gram117_run0_eq (box23860_23_gram117_run32_eq)

def box23860_23_gram117 : Tree 12 := .close 55 0x613063a960a99043a07294b094a0b960a640a340a243a0439043a072604294b064b094a0a3b94253a243a043a0726042b960ba40a2403240a3b9a0b94253a372a0726042b960ba403240a0b94253a243604243514051b960ba40a0b961b54253605254b1a0b1b351b051654161b0
private theorem box23860_23_gram117_checked : box23860_23_gram117.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram115_right = true :=
  Tree.checkToFrom_close_eq box23860_23_gram117_run (by decide +kernel)

def box23860_23_gram115 : Tree 12 := .split 30 0xa1b4ba40a072a243a372a243a3727032321042532153a243a37264b0b96032102153ba64a243a37232107385425321534351b0514051325021505310 1 11 (120234130438990) box23860_23_gram116 box23860_23_gram117
private theorem box23860_23_gram115_checked : box23860_23_gram115.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram111_right = true :=
  Tree.checkToFrom_split_eq box23860_23_gram115_run box23860_23_gram115_left_eq box23860_23_gram115_right_eq box23860_23_gram116_checked box23860_23_gram117_checked

def box23860_23_gram111 : Tree 12 := .split 1 0x54b1 0 5 (197987080706635) box23860_23_gram112 box23860_23_gram115
private theorem box23860_23_gram111_checked : box23860_23_gram111.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram110_left = true :=
  Tree.checkToFrom_split_eq box23860_23_gram111_run box23860_23_gram111_left_eq box23860_23_gram111_right_eq box23860_23_gram112_checked box23860_23_gram115_checked

private def box23860_23_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram110_right.bind (run row23860Orientation.signs 5 0x42534351405161b554b1))).map Grid.toRows)
private def box23860_23_gram118_run0 : Option (Grid 12) := box23860_23_gram118_run0Rows.map Grid.ofRows
private theorem box23860_23_gram118_run0_eq : (box23860_23_gram110_right.bind (run row23860Orientation.signs 5 0x42534351405161b554b1)) = box23860_23_gram118_run0 := by decide +kernel

private theorem box23860_23_gram118_run : box23860_23_gram110_right.bind (run row23860Orientation.signs 5 0x42534351405161b554b1) = box23860_23_gram118_run0 :=
  box23860_23_gram118_run0_eq

private def box23860_23_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram118_run0 0 0 0 5 (197987080706635) false).map Grid.toRows)
private def box23860_23_gram118_left : Option (Grid 12) := box23860_23_gram118_leftRows.map Grid.ofRows
private theorem box23860_23_gram118_left_eq : splitChild? row23860Orientation.signs box23860_23_gram118_run0 0 0 0 5 (197987080706635) false = box23860_23_gram118_left := by decide +kernel

private def box23860_23_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_23_gram118_run0 0 0 0 5 (197987080706635) true).map Grid.toRows)
private def box23860_23_gram118_right : Option (Grid 12) := box23860_23_gram118_rightRows.map Grid.ofRows
private theorem box23860_23_gram118_right_eq : splitChild? row23860Orientation.signs box23860_23_gram118_run0 0 0 0 5 (197987080706635) true = box23860_23_gram118_right := by decide +kernel

private def box23860_23_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram118_left.bind (run row23860Orientation.signs 32 0x106363a9a640a340a043a07263526052a3b9a2434260ba4065403210a3b9a0b921b54253a372a0726052b261ba406540321021b5a243a372a07260527032b26165404253a243a37264b061b0b96042604250321021b57385a2436052b2614261b3514351b051405142503250215065405310))).map Grid.toRows)
private def box23860_23_gram119_run0 : Option (Grid 12) := box23860_23_gram119_run0Rows.map Grid.ofRows
private theorem box23860_23_gram119_run0_eq : (box23860_23_gram118_left.bind (run row23860Orientation.signs 32 0x106363a9a640a340a043a07263526052a3b9a2434260ba4065403210a3b9a0b921b54253a372a0726052b261ba406540321021b5a243a372a07260527032b26165404253a243a37264b061b0b96042604250321021b57385a2436052b2614261b3514351b051405142503250215065405310)) = box23860_23_gram119_run0 := by decide +kernel

private def box23860_23_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram119_run0.bind (run row23860Orientation.signs 25 0x106363a9a640a340a043a07263526052a3b9a2434260ba4065403210a3b9a0b921b54253a372a0726052b261ba4065403210))).map Grid.toRows)
private def box23860_23_gram119_run32 : Option (Grid 12) := box23860_23_gram119_run32Rows.map Grid.ofRows
private theorem box23860_23_gram119_run32_eq : (box23860_23_gram119_run0.bind (run row23860Orientation.signs 25 0x106363a9a640a340a043a07263526052a3b9a2434260ba4065403210a3b9a0b921b54253a372a0726052b261ba4065403210)) = box23860_23_gram119_run32 := by decide +kernel

private theorem box23860_23_gram119_run : box23860_23_gram118_left.bind (run row23860Orientation.signs 57 0x106363a9a640a340a043a07263526052a3b9a2434260ba4065403210a3b9a0b921b54253a372a0726052b261ba406540321021b5a243a372a07260527032b26165404253a243a37264b061b0b96042604250321021b57385a2436052b2614261b3514351b051405142503250215065405310) = box23860_23_gram119_run32 :=
  run_from_eq row23860Orientation.signs 32 25 0x106363a9a640a340a043a07263526052a3b9a2434260ba4065403210a3b9a0b921b54253a372a0726052b261ba406540321021b5a243a372a07260527032b26165404253a243a37264b061b0b96042604250321021b57385a2436052b2614261b3514351b051405142503250215065405310 box23860_23_gram119_run0_eq (box23860_23_gram119_run32_eq)

def box23860_23_gram119 : Tree 12 := .close 57 0x106363a9a640a340a043a07263526052a3b9a2434260ba4065403210a3b9a0b921b54253a372a0726052b261ba406540321021b5a243a372a07260527032b26165404253a243a37264b061b0b96042604250321021b57385a2436052b2614261b3514351b051405142503250215065405310
private theorem box23860_23_gram119_checked : box23860_23_gram119.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram118_left = true :=
  Tree.checkToFrom_close_eq box23860_23_gram119_run (by decide +kernel)

private def box23860_23_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram118_right.bind (run row23860Orientation.signs 32 0x73b8739697a576a5b3a5b795a3956394a5439543a562753294b0a2b094a043a0a690b9609760ba40a640a34090baa3b9a0b965a97096957697a576a573a5a54395439043a072a56294b0b9a094a0ba90a690b960ba40a640a340a3b99576a243a043904376a2a072635260527532426194a0a690ba40a640a3b997a573a5a543a243a04365b2a072a532ba403210a3b995b342532153a543a243a043a0729562426194b064b0a2b092b0ba40a3b9a0b9ba40a043a372a072a0b1b2613210a1b4a243a372a072b960ba4042532153a243a372a072605270323210ba6442532153a24365b2a372b261426161b032107385b25342532153a2434261b3514351b05140514250325021505310))).map Grid.toRows)
private def box23860_23_gram120_run0 : Option (Grid 12) := box23860_23_gram120_run0Rows.map Grid.ofRows
private theorem box23860_23_gram120_run0_eq : (box23860_23_gram118_right.bind (run row23860Orientation.signs 32 0x73b8739697a576a5b3a5b795a3956394a5439543a562753294b0a2b094a043a0a690b9609760ba40a640a34090baa3b9a0b965a97096957697a576a573a5a54395439043a072a56294b0b9a094a0ba90a690b960ba40a640a340a3b99576a243a043904376a2a072635260527532426194a0a690ba40a640a3b997a573a5a543a243a04365b2a072a532ba403210a3b995b342532153a543a243a043a0729562426194b064b0a2b092b0ba40a3b9a0b9ba40a043a372a072a0b1b2613210a1b4a243a372a072b960ba4042532153a243a372a072605270323210ba6442532153a24365b2a372b261426161b032107385b25342532153a2434261b3514351b05140514250325021505310)) = box23860_23_gram120_run0 := by decide +kernel

private def box23860_23_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram120_run0.bind (run row23860Orientation.signs 32 0x73b8739697a576a5b3a5b795a3956394a5439543a562753294b0a2b094a043a0a690b9609760ba40a640a34090baa3b9a0b965a97096957697a576a573a5a54395439043a072a56294b0b9a094a0ba90a690b960ba40a640a340a3b99576a243a043904376a2a072635260527532426194a0a690ba40a640a3b997a573a5a543a243a04365b2a072a532ba403210a3b995b342532153a543a243a043a0729562426194b064b0a2b092b0ba40a3b9a0b9ba40a043a372a072a0b1b2613210a1b4a243a372a072b960ba40))).map Grid.toRows)
private def box23860_23_gram120_run32 : Option (Grid 12) := box23860_23_gram120_run32Rows.map Grid.ofRows
private theorem box23860_23_gram120_run32_eq : (box23860_23_gram120_run0.bind (run row23860Orientation.signs 32 0x73b8739697a576a5b3a5b795a3956394a5439543a562753294b0a2b094a043a0a690b9609760ba40a640a34090baa3b9a0b965a97096957697a576a573a5a54395439043a072a56294b0b9a094a0ba90a690b960ba40a640a340a3b99576a243a043904376a2a072635260527532426194a0a690ba40a640a3b997a573a5a543a243a04365b2a072a532ba403210a3b995b342532153a543a243a043a0729562426194b064b0a2b092b0ba40a3b9a0b9ba40a043a372a072a0b1b2613210a1b4a243a372a072b960ba40)) = box23860_23_gram120_run32 := by decide +kernel

private def box23860_23_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram120_run32.bind (run row23860Orientation.signs 32 0x73b8739697a576a5b3a5b795a3956394a5439543a562753294b0a2b094a043a0a690b9609760ba40a640a34090baa3b9a0b965a97096957697a576a573a5a54395439043a072a56294b0b9a094a0ba90a690b960ba40a640a340a3b99576a243a043904376a2a072635260527532426194a0a690ba40a640a3b997a573a5a543a243a04365b2a072a532))).map Grid.toRows)
private def box23860_23_gram120_run64 : Option (Grid 12) := box23860_23_gram120_run64Rows.map Grid.ofRows
private theorem box23860_23_gram120_run64_eq : (box23860_23_gram120_run32.bind (run row23860Orientation.signs 32 0x73b8739697a576a5b3a5b795a3956394a5439543a562753294b0a2b094a043a0a690b9609760ba40a640a34090baa3b9a0b965a97096957697a576a573a5a54395439043a072a56294b0b9a094a0ba90a690b960ba40a640a340a3b99576a243a043904376a2a072635260527532426194a0a690ba40a640a3b997a573a5a543a243a04365b2a072a532)) = box23860_23_gram120_run64 := by decide +kernel

private def box23860_23_gram120_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram120_run64.bind (run row23860Orientation.signs 32 0x73b8739697a576a5b3a5b795a3956394a5439543a562753294b0a2b094a043a0a690b9609760ba40a640a34090baa3b9a0b965a97096957697a576a573a5a54395439043a072a56294b0))).map Grid.toRows)
private def box23860_23_gram120_run96 : Option (Grid 12) := box23860_23_gram120_run96Rows.map Grid.ofRows
private theorem box23860_23_gram120_run96_eq : (box23860_23_gram120_run64.bind (run row23860Orientation.signs 32 0x73b8739697a576a5b3a5b795a3956394a5439543a562753294b0a2b094a043a0a690b9609760ba40a640a34090baa3b9a0b965a97096957697a576a573a5a54395439043a072a56294b0)) = box23860_23_gram120_run96 := by decide +kernel

private def box23860_23_gram120_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_23_gram120_run96.bind (run row23860Orientation.signs 5 0x73b8739697a576a5b3a5))).map Grid.toRows)
private def box23860_23_gram120_run128 : Option (Grid 12) := box23860_23_gram120_run128Rows.map Grid.ofRows
private theorem box23860_23_gram120_run128_eq : (box23860_23_gram120_run96.bind (run row23860Orientation.signs 5 0x73b8739697a576a5b3a5)) = box23860_23_gram120_run128 := by decide +kernel

private theorem box23860_23_gram120_run : box23860_23_gram118_right.bind (run row23860Orientation.signs 133 0x73b8739697a576a5b3a5b795a3956394a5439543a562753294b0a2b094a043a0a690b9609760ba40a640a34090baa3b9a0b965a97096957697a576a573a5a54395439043a072a56294b0b9a094a0ba90a690b960ba40a640a340a3b99576a243a043904376a2a072635260527532426194a0a690ba40a640a3b997a573a5a543a243a04365b2a072a532ba403210a3b995b342532153a543a243a043a0729562426194b064b0a2b092b0ba40a3b9a0b9ba40a043a372a072a0b1b2613210a1b4a243a372a072b960ba4042532153a243a372a072605270323210ba6442532153a24365b2a372b261426161b032107385b25342532153a2434261b3514351b05140514250325021505310) = box23860_23_gram120_run128 :=
  run_from_eq row23860Orientation.signs 32 101 0x73b8739697a576a5b3a5b795a3956394a5439543a562753294b0a2b094a043a0a690b9609760ba40a640a34090baa3b9a0b965a97096957697a576a573a5a54395439043a072a56294b0b9a094a0ba90a690b960ba40a640a340a3b99576a243a043904376a2a072635260527532426194a0a690ba40a640a3b997a573a5a543a243a04365b2a072a532ba403210a3b995b342532153a543a243a043a0729562426194b064b0a2b092b0ba40a3b9a0b9ba40a043a372a072a0b1b2613210a1b4a243a372a072b960ba4042532153a243a372a072605270323210ba6442532153a24365b2a372b261426161b032107385b25342532153a2434261b3514351b05140514250325021505310 box23860_23_gram120_run0_eq (run_from_eq row23860Orientation.signs 32 69 0x73b8739697a576a5b3a5b795a3956394a5439543a562753294b0a2b094a043a0a690b9609760ba40a640a34090baa3b9a0b965a97096957697a576a573a5a54395439043a072a56294b0b9a094a0ba90a690b960ba40a640a340a3b99576a243a043904376a2a072635260527532426194a0a690ba40a640a3b997a573a5a543a243a04365b2a072a532ba403210a3b995b342532153a543a243a043a0729562426194b064b0a2b092b0ba40a3b9a0b9ba40a043a372a072a0b1b2613210a1b4a243a372a072b960ba40 box23860_23_gram120_run32_eq (run_from_eq row23860Orientation.signs 32 37 0x73b8739697a576a5b3a5b795a3956394a5439543a562753294b0a2b094a043a0a690b9609760ba40a640a34090baa3b9a0b965a97096957697a576a573a5a54395439043a072a56294b0b9a094a0ba90a690b960ba40a640a340a3b99576a243a043904376a2a072635260527532426194a0a690ba40a640a3b997a573a5a543a243a04365b2a072a532 box23860_23_gram120_run64_eq (run_from_eq row23860Orientation.signs 32 5 0x73b8739697a576a5b3a5b795a3956394a5439543a562753294b0a2b094a043a0a690b9609760ba40a640a34090baa3b9a0b965a97096957697a576a573a5a54395439043a072a56294b0 box23860_23_gram120_run96_eq (box23860_23_gram120_run128_eq))))

def box23860_23_gram120 : Tree 12 := .close 133 0x73b8739697a576a5b3a5b795a3956394a5439543a562753294b0a2b094a043a0a690b9609760ba40a640a34090baa3b9a0b965a97096957697a576a573a5a54395439043a072a56294b0b9a094a0ba90a690b960ba40a640a340a3b99576a243a043904376a2a072635260527532426194a0a690ba40a640a3b997a573a5a543a243a04365b2a072a532ba403210a3b995b342532153a543a243a043a0729562426194b064b0a2b092b0ba40a3b9a0b9ba40a043a372a072a0b1b2613210a1b4a243a372a072b960ba4042532153a243a372a072605270323210ba6442532153a24365b2a372b261426161b032107385b25342532153a2434261b3514351b05140514250325021505310
private theorem box23860_23_gram120_checked : box23860_23_gram120.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram118_right = true :=
  Tree.checkToFrom_close_eq box23860_23_gram120_run (by decide +kernel)

def box23860_23_gram118 : Tree 12 := .split 5 0x42534351405161b554b1 0 5 (197987080706635) box23860_23_gram119 box23860_23_gram120
private theorem box23860_23_gram118_checked : box23860_23_gram118.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram110_right = true :=
  Tree.checkToFrom_split_eq box23860_23_gram118_run box23860_23_gram118_left_eq box23860_23_gram118_right_eq box23860_23_gram119_checked box23860_23_gram120_checked

def box23860_23_gram110 : Tree 12 := .split 1 0x5310 1 11 (125774854376433) box23860_23_gram111 box23860_23_gram118
private theorem box23860_23_gram110_checked : box23860_23_gram110.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram104_right = true :=
  Tree.checkToFrom_split_eq box23860_23_gram110_run box23860_23_gram110_left_eq box23860_23_gram110_right_eq box23860_23_gram111_checked box23860_23_gram118_checked

def box23860_23_gram104 : Tree 12 := .split 3 0x61b5654054b1 0 5 (187753047391564) box23860_23_gram105 box23860_23_gram110
theorem box23860_23_gram104_checked : box23860_23_gram104.checkToFrom row23860Orientation.signs (fun _ => false) box23860_23_gram103_left = true :=
  Tree.checkToFrom_split_eq box23860_23_gram104_run box23860_23_gram104_left_eq box23860_23_gram104_right_eq box23860_23_gram105_checked box23860_23_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
