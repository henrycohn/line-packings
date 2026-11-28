module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.Bounds

/-! # Gram checks for row 23860 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_18_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23860_18_gram62_run0 : Option (Grid 12) := box23860_18_gram62_run0Rows.map Grid.ofRows
private theorem box23860_18_gram62_run0_eq : (box23860_18_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23860_18_gram62_run0 := by decide +kernel

private theorem box23860_18_gram62_run : box23860_18_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23860_18_gram62_run0 :=
  box23860_18_gram62_run0_eq

private def box23860_18_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram62_run0 0 0 1 11 (160054422904816) false).map Grid.toRows)
private def box23860_18_gram62_left : Option (Grid 12) := box23860_18_gram62_leftRows.map Grid.ofRows
private theorem box23860_18_gram62_left_eq : splitChild? row23860Orientation.signs box23860_18_gram62_run0 0 0 1 11 (160054422904816) false = box23860_18_gram62_left := by decide +kernel

private def box23860_18_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram62_run0 0 0 1 11 (160054422904816) true).map Grid.toRows)
private def box23860_18_gram62_right : Option (Grid 12) := box23860_18_gram62_rightRows.map Grid.ofRows
private theorem box23860_18_gram62_right_eq : splitChild? row23860Orientation.signs box23860_18_gram62_run0 0 0 1 11 (160054422904816) true = box23860_18_gram62_right := by decide +kernel

private theorem box23860_18_gram63_run : box23860_18_gram62_left.bind (run row23860Orientation.signs 0 0x0) = box23860_18_gram62_left :=
  run_from_zero row23860Orientation.signs 0 box23860_18_gram62_left

private def box23860_18_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram62_left 0 0 0 5 (166276182625617) false).map Grid.toRows)
private def box23860_18_gram63_left : Option (Grid 12) := box23860_18_gram63_leftRows.map Grid.ofRows
private theorem box23860_18_gram63_left_eq : splitChild? row23860Orientation.signs box23860_18_gram62_left 0 0 0 5 (166276182625617) false = box23860_18_gram63_left := by decide +kernel

private def box23860_18_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram62_left 0 0 0 5 (166276182625617) true).map Grid.toRows)
private def box23860_18_gram63_right : Option (Grid 12) := box23860_18_gram63_rightRows.map Grid.ofRows
private theorem box23860_18_gram63_right_eq : splitChild? row23860Orientation.signs box23860_18_gram62_left 0 0 0 5 (166276182625617) true = box23860_18_gram63_right := by decide +kernel

private def box23860_18_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram63_left.bind (run row23860Orientation.signs 31 0xb532b261b351b25132515321b160215053206120321021b5b052b261b2515021b16021502130612032106052b05150212150654021303210502154602150))).map Grid.toRows)
private def box23860_18_gram64_run0 : Option (Grid 12) := box23860_18_gram64_run0Rows.map Grid.ofRows
private theorem box23860_18_gram64_run0_eq : (box23860_18_gram63_left.bind (run row23860Orientation.signs 31 0xb532b261b351b25132515321b160215053206120321021b5b052b261b2515021b16021502130612032106052b05150212150654021303210502154602150)) = box23860_18_gram64_run0 := by decide +kernel

private theorem box23860_18_gram64_run : box23860_18_gram63_left.bind (run row23860Orientation.signs 31 0xb532b261b351b25132515321b160215053206120321021b5b052b261b2515021b16021502130612032106052b05150212150654021303210502154602150) = box23860_18_gram64_run0 :=
  box23860_18_gram64_run0_eq

def box23860_18_gram64 : Tree 12 := .close 31 0xb532b261b351b25132515321b160215053206120321021b5b052b261b2515021b16021502130612032106052b05150212150654021303210502154602150
private theorem box23860_18_gram64_checked : box23860_18_gram64.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram63_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram64_run (by decide +kernel)

private def box23860_18_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram63_right.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23860_18_gram65_run0 : Option (Grid 12) := box23860_18_gram65_run0Rows.map Grid.ofRows
private theorem box23860_18_gram65_run0_eq : (box23860_18_gram63_right.bind (run row23860Orientation.signs 1 0x5310)) = box23860_18_gram65_run0 := by decide +kernel

private theorem box23860_18_gram65_run : box23860_18_gram63_right.bind (run row23860Orientation.signs 1 0x5310) = box23860_18_gram65_run0 :=
  box23860_18_gram65_run0_eq

private def box23860_18_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram65_run0 0 0 1 11 (137264920230999) false).map Grid.toRows)
private def box23860_18_gram65_left : Option (Grid 12) := box23860_18_gram65_leftRows.map Grid.ofRows
private theorem box23860_18_gram65_left_eq : splitChild? row23860Orientation.signs box23860_18_gram65_run0 0 0 1 11 (137264920230999) false = box23860_18_gram65_left := by decide +kernel

private def box23860_18_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram65_run0 0 0 1 11 (137264920230999) true).map Grid.toRows)
private def box23860_18_gram65_right : Option (Grid 12) := box23860_18_gram65_rightRows.map Grid.ofRows
private theorem box23860_18_gram65_right_eq : splitChild? row23860Orientation.signs box23860_18_gram65_run0 0 0 1 11 (137264920230999) true = box23860_18_gram65_right := by decide +kernel

private def box23860_18_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram65_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
private def box23860_18_gram66_run0 : Option (Grid 12) := box23860_18_gram66_run0Rows.map Grid.ofRows
private theorem box23860_18_gram66_run0_eq : (box23860_18_gram65_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_18_gram66_run0 := by decide +kernel

private theorem box23860_18_gram66_run : box23860_18_gram65_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_18_gram66_run0 :=
  box23860_18_gram66_run0_eq

private def box23860_18_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram66_run0 0 0 0 5 (186786853439995) false).map Grid.toRows)
private def box23860_18_gram66_left : Option (Grid 12) := box23860_18_gram66_leftRows.map Grid.ofRows
private theorem box23860_18_gram66_left_eq : splitChild? row23860Orientation.signs box23860_18_gram66_run0 0 0 0 5 (186786853439995) false = box23860_18_gram66_left := by decide +kernel

private def box23860_18_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram66_run0 0 0 0 5 (186786853439995) true).map Grid.toRows)
private def box23860_18_gram66_right : Option (Grid 12) := box23860_18_gram66_rightRows.map Grid.ofRows
private theorem box23860_18_gram66_right_eq : splitChild? row23860Orientation.signs box23860_18_gram66_run0 0 0 0 5 (186786853439995) true = box23860_18_gram66_right := by decide +kernel

private def box23860_18_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram66_left.bind (run row23860Orientation.signs 17 0x21533210215370536052426065406140213032107385605270324051325021505310))).map Grid.toRows)
private def box23860_18_gram67_run0 : Option (Grid 12) := box23860_18_gram67_run0Rows.map Grid.ofRows
private theorem box23860_18_gram67_run0_eq : (box23860_18_gram66_left.bind (run row23860Orientation.signs 17 0x21533210215370536052426065406140213032107385605270324051325021505310)) = box23860_18_gram67_run0 := by decide +kernel

private theorem box23860_18_gram67_run : box23860_18_gram66_left.bind (run row23860Orientation.signs 17 0x21533210215370536052426065406140213032107385605270324051325021505310) = box23860_18_gram67_run0 :=
  box23860_18_gram67_run0_eq

private def box23860_18_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram67_run0 0 0 1 11 (125870168894090) false).map Grid.toRows)
private def box23860_18_gram67_left : Option (Grid 12) := box23860_18_gram67_leftRows.map Grid.ofRows
private theorem box23860_18_gram67_left_eq : splitChild? row23860Orientation.signs box23860_18_gram67_run0 0 0 1 11 (125870168894090) false = box23860_18_gram67_left := by decide +kernel

private def box23860_18_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram67_run0 0 0 1 11 (125870168894090) true).map Grid.toRows)
private def box23860_18_gram67_right : Option (Grid 12) := box23860_18_gram67_rightRows.map Grid.ofRows
private theorem box23860_18_gram67_right_eq : splitChild? row23860Orientation.signs box23860_18_gram67_run0 0 0 1 11 (125870168894090) true = box23860_18_gram67_right := by decide +kernel

private def box23860_18_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram67_left.bind (run row23860Orientation.signs 32 0x21b5a243a372b2614251432164b021b04260321021b56052b261b06164b021b0654021b5ba646052b261b06164b061b021b06540b261b06143514251405164b061b554b1b0512130))).map Grid.toRows)
private def box23860_18_gram68_run0 : Option (Grid 12) := box23860_18_gram68_run0Rows.map Grid.ofRows
private theorem box23860_18_gram68_run0_eq : (box23860_18_gram67_left.bind (run row23860Orientation.signs 32 0x21b5a243a372b2614251432164b021b04260321021b56052b261b06164b021b0654021b5ba646052b261b06164b061b021b06540b261b06143514251405164b061b554b1b0512130)) = box23860_18_gram68_run0 := by decide +kernel

private def box23860_18_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram68_run0.bind (run row23860Orientation.signs 4 0x21b5a243a372b261))).map Grid.toRows)
private def box23860_18_gram68_run32 : Option (Grid 12) := box23860_18_gram68_run32Rows.map Grid.ofRows
private theorem box23860_18_gram68_run32_eq : (box23860_18_gram68_run0.bind (run row23860Orientation.signs 4 0x21b5a243a372b261)) = box23860_18_gram68_run32 := by decide +kernel

private theorem box23860_18_gram68_run : box23860_18_gram67_left.bind (run row23860Orientation.signs 36 0x21b5a243a372b2614251432164b021b04260321021b56052b261b06164b021b0654021b5ba646052b261b06164b061b021b06540b261b06143514251405164b061b554b1b0512130) = box23860_18_gram68_run32 :=
  run_from_eq row23860Orientation.signs 32 4 0x21b5a243a372b2614251432164b021b04260321021b56052b261b06164b021b0654021b5ba646052b261b06164b061b021b06540b261b06143514251405164b061b554b1b0512130 box23860_18_gram68_run0_eq (box23860_18_gram68_run32_eq)

private def box23860_18_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram68_run32 0 0 0 5 (176531518032806) false).map Grid.toRows)
private def box23860_18_gram68_left : Option (Grid 12) := box23860_18_gram68_leftRows.map Grid.ofRows
private theorem box23860_18_gram68_left_eq : splitChild? row23860Orientation.signs box23860_18_gram68_run32 0 0 0 5 (176531518032806) false = box23860_18_gram68_left := by decide +kernel

private def box23860_18_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram68_run32 0 0 0 5 (176531518032806) true).map Grid.toRows)
private def box23860_18_gram68_right : Option (Grid 12) := box23860_18_gram68_rightRows.map Grid.ofRows
private theorem box23860_18_gram68_right_eq : splitChild? row23860Orientation.signs box23860_18_gram68_run32 0 0 0 5 (176531518032806) true = box23860_18_gram68_right := by decide +kernel

private def box23860_18_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram68_left.bind (run row23860Orientation.signs 32 0xa985a8759875a5b497a498b3a5b395b385b3ba93b96353b29562b3526352a34263427532b26142614351425192315421b3215321432194b064b091b061b021b0b960926042609160ba4074206120b2104210321021b57385a39490b3a24343b261b2a072b352605260427532b2614261b061b3514351b2514251b051405194b0b9609460325021505310))).map Grid.toRows)
private def box23860_18_gram69_run0 : Option (Grid 12) := box23860_18_gram69_run0Rows.map Grid.ofRows
private theorem box23860_18_gram69_run0_eq : (box23860_18_gram68_left.bind (run row23860Orientation.signs 32 0xa985a8759875a5b497a498b3a5b395b385b3ba93b96353b29562b3526352a34263427532b26142614351425192315421b3215321432194b064b091b061b021b0b960926042609160ba4074206120b2104210321021b57385a39490b3a24343b261b2a072b352605260427532b2614261b061b3514351b2514251b051405194b0b9609460325021505310)) = box23860_18_gram69_run0 := by decide +kernel

private def box23860_18_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram69_run0.bind (run row23860Orientation.signs 32 0xa985a8759875a5b497a498b3a5b395b385b3ba93b96353b29562b3526352a34263427532b26142614351425192315421b3215321432194b064b091b061b021b0b960926042609160ba40))).map Grid.toRows)
private def box23860_18_gram69_run32 : Option (Grid 12) := box23860_18_gram69_run32Rows.map Grid.ofRows
private theorem box23860_18_gram69_run32_eq : (box23860_18_gram69_run0.bind (run row23860Orientation.signs 32 0xa985a8759875a5b497a498b3a5b395b385b3ba93b96353b29562b3526352a34263427532b26142614351425192315421b3215321432194b064b091b061b021b0b960926042609160ba40)) = box23860_18_gram69_run32 := by decide +kernel

private def box23860_18_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram69_run32.bind (run row23860Orientation.signs 5 0xa985a8759875a5b497a4))).map Grid.toRows)
private def box23860_18_gram69_run64 : Option (Grid 12) := box23860_18_gram69_run64Rows.map Grid.ofRows
private theorem box23860_18_gram69_run64_eq : (box23860_18_gram69_run32.bind (run row23860Orientation.signs 5 0xa985a8759875a5b497a4)) = box23860_18_gram69_run64 := by decide +kernel

private theorem box23860_18_gram69_run : box23860_18_gram68_left.bind (run row23860Orientation.signs 69 0xa985a8759875a5b497a498b3a5b395b385b3ba93b96353b29562b3526352a34263427532b26142614351425192315421b3215321432194b064b091b061b021b0b960926042609160ba4074206120b2104210321021b57385a39490b3a24343b261b2a072b352605260427532b2614261b061b3514351b2514251b051405194b0b9609460325021505310) = box23860_18_gram69_run64 :=
  run_from_eq row23860Orientation.signs 32 37 0xa985a8759875a5b497a498b3a5b395b385b3ba93b96353b29562b3526352a34263427532b26142614351425192315421b3215321432194b064b091b061b021b0b960926042609160ba4074206120b2104210321021b57385a39490b3a24343b261b2a072b352605260427532b2614261b061b3514351b2514251b051405194b0b9609460325021505310 box23860_18_gram69_run0_eq (run_from_eq row23860Orientation.signs 32 5 0xa985a8759875a5b497a498b3a5b395b385b3ba93b96353b29562b3526352a34263427532b26142614351425192315421b3215321432194b064b091b061b021b0b960926042609160ba40 box23860_18_gram69_run32_eq (box23860_18_gram69_run64_eq))

def box23860_18_gram69 : Tree 12 := .close 69 0xa985a8759875a5b497a498b3a5b395b385b3ba93b96353b29562b3526352a34263427532b26142614351425192315421b3215321432194b064b091b061b021b0b960926042609160ba4074206120b2104210321021b57385a39490b3a24343b261b2a072b352605260427532b2614261b061b3514351b2514251b051405194b0b9609460325021505310
private theorem box23860_18_gram69_checked : box23860_18_gram69.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram68_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram69_run (by decide +kernel)

private def box23860_18_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram68_right.bind (run row23860Orientation.signs 32 0x63a9a375a5436352a5327532a640a540a3403210a3b9a0b97385a07264b0b960ba40a394a243a07294b0a394a243a372b3514351b051b96094604250215053103210))).map Grid.toRows)
private def box23860_18_gram70_run0 : Option (Grid 12) := box23860_18_gram70_run0Rows.map Grid.ofRows
private theorem box23860_18_gram70_run0_eq : (box23860_18_gram68_right.bind (run row23860Orientation.signs 32 0x63a9a375a5436352a5327532a640a540a3403210a3b9a0b97385a07264b0b960ba40a394a243a07294b0a394a243a372b3514351b051b96094604250215053103210)) = box23860_18_gram70_run0 := by decide +kernel

private def box23860_18_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram70_run0.bind (run row23860Orientation.signs 1 0x63a9))).map Grid.toRows)
private def box23860_18_gram70_run32 : Option (Grid 12) := box23860_18_gram70_run32Rows.map Grid.ofRows
private theorem box23860_18_gram70_run32_eq : (box23860_18_gram70_run0.bind (run row23860Orientation.signs 1 0x63a9)) = box23860_18_gram70_run32 := by decide +kernel

private theorem box23860_18_gram70_run : box23860_18_gram68_right.bind (run row23860Orientation.signs 33 0x63a9a375a5436352a5327532a640a540a3403210a3b9a0b97385a07264b0b960ba40a394a243a07294b0a394a243a372b3514351b051b96094604250215053103210) = box23860_18_gram70_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x63a9a375a5436352a5327532a640a540a3403210a3b9a0b97385a07264b0b960ba40a394a243a07294b0a394a243a372b3514351b051b96094604250215053103210 box23860_18_gram70_run0_eq (box23860_18_gram70_run32_eq)

def box23860_18_gram70 : Tree 12 := .close 33 0x63a9a375a5436352a5327532a640a540a3403210a3b9a0b97385a07264b0b960ba40a394a243a07294b0a394a243a372b3514351b051b96094604250215053103210
private theorem box23860_18_gram70_checked : box23860_18_gram70.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram68_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram70_run (by decide +kernel)

def box23860_18_gram68 : Tree 12 := .split 36 0x21b5a243a372b2614251432164b021b04260321021b56052b261b06164b021b0654021b5ba646052b261b06164b061b021b06540b261b06143514251405164b061b554b1b0512130 0 5 (176531518032806) box23860_18_gram69 box23860_18_gram70
private theorem box23860_18_gram68_checked : box23860_18_gram68.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram67_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram68_run box23860_18_gram68_left_eq box23860_18_gram68_right_eq box23860_18_gram69_checked box23860_18_gram70_checked

private def box23860_18_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram67_right.bind (run row23860Orientation.signs 24 0xb052b261b061602161b021b06120b21021b56042b261b061425164b061b021b061b521b554b1b261b061b05121303210))).map Grid.toRows)
private def box23860_18_gram71_run0 : Option (Grid 12) := box23860_18_gram71_run0Rows.map Grid.ofRows
private theorem box23860_18_gram71_run0_eq : (box23860_18_gram67_right.bind (run row23860Orientation.signs 24 0xb052b261b061602161b021b06120b21021b56042b261b061425164b061b021b061b521b554b1b261b061b05121303210)) = box23860_18_gram71_run0 := by decide +kernel

private theorem box23860_18_gram71_run : box23860_18_gram67_right.bind (run row23860Orientation.signs 24 0xb052b261b061602161b021b06120b21021b56042b261b061425164b061b021b061b521b554b1b261b061b05121303210) = box23860_18_gram71_run0 :=
  box23860_18_gram71_run0_eq

def box23860_18_gram71 : Tree 12 := .close 24 0xb052b261b061602161b021b06120b21021b56042b261b061425164b061b021b061b521b554b1b261b061b05121303210
private theorem box23860_18_gram71_checked : box23860_18_gram71.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram67_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram71_run (by decide +kernel)

def box23860_18_gram67 : Tree 12 := .split 17 0x21533210215370536052426065406140213032107385605270324051325021505310 1 11 (125870168894090) box23860_18_gram68 box23860_18_gram71
private theorem box23860_18_gram67_checked : box23860_18_gram67.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram66_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram67_run box23860_18_gram67_left_eq box23860_18_gram67_right_eq box23860_18_gram68_checked box23860_18_gram71_checked

private def box23860_18_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram66_right.bind (run row23860Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23860_18_gram72_run0 : Option (Grid 12) := box23860_18_gram72_run0Rows.map Grid.ofRows
private theorem box23860_18_gram72_run0_eq : (box23860_18_gram66_right.bind (run row23860Orientation.signs 2 0x73855310)) = box23860_18_gram72_run0 := by decide +kernel

private theorem box23860_18_gram72_run : box23860_18_gram66_right.bind (run row23860Orientation.signs 2 0x73855310) = box23860_18_gram72_run0 :=
  box23860_18_gram72_run0_eq

private def box23860_18_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram72_run0 0 0 1 11 (125870168894090) false).map Grid.toRows)
private def box23860_18_gram72_left : Option (Grid 12) := box23860_18_gram72_leftRows.map Grid.ofRows
private theorem box23860_18_gram72_left_eq : splitChild? row23860Orientation.signs box23860_18_gram72_run0 0 0 1 11 (125870168894090) false = box23860_18_gram72_left := by decide +kernel

private def box23860_18_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram72_run0 0 0 1 11 (125870168894090) true).map Grid.toRows)
private def box23860_18_gram72_right : Option (Grid 12) := box23860_18_gram72_rightRows.map Grid.ofRows
private theorem box23860_18_gram72_right_eq : splitChild? row23860Orientation.signs box23860_18_gram72_run0 0 0 1 11 (125870168894090) true = box23860_18_gram72_right := by decide +kernel

private def box23860_18_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram72_left.bind (run row23860Orientation.signs 7 0x42534351405161b061b554b1b051))).map Grid.toRows)
private def box23860_18_gram73_run0 : Option (Grid 12) := box23860_18_gram73_run0Rows.map Grid.ofRows
private theorem box23860_18_gram73_run0_eq : (box23860_18_gram72_left.bind (run row23860Orientation.signs 7 0x42534351405161b061b554b1b051)) = box23860_18_gram73_run0 := by decide +kernel

private theorem box23860_18_gram73_run : box23860_18_gram72_left.bind (run row23860Orientation.signs 7 0x42534351405161b061b554b1b051) = box23860_18_gram73_run0 :=
  box23860_18_gram73_run0_eq

private def box23860_18_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram73_run0 0 0 0 5 (197042188847184) false).map Grid.toRows)
private def box23860_18_gram73_left : Option (Grid 12) := box23860_18_gram73_leftRows.map Grid.ofRows
private theorem box23860_18_gram73_left_eq : splitChild? row23860Orientation.signs box23860_18_gram73_run0 0 0 0 5 (197042188847184) false = box23860_18_gram73_left := by decide +kernel

private def box23860_18_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram73_run0 0 0 0 5 (197042188847184) true).map Grid.toRows)
private def box23860_18_gram73_right : Option (Grid 12) := box23860_18_gram73_rightRows.map Grid.ofRows
private theorem box23860_18_gram73_right_eq : splitChild? row23860Orientation.signs box23860_18_gram73_run0 0 0 0 5 (197042188847184) true = box23860_18_gram73_right := by decide +kernel

private def box23860_18_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram73_left.bind (run row23860Orientation.signs 32 0x43904360943063a960a9a37590a4a5439043a072a532753294b094a0b960a640a3b9a0b973a5a37590a4a253a5439043a0726052a53294a0ba40a5406540a340a240a3b9a0b9a0724260ba40a243a072605242606540a39442537053a243a372605294b064b0b96042606540321073854253a243a372605270324261b35143514251b05140513250215065405310))).map Grid.toRows)
private def box23860_18_gram74_run0 : Option (Grid 12) := box23860_18_gram74_run0Rows.map Grid.ofRows
private theorem box23860_18_gram74_run0_eq : (box23860_18_gram73_left.bind (run row23860Orientation.signs 32 0x43904360943063a960a9a37590a4a5439043a072a532753294b094a0b960a640a3b9a0b973a5a37590a4a253a5439043a0726052a53294a0ba40a5406540a340a240a3b9a0b9a0724260ba40a243a072605242606540a39442537053a243a372605294b064b0b96042606540321073854253a243a372605270324261b35143514251b05140513250215065405310)) = box23860_18_gram74_run0 := by decide +kernel

private def box23860_18_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram74_run0.bind (run row23860Orientation.signs 32 0x43904360943063a960a9a37590a4a5439043a072a532753294b094a0b960a640a3b9a0b973a5a37590a4a253a5439043a0726052a53294a0ba40a5406540a340a240a3b9a0b9a0724260ba40a243))).map Grid.toRows)
private def box23860_18_gram74_run32 : Option (Grid 12) := box23860_18_gram74_run32Rows.map Grid.ofRows
private theorem box23860_18_gram74_run32_eq : (box23860_18_gram74_run0.bind (run row23860Orientation.signs 32 0x43904360943063a960a9a37590a4a5439043a072a532753294b094a0b960a640a3b9a0b973a5a37590a4a253a5439043a0726052a53294a0ba40a5406540a340a240a3b9a0b9a0724260ba40a243)) = box23860_18_gram74_run32 := by decide +kernel

private def box23860_18_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram74_run32.bind (run row23860Orientation.signs 7 0x43904360943063a960a9a37590a4))).map Grid.toRows)
private def box23860_18_gram74_run64 : Option (Grid 12) := box23860_18_gram74_run64Rows.map Grid.ofRows
private theorem box23860_18_gram74_run64_eq : (box23860_18_gram74_run32.bind (run row23860Orientation.signs 7 0x43904360943063a960a9a37590a4)) = box23860_18_gram74_run64 := by decide +kernel

private theorem box23860_18_gram74_run : box23860_18_gram73_left.bind (run row23860Orientation.signs 71 0x43904360943063a960a9a37590a4a5439043a072a532753294b094a0b960a640a3b9a0b973a5a37590a4a253a5439043a0726052a53294a0ba40a5406540a340a240a3b9a0b9a0724260ba40a243a072605242606540a39442537053a243a372605294b064b0b96042606540321073854253a243a372605270324261b35143514251b05140513250215065405310) = box23860_18_gram74_run64 :=
  run_from_eq row23860Orientation.signs 32 39 0x43904360943063a960a9a37590a4a5439043a072a532753294b094a0b960a640a3b9a0b973a5a37590a4a253a5439043a0726052a53294a0ba40a5406540a340a240a3b9a0b9a0724260ba40a243a072605242606540a39442537053a243a372605294b064b0b96042606540321073854253a243a372605270324261b35143514251b05140513250215065405310 box23860_18_gram74_run0_eq (run_from_eq row23860Orientation.signs 32 7 0x43904360943063a960a9a37590a4a5439043a072a532753294b094a0b960a640a3b9a0b973a5a37590a4a253a5439043a0726052a53294a0ba40a5406540a340a240a3b9a0b9a0724260ba40a243 box23860_18_gram74_run32_eq (box23860_18_gram74_run64_eq))

def box23860_18_gram74 : Tree 12 := .close 71 0x43904360943063a960a9a37590a4a5439043a072a532753294b094a0b960a640a3b9a0b973a5a37590a4a253a5439043a0726052a53294a0ba40a5406540a340a240a3b9a0b9a0724260ba40a243a072605242606540a39442537053a243a372605294b064b0b96042606540321073854253a243a372605270324261b35143514251b05140513250215065405310
private theorem box23860_18_gram74_checked : box23860_18_gram74.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram73_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram74_run (by decide +kernel)

private def box23860_18_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram73_right.bind (run row23860Orientation.signs 32 0x4096904394a09043a07294a0a243a072a2b0ba40a3b9a0b9a072a2b0ba40a0b9a0b1ba40a1b4a072ba40a243a07270323210a394ba6442532153a243a37294b064b0b96032107385b25342532153a243a372b3514351b251b051325021505310))).map Grid.toRows)
private def box23860_18_gram75_run0 : Option (Grid 12) := box23860_18_gram75_run0Rows.map Grid.ofRows
private theorem box23860_18_gram75_run0_eq : (box23860_18_gram73_right.bind (run row23860Orientation.signs 32 0x4096904394a09043a07294a0a243a072a2b0ba40a3b9a0b9a072a2b0ba40a0b9a0b1ba40a1b4a072ba40a243a07270323210a394ba6442532153a243a37294b064b0b96032107385b25342532153a243a372b3514351b251b051325021505310)) = box23860_18_gram75_run0 := by decide +kernel

private def box23860_18_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram75_run0.bind (run row23860Orientation.signs 16 0x4096904394a09043a07294a0a243a072a2b0ba40a3b9a0b9a072a2b0ba40a0b9))).map Grid.toRows)
private def box23860_18_gram75_run32 : Option (Grid 12) := box23860_18_gram75_run32Rows.map Grid.ofRows
private theorem box23860_18_gram75_run32_eq : (box23860_18_gram75_run0.bind (run row23860Orientation.signs 16 0x4096904394a09043a07294a0a243a072a2b0ba40a3b9a0b9a072a2b0ba40a0b9)) = box23860_18_gram75_run32 := by decide +kernel

private theorem box23860_18_gram75_run : box23860_18_gram73_right.bind (run row23860Orientation.signs 48 0x4096904394a09043a07294a0a243a072a2b0ba40a3b9a0b9a072a2b0ba40a0b9a0b1ba40a1b4a072ba40a243a07270323210a394ba6442532153a243a37294b064b0b96032107385b25342532153a243a372b3514351b251b051325021505310) = box23860_18_gram75_run32 :=
  run_from_eq row23860Orientation.signs 32 16 0x4096904394a09043a07294a0a243a072a2b0ba40a3b9a0b9a072a2b0ba40a0b9a0b1ba40a1b4a072ba40a243a07270323210a394ba6442532153a243a37294b064b0b96032107385b25342532153a243a372b3514351b251b051325021505310 box23860_18_gram75_run0_eq (box23860_18_gram75_run32_eq)

def box23860_18_gram75 : Tree 12 := .close 48 0x4096904394a09043a07294a0a243a072a2b0ba40a3b9a0b9a072a2b0ba40a0b9a0b1ba40a1b4a072ba40a243a07270323210a394ba6442532153a243a37294b064b0b96032107385b25342532153a243a372b3514351b251b051325021505310
private theorem box23860_18_gram75_checked : box23860_18_gram75.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram73_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram75_run (by decide +kernel)

def box23860_18_gram73 : Tree 12 := .split 7 0x42534351405161b061b554b1b051 0 5 (197042188847184) box23860_18_gram74 box23860_18_gram75
private theorem box23860_18_gram73_checked : box23860_18_gram73.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram72_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram73_run box23860_18_gram73_left_eq box23860_18_gram73_right_eq box23860_18_gram74_checked box23860_18_gram75_checked

private def box23860_18_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram72_right.bind (run row23860Orientation.signs 20 0xa243a3726052321021b542532153b261426161b06540321021b521534351405161b554b1b261b051))).map Grid.toRows)
private def box23860_18_gram76_run0 : Option (Grid 12) := box23860_18_gram76_run0Rows.map Grid.ofRows
private theorem box23860_18_gram76_run0_eq : (box23860_18_gram72_right.bind (run row23860Orientation.signs 20 0xa243a3726052321021b542532153b261426161b06540321021b521534351405161b554b1b261b051)) = box23860_18_gram76_run0 := by decide +kernel

private theorem box23860_18_gram76_run : box23860_18_gram72_right.bind (run row23860Orientation.signs 20 0xa243a3726052321021b542532153b261426161b06540321021b521534351405161b554b1b261b051) = box23860_18_gram76_run0 :=
  box23860_18_gram76_run0_eq

private def box23860_18_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram76_run0 0 0 0 5 (197042188847184) false).map Grid.toRows)
private def box23860_18_gram76_left : Option (Grid 12) := box23860_18_gram76_leftRows.map Grid.ofRows
private theorem box23860_18_gram76_left_eq : splitChild? row23860Orientation.signs box23860_18_gram76_run0 0 0 0 5 (197042188847184) false = box23860_18_gram76_left := by decide +kernel

private def box23860_18_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram76_run0 0 0 0 5 (197042188847184) true).map Grid.toRows)
private def box23860_18_gram76_right : Option (Grid 12) := box23860_18_gram76_rightRows.map Grid.ofRows
private theorem box23860_18_gram76_right_eq : splitChild? row23860Orientation.signs box23860_18_gram76_run0 0 0 0 5 (197042188847184) true = box23860_18_gram76_right := by decide +kernel

private def box23860_18_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram76_left.bind (run row23860Orientation.signs 32 0xa064a69360939043a0726352436161b094a0a640a3409430a3b9a0b963a9a37590a4a253a5439043a0726052a5327532b32194b0a2b094a0b960ba40a640a5406540a3403210a3b9a0b921b5a39490b3b253a0726052b261b32194b0b960ba406540321021b590b3a243a372a07260527032b261425164b0b96042606540321021b57385b253a243a3726052b2614261b3514351b051405142503250215065405310))).map Grid.toRows)
private def box23860_18_gram77_run0 : Option (Grid 12) := box23860_18_gram77_run0Rows.map Grid.ofRows
private theorem box23860_18_gram77_run0_eq : (box23860_18_gram76_left.bind (run row23860Orientation.signs 32 0xa064a69360939043a0726352436161b094a0a640a3409430a3b9a0b963a9a37590a4a253a5439043a0726052a5327532b32194b0a2b094a0b960ba40a640a5406540a3403210a3b9a0b921b5a39490b3b253a0726052b261b32194b0b960ba406540321021b590b3a243a372a07260527032b261425164b0b96042606540321021b57385b253a243a3726052b2614261b3514351b051405142503250215065405310)) = box23860_18_gram77_run0 := by decide +kernel

private def box23860_18_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram77_run0.bind (run row23860Orientation.signs 32 0xa064a69360939043a0726352436161b094a0a640a3409430a3b9a0b963a9a37590a4a253a5439043a0726052a5327532b32194b0a2b094a0b960ba40a640a5406540a3403210a3b9a0b921b5a39490b3b253a0726052b261b32194b0b960ba406540))).map Grid.toRows)
private def box23860_18_gram77_run32 : Option (Grid 12) := box23860_18_gram77_run32Rows.map Grid.ofRows
private theorem box23860_18_gram77_run32_eq : (box23860_18_gram77_run0.bind (run row23860Orientation.signs 32 0xa064a69360939043a0726352436161b094a0a640a3409430a3b9a0b963a9a37590a4a253a5439043a0726052a5327532b32194b0a2b094a0b960ba40a640a5406540a3403210a3b9a0b921b5a39490b3b253a0726052b261b32194b0b960ba406540)) = box23860_18_gram77_run32 := by decide +kernel

private def box23860_18_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram77_run32.bind (run row23860Orientation.signs 17 0xa064a69360939043a0726352436161b094a0a640a3409430a3b9a0b963a9a37590a4))).map Grid.toRows)
private def box23860_18_gram77_run64 : Option (Grid 12) := box23860_18_gram77_run64Rows.map Grid.ofRows
private theorem box23860_18_gram77_run64_eq : (box23860_18_gram77_run32.bind (run row23860Orientation.signs 17 0xa064a69360939043a0726352436161b094a0a640a3409430a3b9a0b963a9a37590a4)) = box23860_18_gram77_run64 := by decide +kernel

private theorem box23860_18_gram77_run : box23860_18_gram76_left.bind (run row23860Orientation.signs 81 0xa064a69360939043a0726352436161b094a0a640a3409430a3b9a0b963a9a37590a4a253a5439043a0726052a5327532b32194b0a2b094a0b960ba40a640a5406540a3403210a3b9a0b921b5a39490b3b253a0726052b261b32194b0b960ba406540321021b590b3a243a372a07260527032b261425164b0b96042606540321021b57385b253a243a3726052b2614261b3514351b051405142503250215065405310) = box23860_18_gram77_run64 :=
  run_from_eq row23860Orientation.signs 32 49 0xa064a69360939043a0726352436161b094a0a640a3409430a3b9a0b963a9a37590a4a253a5439043a0726052a5327532b32194b0a2b094a0b960ba40a640a5406540a3403210a3b9a0b921b5a39490b3b253a0726052b261b32194b0b960ba406540321021b590b3a243a372a07260527032b261425164b0b96042606540321021b57385b253a243a3726052b2614261b3514351b051405142503250215065405310 box23860_18_gram77_run0_eq (run_from_eq row23860Orientation.signs 32 17 0xa064a69360939043a0726352436161b094a0a640a3409430a3b9a0b963a9a37590a4a253a5439043a0726052a5327532b32194b0a2b094a0b960ba40a640a5406540a3403210a3b9a0b921b5a39490b3b253a0726052b261b32194b0b960ba406540 box23860_18_gram77_run32_eq (box23860_18_gram77_run64_eq))

def box23860_18_gram77 : Tree 12 := .close 81 0xa064a69360939043a0726352436161b094a0a640a3409430a3b9a0b963a9a37590a4a253a5439043a0726052a5327532b32194b0a2b094a0b960ba40a640a5406540a3403210a3b9a0b921b5a39490b3b253a0726052b261b32194b0b960ba406540321021b590b3a243a372a07260527032b261425164b0b96042606540321021b57385b253a243a3726052b2614261b3514351b051405142503250215065405310
private theorem box23860_18_gram77_checked : box23860_18_gram77.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram76_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram77_run (by decide +kernel)

private def box23860_18_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram76_right.bind (run row23860Orientation.signs 32 0x94a0943090a49043a07294b094a0b960a253a5439043a072a532a2b094a0ba40a540a340a3b9a0b9a072b960ba40a243a0726052703242613210a39442532153a24365b2a37294b0b960426032107385b25342532153a243a372b3514351b0514051425021505310))).map Grid.toRows)
private def box23860_18_gram78_run0 : Option (Grid 12) := box23860_18_gram78_run0Rows.map Grid.ofRows
private theorem box23860_18_gram78_run0_eq : (box23860_18_gram76_right.bind (run row23860Orientation.signs 32 0x94a0943090a49043a07294b094a0b960a253a5439043a072a532a2b094a0ba40a540a340a3b9a0b9a072b960ba40a243a0726052703242613210a39442532153a24365b2a37294b0b960426032107385b25342532153a243a372b3514351b0514051425021505310)) = box23860_18_gram78_run0 := by decide +kernel

private def box23860_18_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram78_run0.bind (run row23860Orientation.signs 20 0x94a0943090a49043a07294b094a0b960a253a5439043a072a532a2b094a0ba40a540a340a3b9a0b9))).map Grid.toRows)
private def box23860_18_gram78_run32 : Option (Grid 12) := box23860_18_gram78_run32Rows.map Grid.ofRows
private theorem box23860_18_gram78_run32_eq : (box23860_18_gram78_run0.bind (run row23860Orientation.signs 20 0x94a0943090a49043a07294b094a0b960a253a5439043a072a532a2b094a0ba40a540a340a3b9a0b9)) = box23860_18_gram78_run32 := by decide +kernel

private theorem box23860_18_gram78_run : box23860_18_gram76_right.bind (run row23860Orientation.signs 52 0x94a0943090a49043a07294b094a0b960a253a5439043a072a532a2b094a0ba40a540a340a3b9a0b9a072b960ba40a243a0726052703242613210a39442532153a24365b2a37294b0b960426032107385b25342532153a243a372b3514351b0514051425021505310) = box23860_18_gram78_run32 :=
  run_from_eq row23860Orientation.signs 32 20 0x94a0943090a49043a07294b094a0b960a253a5439043a072a532a2b094a0ba40a540a340a3b9a0b9a072b960ba40a243a0726052703242613210a39442532153a24365b2a37294b0b960426032107385b25342532153a243a372b3514351b0514051425021505310 box23860_18_gram78_run0_eq (box23860_18_gram78_run32_eq)

def box23860_18_gram78 : Tree 12 := .close 52 0x94a0943090a49043a07294b094a0b960a253a5439043a072a532a2b094a0ba40a540a340a3b9a0b9a072b960ba40a243a0726052703242613210a39442532153a24365b2a37294b0b960426032107385b25342532153a243a372b3514351b0514051425021505310
private theorem box23860_18_gram78_checked : box23860_18_gram78.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram76_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram78_run (by decide +kernel)

def box23860_18_gram76 : Tree 12 := .split 20 0xa243a3726052321021b542532153b261426161b06540321021b521534351405161b554b1b261b051 0 5 (197042188847184) box23860_18_gram77 box23860_18_gram78
private theorem box23860_18_gram76_checked : box23860_18_gram76.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram72_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram76_run box23860_18_gram76_left_eq box23860_18_gram76_right_eq box23860_18_gram77_checked box23860_18_gram78_checked

def box23860_18_gram72 : Tree 12 := .split 2 0x73855310 1 11 (125870168894090) box23860_18_gram73 box23860_18_gram76
private theorem box23860_18_gram72_checked : box23860_18_gram72.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram66_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram72_run box23860_18_gram72_left_eq box23860_18_gram72_right_eq box23860_18_gram73_checked box23860_18_gram76_checked

def box23860_18_gram66 : Tree 12 := .split 3 0x61b5654054b1 0 5 (186786853439995) box23860_18_gram67 box23860_18_gram72
private theorem box23860_18_gram66_checked : box23860_18_gram66.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram65_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram66_run box23860_18_gram66_left_eq box23860_18_gram66_right_eq box23860_18_gram67_checked box23860_18_gram72_checked

private def box23860_18_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram65_right.bind (run row23860Orientation.signs 30 0x21b5b26121b52153b261321021b52153b26164b0321061b521b52153b261b061654061b521b565b2b261405161b5a1b4b25365b254b1b351b251b051))).map Grid.toRows)
private def box23860_18_gram79_run0 : Option (Grid 12) := box23860_18_gram79_run0Rows.map Grid.ofRows
private theorem box23860_18_gram79_run0_eq : (box23860_18_gram65_right.bind (run row23860Orientation.signs 30 0x21b5b26121b52153b261321021b52153b26164b0321061b521b52153b261b061654061b521b565b2b261405161b5a1b4b25365b254b1b351b251b051)) = box23860_18_gram79_run0 := by decide +kernel

private theorem box23860_18_gram79_run : box23860_18_gram65_right.bind (run row23860Orientation.signs 30 0x21b5b26121b52153b261321021b52153b26164b0321061b521b52153b261b061654061b521b565b2b261405161b5a1b4b25365b254b1b351b251b051) = box23860_18_gram79_run0 :=
  box23860_18_gram79_run0_eq

private def box23860_18_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram79_run0 0 0 0 5 (186786853439995) false).map Grid.toRows)
private def box23860_18_gram79_left : Option (Grid 12) := box23860_18_gram79_leftRows.map Grid.ofRows
private theorem box23860_18_gram79_left_eq : splitChild? row23860Orientation.signs box23860_18_gram79_run0 0 0 0 5 (186786853439995) false = box23860_18_gram79_left := by decide +kernel

private def box23860_18_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram79_run0 0 0 0 5 (186786853439995) true).map Grid.toRows)
private def box23860_18_gram79_right : Option (Grid 12) := box23860_18_gram79_rightRows.map Grid.ofRows
private theorem box23860_18_gram79_right_eq : splitChild? row23860Orientation.signs box23860_18_gram79_run0 0 0 0 5 (186786853439995) true = box23860_18_gram79_right := by decide +kernel

private def box23860_18_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram79_left.bind (run row23860Orientation.signs 28 0x21b521b4b253b352b26153414231b321432161b021b042606120321021b5b253b3526052b261b3514351b251b05140512150654053103210))).map Grid.toRows)
private def box23860_18_gram80_run0 : Option (Grid 12) := box23860_18_gram80_run0Rows.map Grid.ofRows
private theorem box23860_18_gram80_run0_eq : (box23860_18_gram79_left.bind (run row23860Orientation.signs 28 0x21b521b4b253b352b26153414231b321432161b021b042606120321021b5b253b3526052b261b3514351b251b05140512150654053103210)) = box23860_18_gram80_run0 := by decide +kernel

private theorem box23860_18_gram80_run : box23860_18_gram79_left.bind (run row23860Orientation.signs 28 0x21b521b4b253b352b26153414231b321432161b021b042606120321021b5b253b3526052b261b3514351b251b05140512150654053103210) = box23860_18_gram80_run0 :=
  box23860_18_gram80_run0_eq

def box23860_18_gram80 : Tree 12 := .close 28 0x21b521b4b253b352b26153414231b321432161b021b042606120321021b5b253b3526052b261b3514351b251b05140512150654053103210
private theorem box23860_18_gram80_checked : box23860_18_gram80.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram79_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram80_run (by decide +kernel)

private def box23860_18_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram79_right.bind (run row23860Orientation.signs 11 0x61b521b5215365b2b26132107385b2532153b3515310))).map Grid.toRows)
private def box23860_18_gram81_run0 : Option (Grid 12) := box23860_18_gram81_run0Rows.map Grid.ofRows
private theorem box23860_18_gram81_run0_eq : (box23860_18_gram79_right.bind (run row23860Orientation.signs 11 0x61b521b5215365b2b26132107385b2532153b3515310)) = box23860_18_gram81_run0 := by decide +kernel

private theorem box23860_18_gram81_run : box23860_18_gram79_right.bind (run row23860Orientation.signs 11 0x61b521b5215365b2b26132107385b2532153b3515310) = box23860_18_gram81_run0 :=
  box23860_18_gram81_run0_eq

private def box23860_18_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram81_run0 0 0 1 11 (148659671567907) false).map Grid.toRows)
private def box23860_18_gram81_left : Option (Grid 12) := box23860_18_gram81_leftRows.map Grid.ofRows
private theorem box23860_18_gram81_left_eq : splitChild? row23860Orientation.signs box23860_18_gram81_run0 0 0 1 11 (148659671567907) false = box23860_18_gram81_left := by decide +kernel

private def box23860_18_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram81_run0 0 0 1 11 (148659671567907) true).map Grid.toRows)
private def box23860_18_gram81_right : Option (Grid 12) := box23860_18_gram81_rightRows.map Grid.ofRows
private theorem box23860_18_gram81_right_eq : splitChild? row23860Orientation.signs box23860_18_gram81_run0 0 0 1 11 (148659671567907) true = box23860_18_gram81_right := by decide +kernel

private def box23860_18_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram81_left.bind (run row23860Orientation.signs 32 0xa39595a4a3549453a5439543a342a532436194a03210a3b963a9957697a52153a5439543a243904365b2a0729562b352a342a532423194a0ba40a640a340a240a3b9a0b921b5a372a072a2b1b26142317621b321432194b064b092b061b0b9604260ba40321021b571b492b3b2532153a543a172a0726042b7327032b2614231b321432174207120321021b571b4b2532153a243a372b2614231b3214321b9604260b7207420321021b52153a243b261435142514051321061b521b52153a3726052b732703254b1b261b05142603210))).map Grid.toRows)
private def box23860_18_gram82_run0 : Option (Grid 12) := box23860_18_gram82_run0Rows.map Grid.ofRows
private theorem box23860_18_gram82_run0_eq : (box23860_18_gram81_left.bind (run row23860Orientation.signs 32 0xa39595a4a3549453a5439543a342a532436194a03210a3b963a9957697a52153a5439543a243904365b2a0729562b352a342a532423194a0ba40a640a340a240a3b9a0b921b5a372a072a2b1b26142317621b321432194b064b092b061b0b9604260ba40321021b571b492b3b2532153a543a172a0726042b7327032b2614231b321432174207120321021b571b4b2532153a243a372b2614231b3214321b9604260b7207420321021b52153a243b261435142514051321061b521b52153a3726052b732703254b1b261b05142603210)) = box23860_18_gram82_run0 := by decide +kernel

private def box23860_18_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram82_run0.bind (run row23860Orientation.signs 32 0xa39595a4a3549453a5439543a342a532436194a03210a3b963a9957697a52153a5439543a243904365b2a0729562b352a342a532423194a0ba40a640a340a240a3b9a0b921b5a372a072a2b1b26142317621b321432194b064b092b061b0b9604260ba40321021b571b492b3b2532153a543a172a0726042b7327032b2614231b321432174207120321021b571b4b253))).map Grid.toRows)
private def box23860_18_gram82_run32 : Option (Grid 12) := box23860_18_gram82_run32Rows.map Grid.ofRows
private theorem box23860_18_gram82_run32_eq : (box23860_18_gram82_run0.bind (run row23860Orientation.signs 32 0xa39595a4a3549453a5439543a342a532436194a03210a3b963a9957697a52153a5439543a243904365b2a0729562b352a342a532423194a0ba40a640a340a240a3b9a0b921b5a372a072a2b1b26142317621b321432194b064b092b061b0b9604260ba40321021b571b492b3b2532153a543a172a0726042b7327032b2614231b321432174207120321021b571b4b253)) = box23860_18_gram82_run32 := by decide +kernel

private def box23860_18_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram82_run32.bind (run row23860Orientation.signs 32 0xa39595a4a3549453a5439543a342a532436194a03210a3b963a9957697a52153a5439543a243904365b2a0729562b352a342a532423194a0ba40a640a340a240a3b9a0b921b5a372a072a2b1b2614231))).map Grid.toRows)
private def box23860_18_gram82_run64 : Option (Grid 12) := box23860_18_gram82_run64Rows.map Grid.ofRows
private theorem box23860_18_gram82_run64_eq : (box23860_18_gram82_run32.bind (run row23860Orientation.signs 32 0xa39595a4a3549453a5439543a342a532436194a03210a3b963a9957697a52153a5439543a243904365b2a0729562b352a342a532423194a0ba40a640a340a240a3b9a0b921b5a372a072a2b1b2614231)) = box23860_18_gram82_run64 := by decide +kernel

private def box23860_18_gram82_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram82_run64.bind (run row23860Orientation.signs 8 0xa39595a4a3549453a5439543a342a532))).map Grid.toRows)
private def box23860_18_gram82_run96 : Option (Grid 12) := box23860_18_gram82_run96Rows.map Grid.ofRows
private theorem box23860_18_gram82_run96_eq : (box23860_18_gram82_run64.bind (run row23860Orientation.signs 8 0xa39595a4a3549453a5439543a342a532)) = box23860_18_gram82_run96 := by decide +kernel

private theorem box23860_18_gram82_run : box23860_18_gram81_left.bind (run row23860Orientation.signs 104 0xa39595a4a3549453a5439543a342a532436194a03210a3b963a9957697a52153a5439543a243904365b2a0729562b352a342a532423194a0ba40a640a340a240a3b9a0b921b5a372a072a2b1b26142317621b321432194b064b092b061b0b9604260ba40321021b571b492b3b2532153a543a172a0726042b7327032b2614231b321432174207120321021b571b4b2532153a243a372b2614231b3214321b9604260b7207420321021b52153a243b261435142514051321061b521b52153a3726052b732703254b1b261b05142603210) = box23860_18_gram82_run96 :=
  run_from_eq row23860Orientation.signs 32 72 0xa39595a4a3549453a5439543a342a532436194a03210a3b963a9957697a52153a5439543a243904365b2a0729562b352a342a532423194a0ba40a640a340a240a3b9a0b921b5a372a072a2b1b26142317621b321432194b064b092b061b0b9604260ba40321021b571b492b3b2532153a543a172a0726042b7327032b2614231b321432174207120321021b571b4b2532153a243a372b2614231b3214321b9604260b7207420321021b52153a243b261435142514051321061b521b52153a3726052b732703254b1b261b05142603210 box23860_18_gram82_run0_eq (run_from_eq row23860Orientation.signs 32 40 0xa39595a4a3549453a5439543a342a532436194a03210a3b963a9957697a52153a5439543a243904365b2a0729562b352a342a532423194a0ba40a640a340a240a3b9a0b921b5a372a072a2b1b26142317621b321432194b064b092b061b0b9604260ba40321021b571b492b3b2532153a543a172a0726042b7327032b2614231b321432174207120321021b571b4b253 box23860_18_gram82_run32_eq (run_from_eq row23860Orientation.signs 32 8 0xa39595a4a3549453a5439543a342a532436194a03210a3b963a9957697a52153a5439543a243904365b2a0729562b352a342a532423194a0ba40a640a340a240a3b9a0b921b5a372a072a2b1b2614231 box23860_18_gram82_run64_eq (box23860_18_gram82_run96_eq)))

def box23860_18_gram82 : Tree 12 := .close 104 0xa39595a4a3549453a5439543a342a532436194a03210a3b963a9957697a52153a5439543a243904365b2a0729562b352a342a532423194a0ba40a640a340a240a3b9a0b921b5a372a072a2b1b26142317621b321432194b064b092b061b0b9604260ba40321021b571b492b3b2532153a543a172a0726042b7327032b2614231b321432174207120321021b571b4b2532153a243a372b2614231b3214321b9604260b7207420321021b52153a243b261435142514051321061b521b52153a3726052b732703254b1b261b05142603210
private theorem box23860_18_gram82_checked : box23860_18_gram82.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram81_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram82_run (by decide +kernel)

private def box23860_18_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram81_right.bind (run row23860Orientation.signs 11 0x10b3b352b261325121b0612021b5b253b261b351b051))).map Grid.toRows)
private def box23860_18_gram83_run0 : Option (Grid 12) := box23860_18_gram83_run0Rows.map Grid.ofRows
private theorem box23860_18_gram83_run0_eq : (box23860_18_gram81_right.bind (run row23860Orientation.signs 11 0x10b3b352b261325121b0612021b5b253b261b351b051)) = box23860_18_gram83_run0 := by decide +kernel

private theorem box23860_18_gram83_run : box23860_18_gram81_right.bind (run row23860Orientation.signs 11 0x10b3b352b261325121b0612021b5b253b261b351b051) = box23860_18_gram83_run0 :=
  box23860_18_gram83_run0_eq

def box23860_18_gram83 : Tree 12 := .close 11 0x10b3b352b261325121b0612021b5b253b261b351b051
private theorem box23860_18_gram83_checked : box23860_18_gram83.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram81_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram83_run (by decide +kernel)

def box23860_18_gram81 : Tree 12 := .split 11 0x61b521b5215365b2b26132107385b2532153b3515310 1 11 (148659671567907) box23860_18_gram82 box23860_18_gram83
private theorem box23860_18_gram81_checked : box23860_18_gram81.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram79_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram81_run box23860_18_gram81_left_eq box23860_18_gram81_right_eq box23860_18_gram82_checked box23860_18_gram83_checked

def box23860_18_gram79 : Tree 12 := .split 30 0x21b5b26121b52153b261321021b52153b26164b0321061b521b52153b261b061654061b521b565b2b261405161b5a1b4b25365b254b1b351b251b051 0 5 (186786853439995) box23860_18_gram80 box23860_18_gram81
private theorem box23860_18_gram79_checked : box23860_18_gram79.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram65_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram79_run box23860_18_gram79_left_eq box23860_18_gram79_right_eq box23860_18_gram80_checked box23860_18_gram81_checked

def box23860_18_gram65 : Tree 12 := .split 1 0x5310 1 11 (137264920230999) box23860_18_gram66 box23860_18_gram79
private theorem box23860_18_gram65_checked : box23860_18_gram65.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram63_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram65_run box23860_18_gram65_left_eq box23860_18_gram65_right_eq box23860_18_gram66_checked box23860_18_gram79_checked

def box23860_18_gram63 : Tree 12 := .split 0 0x0 0 5 (166276182625617) box23860_18_gram64 box23860_18_gram65
private theorem box23860_18_gram63_checked : box23860_18_gram63.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram62_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram63_run box23860_18_gram63_left_eq box23860_18_gram63_right_eq box23860_18_gram64_checked box23860_18_gram65_checked

private def box23860_18_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram62_right.bind (run row23860Orientation.signs 31 0x21b5b265b253215365b25021321021b5b265b253215365b2321021b5b265b253215365b2321021b5b265b253215365b2321021b5b265215365b2b253b351))).map Grid.toRows)
private def box23860_18_gram84_run0 : Option (Grid 12) := box23860_18_gram84_run0Rows.map Grid.ofRows
private theorem box23860_18_gram84_run0_eq : (box23860_18_gram62_right.bind (run row23860Orientation.signs 31 0x21b5b265b253215365b25021321021b5b265b253215365b2321021b5b265b253215365b2321021b5b265b253215365b2321021b5b265215365b2b253b351)) = box23860_18_gram84_run0 := by decide +kernel

private theorem box23860_18_gram84_run : box23860_18_gram62_right.bind (run row23860Orientation.signs 31 0x21b5b265b253215365b25021321021b5b265b253215365b2321021b5b265b253215365b2321021b5b265b253215365b2321021b5b265215365b2b253b351) = box23860_18_gram84_run0 :=
  box23860_18_gram84_run0_eq

private def box23860_18_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram84_run0 0 0 0 5 (174245659433392) false).map Grid.toRows)
private def box23860_18_gram84_left : Option (Grid 12) := box23860_18_gram84_leftRows.map Grid.ofRows
private theorem box23860_18_gram84_left_eq : splitChild? row23860Orientation.signs box23860_18_gram84_run0 0 0 0 5 (174245659433392) false = box23860_18_gram84_left := by decide +kernel

private def box23860_18_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram84_run0 0 0 0 5 (174245659433392) true).map Grid.toRows)
private def box23860_18_gram84_right : Option (Grid 12) := box23860_18_gram84_rightRows.map Grid.ofRows
private theorem box23860_18_gram84_right_eq : splitChild? row23860Orientation.signs box23860_18_gram84_run0 0 0 0 5 (174245659433392) true = box23860_18_gram84_right := by decide +kernel

private def box23860_18_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram84_left.bind (run row23860Orientation.signs 6 0x62b5b25365b2b35153103210))).map Grid.toRows)
private def box23860_18_gram85_run0 : Option (Grid 12) := box23860_18_gram85_run0Rows.map Grid.ofRows
private theorem box23860_18_gram85_run0_eq : (box23860_18_gram84_left.bind (run row23860Orientation.signs 6 0x62b5b25365b2b35153103210)) = box23860_18_gram85_run0 := by decide +kernel

private theorem box23860_18_gram85_run : box23860_18_gram84_left.bind (run row23860Orientation.signs 6 0x62b5b25365b2b35153103210) = box23860_18_gram85_run0 :=
  box23860_18_gram85_run0_eq

def box23860_18_gram85 : Tree 12 := .close 6 0x62b5b25365b2b35153103210
private theorem box23860_18_gram85_checked : box23860_18_gram85.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram84_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram85_run (by decide +kernel)

private def box23860_18_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram84_right.bind (run row23860Orientation.signs 13 0xb21021b5b26565b2b062b260b130b253b0626052b351b0515310))).map Grid.toRows)
private def box23860_18_gram86_run0 : Option (Grid 12) := box23860_18_gram86_run0Rows.map Grid.ofRows
private theorem box23860_18_gram86_run0_eq : (box23860_18_gram84_right.bind (run row23860Orientation.signs 13 0xb21021b5b26565b2b062b260b130b253b0626052b351b0515310)) = box23860_18_gram86_run0 := by decide +kernel

private theorem box23860_18_gram86_run : box23860_18_gram84_right.bind (run row23860Orientation.signs 13 0xb21021b5b26565b2b062b260b130b253b0626052b351b0515310) = box23860_18_gram86_run0 :=
  box23860_18_gram86_run0_eq

def box23860_18_gram86 : Tree 12 := .close 13 0xb21021b5b26565b2b062b260b130b253b0626052b351b0515310
private theorem box23860_18_gram86_checked : box23860_18_gram86.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram84_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram86_run (by decide +kernel)

def box23860_18_gram84 : Tree 12 := .split 31 0x21b5b265b253215365b25021321021b5b265b253215365b2321021b5b265b253215365b2321021b5b265b253215365b2321021b5b265215365b2b253b351 0 5 (174245659433392) box23860_18_gram85 box23860_18_gram86
private theorem box23860_18_gram84_checked : box23860_18_gram84.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram62_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram84_run box23860_18_gram84_left_eq box23860_18_gram84_right_eq box23860_18_gram85_checked box23860_18_gram86_checked

def box23860_18_gram62 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (160054422904816) box23860_18_gram63 box23860_18_gram84
theorem box23860_18_gram62_checked : box23860_18_gram62.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram62_run box23860_18_gram62_left_eq box23860_18_gram62_right_eq box23860_18_gram63_checked box23860_18_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
