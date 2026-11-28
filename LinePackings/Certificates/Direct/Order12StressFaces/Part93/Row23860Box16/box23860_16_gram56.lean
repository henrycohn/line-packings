module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box16.Bounds

/-! # Gram checks for row 23860 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_16_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram0_right.bind (run row23860Orientation.signs 14 0x32102153502121303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23860_16_gram56_run0 : Option (Grid 12) := box23860_16_gram56_run0Rows.map Grid.ofRows
private theorem box23860_16_gram56_run0_eq : (box23860_16_gram0_right.bind (run row23860Orientation.signs 14 0x32102153502121303210215321303210215321303210215321303210)) = box23860_16_gram56_run0 := by decide +kernel

private theorem box23860_16_gram56_run : box23860_16_gram0_right.bind (run row23860Orientation.signs 14 0x32102153502121303210215321303210215321303210215321303210) = box23860_16_gram56_run0 :=
  box23860_16_gram56_run0_eq

private def box23860_16_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram56_run0 0 0 1 11 (160452685144365) false).map Grid.toRows)
private def box23860_16_gram56_left : Option (Grid 12) := box23860_16_gram56_leftRows.map Grid.ofRows
private theorem box23860_16_gram56_left_eq : splitChild? row23860Orientation.signs box23860_16_gram56_run0 0 0 1 11 (160452685144365) false = box23860_16_gram56_left := by decide +kernel

private def box23860_16_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram56_run0 0 0 1 11 (160452685144365) true).map Grid.toRows)
private def box23860_16_gram56_right : Option (Grid 12) := box23860_16_gram56_rightRows.map Grid.ofRows
private theorem box23860_16_gram56_right_eq : splitChild? row23860Orientation.signs box23860_16_gram56_run0 0 0 1 11 (160452685144365) true = box23860_16_gram56_right := by decide +kernel

private theorem box23860_16_gram57_run : box23860_16_gram56_left.bind (run row23860Orientation.signs 0 0x0) = box23860_16_gram56_left :=
  run_from_zero row23860Orientation.signs 0 box23860_16_gram56_left

private def box23860_16_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram56_left 0 0 0 5 (165867597376356) false).map Grid.toRows)
private def box23860_16_gram57_left : Option (Grid 12) := box23860_16_gram57_leftRows.map Grid.ofRows
private theorem box23860_16_gram57_left_eq : splitChild? row23860Orientation.signs box23860_16_gram56_left 0 0 0 5 (165867597376356) false = box23860_16_gram57_left := by decide +kernel

private def box23860_16_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram56_left 0 0 0 5 (165867597376356) true).map Grid.toRows)
private def box23860_16_gram57_right : Option (Grid 12) := box23860_16_gram57_rightRows.map Grid.ofRows
private theorem box23860_16_gram57_right_eq : splitChild? row23860Orientation.signs box23860_16_gram56_left 0 0 0 5 (165867597376356) true = box23860_16_gram57_right := by decide +kernel

private def box23860_16_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram57_left.bind (run row23860Orientation.signs 29 0xb532b261b351b25132515321b160215053206120321021b5b261b0515021b16021502130612032106052b0515021215065402130321050212150))).map Grid.toRows)
private def box23860_16_gram58_run0 : Option (Grid 12) := box23860_16_gram58_run0Rows.map Grid.ofRows
private theorem box23860_16_gram58_run0_eq : (box23860_16_gram57_left.bind (run row23860Orientation.signs 29 0xb532b261b351b25132515321b160215053206120321021b5b261b0515021b16021502130612032106052b0515021215065402130321050212150)) = box23860_16_gram58_run0 := by decide +kernel

private theorem box23860_16_gram58_run : box23860_16_gram57_left.bind (run row23860Orientation.signs 29 0xb532b261b351b25132515321b160215053206120321021b5b261b0515021b16021502130612032106052b0515021215065402130321050212150) = box23860_16_gram58_run0 :=
  box23860_16_gram58_run0_eq

def box23860_16_gram58 : Tree 12 := .close 29 0xb532b261b351b25132515321b160215053206120321021b5b261b0515021b16021502130612032106052b0515021215065402130321050212150
private theorem box23860_16_gram58_checked : box23860_16_gram58.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram57_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram58_run (by decide +kernel)

private theorem box23860_16_gram59_run : box23860_16_gram57_right.bind (run row23860Orientation.signs 0 0x0) = box23860_16_gram57_right :=
  run_from_zero row23860Orientation.signs 0 box23860_16_gram57_right

private def box23860_16_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram57_right 0 0 1 11 (137415743353319) false).map Grid.toRows)
private def box23860_16_gram59_left : Option (Grid 12) := box23860_16_gram59_leftRows.map Grid.ofRows
private theorem box23860_16_gram59_left_eq : splitChild? row23860Orientation.signs box23860_16_gram57_right 0 0 1 11 (137415743353319) false = box23860_16_gram59_left := by decide +kernel

private def box23860_16_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram57_right 0 0 1 11 (137415743353319) true).map Grid.toRows)
private def box23860_16_gram59_right : Option (Grid 12) := box23860_16_gram59_rightRows.map Grid.ofRows
private theorem box23860_16_gram59_right_eq : splitChild? row23860Orientation.signs box23860_16_gram57_right 0 0 1 11 (137415743353319) true = box23860_16_gram59_right := by decide +kernel

private def box23860_16_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram59_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
private def box23860_16_gram60_run0 : Option (Grid 12) := box23860_16_gram60_run0Rows.map Grid.ofRows
private theorem box23860_16_gram60_run0_eq : (box23860_16_gram59_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_16_gram60_run0 := by decide +kernel

private theorem box23860_16_gram60_run : box23860_16_gram59_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_16_gram60_run0 :=
  box23860_16_gram60_run0_eq

private def box23860_16_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram60_run0 0 0 0 5 (186397842861899) false).map Grid.toRows)
private def box23860_16_gram60_left : Option (Grid 12) := box23860_16_gram60_leftRows.map Grid.ofRows
private theorem box23860_16_gram60_left_eq : splitChild? row23860Orientation.signs box23860_16_gram60_run0 0 0 0 5 (186397842861899) false = box23860_16_gram60_left := by decide +kernel

private def box23860_16_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram60_run0 0 0 0 5 (186397842861899) true).map Grid.toRows)
private def box23860_16_gram60_right : Option (Grid 12) := box23860_16_gram60_rightRows.map Grid.ofRows
private theorem box23860_16_gram60_right_eq : splitChild? row23860Orientation.signs box23860_16_gram60_run0 0 0 0 5 (186397842861899) true = box23860_16_gram60_right := by decide +kernel

private def box23860_16_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram60_left.bind (run row23860Orientation.signs 7 0x2153213032106052703221505310))).map Grid.toRows)
private def box23860_16_gram61_run0 : Option (Grid 12) := box23860_16_gram61_run0Rows.map Grid.ofRows
private theorem box23860_16_gram61_run0_eq : (box23860_16_gram60_left.bind (run row23860Orientation.signs 7 0x2153213032106052703221505310)) = box23860_16_gram61_run0 := by decide +kernel

private theorem box23860_16_gram61_run : box23860_16_gram60_left.bind (run row23860Orientation.signs 7 0x2153213032106052703221505310) = box23860_16_gram61_run0 :=
  box23860_16_gram61_run0_eq

private def box23860_16_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram61_run0 0 0 1 11 (125897272457796) false).map Grid.toRows)
private def box23860_16_gram61_left : Option (Grid 12) := box23860_16_gram61_leftRows.map Grid.ofRows
private theorem box23860_16_gram61_left_eq : splitChild? row23860Orientation.signs box23860_16_gram61_run0 0 0 1 11 (125897272457796) false = box23860_16_gram61_left := by decide +kernel

private def box23860_16_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram61_run0 0 0 1 11 (125897272457796) true).map Grid.toRows)
private def box23860_16_gram61_right : Option (Grid 12) := box23860_16_gram61_rightRows.map Grid.ofRows
private theorem box23860_16_gram61_right_eq : splitChild? row23860Orientation.signs box23860_16_gram61_run0 0 0 1 11 (125897272457796) true = box23860_16_gram61_right := by decide +kernel

private def box23860_16_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram61_left.bind (run row23860Orientation.signs 32 0x21b57385a3947053a2437532b2614251432121b09460321021b57385a3947532b261432194b064b021b0b96094604260321021b5738560527532b261b06164b021b065406052b261b06164b021b065406052b261b06164b061b021b06540321021b573856052b26164b021b06540b26143514251405161b554b1b05121303210))).map Grid.toRows)
private def box23860_16_gram62_run0 : Option (Grid 12) := box23860_16_gram62_run0Rows.map Grid.ofRows
private theorem box23860_16_gram62_run0_eq : (box23860_16_gram61_left.bind (run row23860Orientation.signs 32 0x21b57385a3947053a2437532b2614251432121b09460321021b57385a3947532b261432194b064b021b0b96094604260321021b5738560527532b261b06164b021b065406052b261b06164b021b065406052b261b06164b061b021b06540321021b573856052b26164b021b06540b26143514251405161b554b1b05121303210)) = box23860_16_gram62_run0 := by decide +kernel

private def box23860_16_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram62_run0.bind (run row23860Orientation.signs 32 0x21b57385a3947053a2437532b2614251432121b09460321021b57385a3947532b261432194b064b021b0b96094604260321021b5738560527532b261b06164b0))).map Grid.toRows)
private def box23860_16_gram62_run32 : Option (Grid 12) := box23860_16_gram62_run32Rows.map Grid.ofRows
private theorem box23860_16_gram62_run32_eq : (box23860_16_gram62_run0.bind (run row23860Orientation.signs 32 0x21b57385a3947053a2437532b2614251432121b09460321021b57385a3947532b261432194b064b021b0b96094604260321021b5738560527532b261b06164b0)) = box23860_16_gram62_run32 := by decide +kernel

private theorem box23860_16_gram62_run : box23860_16_gram61_left.bind (run row23860Orientation.signs 64 0x21b57385a3947053a2437532b2614251432121b09460321021b57385a3947532b261432194b064b021b0b96094604260321021b5738560527532b261b06164b021b065406052b261b06164b021b065406052b261b06164b061b021b06540321021b573856052b26164b021b06540b26143514251405161b554b1b05121303210) = box23860_16_gram62_run32 :=
  run_from_eq row23860Orientation.signs 32 32 0x21b57385a3947053a2437532b2614251432121b09460321021b57385a3947532b261432194b064b021b0b96094604260321021b5738560527532b261b06164b021b065406052b261b06164b021b065406052b261b06164b061b021b06540321021b573856052b26164b021b06540b26143514251405161b554b1b05121303210 box23860_16_gram62_run0_eq (box23860_16_gram62_run32_eq)

private def box23860_16_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram62_run32 0 0 0 5 (176132720119127) false).map Grid.toRows)
private def box23860_16_gram62_left : Option (Grid 12) := box23860_16_gram62_leftRows.map Grid.ofRows
private theorem box23860_16_gram62_left_eq : splitChild? row23860Orientation.signs box23860_16_gram62_run32 0 0 0 5 (176132720119127) false = box23860_16_gram62_left := by decide +kernel

private def box23860_16_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram62_run32 0 0 0 5 (176132720119127) true).map Grid.toRows)
private def box23860_16_gram62_right : Option (Grid 12) := box23860_16_gram62_rightRows.map Grid.ofRows
private theorem box23860_16_gram62_right_eq : splitChild? row23860Orientation.signs box23860_16_gram62_run32 0 0 0 5 (176132720119127) true = box23860_16_gram62_right := by decide +kernel

private def box23860_16_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram62_left.bind (run row23860Orientation.signs 16 0x10b2b152b052b26161b021b0b1206120b21021b560526042b2614251b0512150))).map Grid.toRows)
private def box23860_16_gram63_run0 : Option (Grid 12) := box23860_16_gram63_run0Rows.map Grid.ofRows
private theorem box23860_16_gram63_run0_eq : (box23860_16_gram62_left.bind (run row23860Orientation.signs 16 0x10b2b152b052b26161b021b0b1206120b21021b560526042b2614251b0512150)) = box23860_16_gram63_run0 := by decide +kernel

private theorem box23860_16_gram63_run : box23860_16_gram62_left.bind (run row23860Orientation.signs 16 0x10b2b152b052b26161b021b0b1206120b21021b560526042b2614251b0512150) = box23860_16_gram63_run0 :=
  box23860_16_gram63_run0_eq

def box23860_16_gram63 : Tree 12 := .close 16 0x10b2b152b052b26161b021b0b1206120b21021b560526042b2614251b0512150
private theorem box23860_16_gram63_checked : box23860_16_gram63.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram62_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram63_run (by decide +kernel)

private def box23860_16_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram62_right.bind (run row23860Orientation.signs 32 0x5397957697a576a573a57385a6939753a5439543a3726352a5327532762194a09560a640a5406540a3406340a24071203210a3b9a0b995b621b57385a072b352605275327132b261425164b0b9604260ba406540321021b57385a394b2537053a243a07260527532b261b3514351b05142502150654053103210))).map Grid.toRows)
private def box23860_16_gram64_run0 : Option (Grid 12) := box23860_16_gram64_run0Rows.map Grid.ofRows
private theorem box23860_16_gram64_run0_eq : (box23860_16_gram62_right.bind (run row23860Orientation.signs 32 0x5397957697a576a573a57385a6939753a5439543a3726352a5327532762194a09560a640a5406540a3406340a24071203210a3b9a0b995b621b57385a072b352605275327132b261425164b0b9604260ba406540321021b57385a394b2537053a243a07260527532b261b3514351b05142502150654053103210)) = box23860_16_gram64_run0 := by decide +kernel

private def box23860_16_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram64_run0.bind (run row23860Orientation.signs 29 0x5397957697a576a573a57385a6939753a5439543a3726352a5327532762194a09560a640a5406540a3406340a24071203210a3b9a0b995b621b5))).map Grid.toRows)
private def box23860_16_gram64_run32 : Option (Grid 12) := box23860_16_gram64_run32Rows.map Grid.ofRows
private theorem box23860_16_gram64_run32_eq : (box23860_16_gram64_run0.bind (run row23860Orientation.signs 29 0x5397957697a576a573a57385a6939753a5439543a3726352a5327532762194a09560a640a5406540a3406340a24071203210a3b9a0b995b621b5)) = box23860_16_gram64_run32 := by decide +kernel

private theorem box23860_16_gram64_run : box23860_16_gram62_right.bind (run row23860Orientation.signs 61 0x5397957697a576a573a57385a6939753a5439543a3726352a5327532762194a09560a640a5406540a3406340a24071203210a3b9a0b995b621b57385a072b352605275327132b261425164b0b9604260ba406540321021b57385a394b2537053a243a07260527532b261b3514351b05142502150654053103210) = box23860_16_gram64_run32 :=
  run_from_eq row23860Orientation.signs 32 29 0x5397957697a576a573a57385a6939753a5439543a3726352a5327532762194a09560a640a5406540a3406340a24071203210a3b9a0b995b621b57385a072b352605275327132b261425164b0b9604260ba406540321021b57385a394b2537053a243a07260527532b261b3514351b05142502150654053103210 box23860_16_gram64_run0_eq (box23860_16_gram64_run32_eq)

def box23860_16_gram64 : Tree 12 := .close 61 0x5397957697a576a573a57385a6939753a5439543a3726352a5327532762194a09560a640a5406540a3406340a24071203210a3b9a0b995b621b57385a072b352605275327132b261425164b0b9604260ba406540321021b57385a394b2537053a243a07260527532b261b3514351b05142502150654053103210
private theorem box23860_16_gram64_checked : box23860_16_gram64.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram62_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram64_run (by decide +kernel)

def box23860_16_gram62 : Tree 12 := .split 64 0x21b57385a3947053a2437532b2614251432121b09460321021b57385a3947532b261432194b064b021b0b96094604260321021b5738560527532b261b06164b021b065406052b261b06164b021b065406052b261b06164b061b021b06540321021b573856052b26164b021b06540b26143514251405161b554b1b05121303210 0 5 (176132720119127) box23860_16_gram63 box23860_16_gram64
private theorem box23860_16_gram62_checked : box23860_16_gram62.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram61_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram62_run box23860_16_gram62_left_eq box23860_16_gram62_right_eq box23860_16_gram63_checked box23860_16_gram64_checked

private def box23860_16_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram61_right.bind (run row23860Orientation.signs 16 0xb26121b0b1206120b21021b5b261b06161b021b061b521b5b261b05121303210))).map Grid.toRows)
private def box23860_16_gram65_run0 : Option (Grid 12) := box23860_16_gram65_run0Rows.map Grid.ofRows
private theorem box23860_16_gram65_run0_eq : (box23860_16_gram61_right.bind (run row23860Orientation.signs 16 0xb26121b0b1206120b21021b5b261b06161b021b061b521b5b261b05121303210)) = box23860_16_gram65_run0 := by decide +kernel

private theorem box23860_16_gram65_run : box23860_16_gram61_right.bind (run row23860Orientation.signs 16 0xb26121b0b1206120b21021b5b261b06161b021b061b521b5b261b05121303210) = box23860_16_gram65_run0 :=
  box23860_16_gram65_run0_eq

def box23860_16_gram65 : Tree 12 := .close 16 0xb26121b0b1206120b21021b5b261b06161b021b061b521b5b261b05121303210
private theorem box23860_16_gram65_checked : box23860_16_gram65.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram61_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram65_run (by decide +kernel)

def box23860_16_gram61 : Tree 12 := .split 7 0x2153213032106052703221505310 1 11 (125897272457796) box23860_16_gram62 box23860_16_gram65
private theorem box23860_16_gram61_checked : box23860_16_gram61.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram60_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram61_run box23860_16_gram61_left_eq box23860_16_gram61_right_eq box23860_16_gram62_checked box23860_16_gram65_checked

private def box23860_16_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram60_right.bind (run row23860Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23860_16_gram66_run0 : Option (Grid 12) := box23860_16_gram66_run0Rows.map Grid.ofRows
private theorem box23860_16_gram66_run0_eq : (box23860_16_gram60_right.bind (run row23860Orientation.signs 2 0x73855310)) = box23860_16_gram66_run0 := by decide +kernel

private theorem box23860_16_gram66_run : box23860_16_gram60_right.bind (run row23860Orientation.signs 2 0x73855310) = box23860_16_gram66_run0 :=
  box23860_16_gram66_run0_eq

private def box23860_16_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram66_run0 0 0 1 11 (125897272457796) false).map Grid.toRows)
private def box23860_16_gram66_left : Option (Grid 12) := box23860_16_gram66_leftRows.map Grid.ofRows
private theorem box23860_16_gram66_left_eq : splitChild? row23860Orientation.signs box23860_16_gram66_run0 0 0 1 11 (125897272457796) false = box23860_16_gram66_left := by decide +kernel

private def box23860_16_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram66_run0 0 0 1 11 (125897272457796) true).map Grid.toRows)
private def box23860_16_gram66_right : Option (Grid 12) := box23860_16_gram66_rightRows.map Grid.ofRows
private theorem box23860_16_gram66_right_eq : splitChild? row23860Orientation.signs box23860_16_gram66_run0 0 0 1 11 (125897272457796) true = box23860_16_gram66_right := by decide +kernel

private def box23860_16_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram66_left.bind (run row23860Orientation.signs 5 0x42534351405161b554b1))).map Grid.toRows)
private def box23860_16_gram67_run0 : Option (Grid 12) := box23860_16_gram67_run0Rows.map Grid.ofRows
private theorem box23860_16_gram67_run0_eq : (box23860_16_gram66_left.bind (run row23860Orientation.signs 5 0x42534351405161b554b1)) = box23860_16_gram67_run0 := by decide +kernel

private theorem box23860_16_gram67_run : box23860_16_gram66_left.bind (run row23860Orientation.signs 5 0x42534351405161b554b1) = box23860_16_gram67_run0 :=
  box23860_16_gram67_run0_eq

private def box23860_16_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram67_run0 0 0 0 5 (196662965604670) false).map Grid.toRows)
private def box23860_16_gram67_left : Option (Grid 12) := box23860_16_gram67_leftRows.map Grid.ofRows
private theorem box23860_16_gram67_left_eq : splitChild? row23860Orientation.signs box23860_16_gram67_run0 0 0 0 5 (196662965604670) false = box23860_16_gram67_left := by decide +kernel

private def box23860_16_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram67_run0 0 0 0 5 (196662965604670) true).map Grid.toRows)
private def box23860_16_gram67_right : Option (Grid 12) := box23860_16_gram67_rightRows.map Grid.ofRows
private theorem box23860_16_gram67_right_eq : splitChild? row23860Orientation.signs box23860_16_gram67_run0 0 0 0 5 (196662965604670) true = box23860_16_gram67_right := by decide +kernel

private def box23860_16_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram67_left.bind (run row23860Orientation.signs 32 0x613063a9a375a5436052a532a640a5406540a3406340a3b9a0b9a072ba40a243a072a39442537053a243a37294b064b0b96042603210738560527032b35143514251b051405121505310))).map Grid.toRows)
private def box23860_16_gram68_run0 : Option (Grid 12) := box23860_16_gram68_run0Rows.map Grid.ofRows
private theorem box23860_16_gram68_run0_eq : (box23860_16_gram67_left.bind (run row23860Orientation.signs 32 0x613063a9a375a5436052a532a640a5406540a3406340a3b9a0b9a072ba40a243a072a39442537053a243a37294b064b0b96042603210738560527032b35143514251b051405121505310)) = box23860_16_gram68_run0 := by decide +kernel

private def box23860_16_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram68_run0.bind (run row23860Orientation.signs 5 0x613063a9a375a5436052))).map Grid.toRows)
private def box23860_16_gram68_run32 : Option (Grid 12) := box23860_16_gram68_run32Rows.map Grid.ofRows
private theorem box23860_16_gram68_run32_eq : (box23860_16_gram68_run0.bind (run row23860Orientation.signs 5 0x613063a9a375a5436052)) = box23860_16_gram68_run32 := by decide +kernel

private theorem box23860_16_gram68_run : box23860_16_gram67_left.bind (run row23860Orientation.signs 37 0x613063a9a375a5436052a532a640a5406540a3406340a3b9a0b9a072ba40a243a072a39442537053a243a37294b064b0b96042603210738560527032b35143514251b051405121505310) = box23860_16_gram68_run32 :=
  run_from_eq row23860Orientation.signs 32 5 0x613063a9a375a5436052a532a640a5406540a3406340a3b9a0b9a072ba40a243a072a39442537053a243a37294b064b0b96042603210738560527032b35143514251b051405121505310 box23860_16_gram68_run0_eq (box23860_16_gram68_run32_eq)

def box23860_16_gram68 : Tree 12 := .close 37 0x613063a9a375a5436052a532a640a5406540a3406340a3b9a0b9a072ba40a243a072a39442537053a243a37294b064b0b96042603210738560527032b35143514251b051405121505310
private theorem box23860_16_gram68_checked : box23860_16_gram68.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram67_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram68_run (by decide +kernel)

private def box23860_16_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram67_right.bind (run row23860Orientation.signs 32 0x613063a960a9a3b8a875a853a5439043a072a532a2b061b094a0ba90b960ba40a640a540a340a3b9a0b99043a07264b0a2b094a0ba40a0b9a072ba40a243a072605270323210a39442532153a24365b2a37294b0b96032107385b25342532153a243a372b3514351b251b051325021505310))).map Grid.toRows)
private def box23860_16_gram69_run0 : Option (Grid 12) := box23860_16_gram69_run0Rows.map Grid.ofRows
private theorem box23860_16_gram69_run0_eq : (box23860_16_gram67_right.bind (run row23860Orientation.signs 32 0x613063a960a9a3b8a875a853a5439043a072a532a2b061b094a0ba90b960ba40a640a540a340a3b9a0b99043a07264b0a2b094a0ba40a0b9a072ba40a243a072605270323210a39442532153a24365b2a37294b0b96032107385b25342532153a243a372b3514351b251b051325021505310)) = box23860_16_gram69_run0 := by decide +kernel

private def box23860_16_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram69_run0.bind (run row23860Orientation.signs 25 0x613063a960a9a3b8a875a853a5439043a072a532a2b061b094a0ba90b960ba40a640a540a340a3b9a0b99043a07264b0a2b0))).map Grid.toRows)
private def box23860_16_gram69_run32 : Option (Grid 12) := box23860_16_gram69_run32Rows.map Grid.ofRows
private theorem box23860_16_gram69_run32_eq : (box23860_16_gram69_run0.bind (run row23860Orientation.signs 25 0x613063a960a9a3b8a875a853a5439043a072a532a2b061b094a0ba90b960ba40a640a540a340a3b9a0b99043a07264b0a2b0)) = box23860_16_gram69_run32 := by decide +kernel

private theorem box23860_16_gram69_run : box23860_16_gram67_right.bind (run row23860Orientation.signs 57 0x613063a960a9a3b8a875a853a5439043a072a532a2b061b094a0ba90b960ba40a640a540a340a3b9a0b99043a07264b0a2b094a0ba40a0b9a072ba40a243a072605270323210a39442532153a24365b2a37294b0b96032107385b25342532153a243a372b3514351b251b051325021505310) = box23860_16_gram69_run32 :=
  run_from_eq row23860Orientation.signs 32 25 0x613063a960a9a3b8a875a853a5439043a072a532a2b061b094a0ba90b960ba40a640a540a340a3b9a0b99043a07264b0a2b094a0ba40a0b9a072ba40a243a072605270323210a39442532153a24365b2a37294b0b96032107385b25342532153a243a372b3514351b251b051325021505310 box23860_16_gram69_run0_eq (box23860_16_gram69_run32_eq)

def box23860_16_gram69 : Tree 12 := .close 57 0x613063a960a9a3b8a875a853a5439043a072a532a2b061b094a0ba90b960ba40a640a540a340a3b9a0b99043a07264b0a2b094a0ba40a0b9a072ba40a243a072605270323210a39442532153a24365b2a37294b0b96032107385b25342532153a243a372b3514351b251b051325021505310
private theorem box23860_16_gram69_checked : box23860_16_gram69.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram67_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram69_run (by decide +kernel)

def box23860_16_gram67 : Tree 12 := .split 5 0x42534351405161b554b1 0 5 (196662965604670) box23860_16_gram68 box23860_16_gram69
private theorem box23860_16_gram67_checked : box23860_16_gram67.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram66_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram67_run box23860_16_gram67_left_eq box23860_16_gram67_right_eq box23860_16_gram68_checked box23860_16_gram69_checked

private def box23860_16_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram66_right.bind (run row23860Orientation.signs 32 0xa243a372a07270324260321021b542532153a243a3726052b26142606540321021b542532153a243a3726052b26142606540321021b5ba6442532153a243a3726052b261a04164b042606540321021b542532153b2614351405164b0321061b521b5a1b454b1b261b051))).map Grid.toRows)
private def box23860_16_gram70_run0 : Option (Grid 12) := box23860_16_gram70_run0Rows.map Grid.ofRows
private theorem box23860_16_gram70_run0_eq : (box23860_16_gram66_right.bind (run row23860Orientation.signs 32 0xa243a372a07270324260321021b542532153a243a3726052b26142606540321021b542532153a243a3726052b26142606540321021b5ba6442532153a243a3726052b261a04164b042606540321021b542532153b2614351405164b0321061b521b5a1b454b1b261b051)) = box23860_16_gram70_run0 := by decide +kernel

private def box23860_16_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram70_run0.bind (run row23860Orientation.signs 21 0xa243a372a07270324260321021b542532153a243a3726052b26142606540321021b542532153a243a372))).map Grid.toRows)
private def box23860_16_gram70_run32 : Option (Grid 12) := box23860_16_gram70_run32Rows.map Grid.ofRows
private theorem box23860_16_gram70_run32_eq : (box23860_16_gram70_run0.bind (run row23860Orientation.signs 21 0xa243a372a07270324260321021b542532153a243a3726052b26142606540321021b542532153a243a372)) = box23860_16_gram70_run32 := by decide +kernel

private theorem box23860_16_gram70_run : box23860_16_gram66_right.bind (run row23860Orientation.signs 53 0xa243a372a07270324260321021b542532153a243a3726052b26142606540321021b542532153a243a3726052b26142606540321021b5ba6442532153a243a3726052b261a04164b042606540321021b542532153b2614351405164b0321061b521b5a1b454b1b261b051) = box23860_16_gram70_run32 :=
  run_from_eq row23860Orientation.signs 32 21 0xa243a372a07270324260321021b542532153a243a3726052b26142606540321021b542532153a243a3726052b26142606540321021b5ba6442532153a243a3726052b261a04164b042606540321021b542532153b2614351405164b0321061b521b5a1b454b1b261b051 box23860_16_gram70_run0_eq (box23860_16_gram70_run32_eq)

private def box23860_16_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram70_run32 0 0 0 5 (196662965604670) false).map Grid.toRows)
private def box23860_16_gram70_left : Option (Grid 12) := box23860_16_gram70_leftRows.map Grid.ofRows
private theorem box23860_16_gram70_left_eq : splitChild? row23860Orientation.signs box23860_16_gram70_run32 0 0 0 5 (196662965604670) false = box23860_16_gram70_left := by decide +kernel

private def box23860_16_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram70_run32 0 0 0 5 (196662965604670) true).map Grid.toRows)
private def box23860_16_gram70_right : Option (Grid 12) := box23860_16_gram70_rightRows.map Grid.ofRows
private theorem box23860_16_gram70_right_eq : splitChild? row23860Orientation.signs box23860_16_gram70_run32 0 0 0 5 (196662965604670) true = box23860_16_gram70_right := by decide +kernel

private def box23860_16_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram70_left.bind (run row23860Orientation.signs 32 0xa064a693a072635260526532a6403210a3b9a0b963a921b5a675a375a253a543a0726052a532a2b1b2617621b321432161b0b9604260ba40654071203210a3b921b5a1b471b4a39490b3b253a543a0726052b7327032a2b1b261b32194b064b0b960ba406540b7207420321021b57385a1b4b253a07260527032b261b3514351b051405132502150ba4065405310))).map Grid.toRows)
private def box23860_16_gram71_run0 : Option (Grid 12) := box23860_16_gram71_run0Rows.map Grid.ofRows
private theorem box23860_16_gram71_run0_eq : (box23860_16_gram70_left.bind (run row23860Orientation.signs 32 0xa064a693a072635260526532a6403210a3b9a0b963a921b5a675a375a253a543a0726052a532a2b1b2617621b321432161b0b9604260ba40654071203210a3b921b5a1b471b4a39490b3b253a543a0726052b7327032a2b1b261b32194b064b0b960ba406540b7207420321021b57385a1b4b253a07260527032b261b3514351b051405132502150ba4065405310)) = box23860_16_gram71_run0 := by decide +kernel

private def box23860_16_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram71_run0.bind (run row23860Orientation.signs 32 0xa064a693a072635260526532a6403210a3b9a0b963a921b5a675a375a253a543a0726052a532a2b1b2617621b321432161b0b9604260ba40654071203210a3b921b5a1b471b4a39490b3b253a543))).map Grid.toRows)
private def box23860_16_gram71_run32 : Option (Grid 12) := box23860_16_gram71_run32Rows.map Grid.ofRows
private theorem box23860_16_gram71_run32_eq : (box23860_16_gram71_run0.bind (run row23860Orientation.signs 32 0xa064a693a072635260526532a6403210a3b9a0b963a921b5a675a375a253a543a0726052a532a2b1b2617621b321432161b0b9604260ba40654071203210a3b921b5a1b471b4a39490b3b253a543)) = box23860_16_gram71_run32 := by decide +kernel

private def box23860_16_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram71_run32.bind (run row23860Orientation.signs 7 0xa064a693a072635260526532a640))).map Grid.toRows)
private def box23860_16_gram71_run64 : Option (Grid 12) := box23860_16_gram71_run64Rows.map Grid.ofRows
private theorem box23860_16_gram71_run64_eq : (box23860_16_gram71_run32.bind (run row23860Orientation.signs 7 0xa064a693a072635260526532a640)) = box23860_16_gram71_run64 := by decide +kernel

private theorem box23860_16_gram71_run : box23860_16_gram70_left.bind (run row23860Orientation.signs 71 0xa064a693a072635260526532a6403210a3b9a0b963a921b5a675a375a253a543a0726052a532a2b1b2617621b321432161b0b9604260ba40654071203210a3b921b5a1b471b4a39490b3b253a543a0726052b7327032a2b1b261b32194b064b0b960ba406540b7207420321021b57385a1b4b253a07260527032b261b3514351b051405132502150ba4065405310) = box23860_16_gram71_run64 :=
  run_from_eq row23860Orientation.signs 32 39 0xa064a693a072635260526532a6403210a3b9a0b963a921b5a675a375a253a543a0726052a532a2b1b2617621b321432161b0b9604260ba40654071203210a3b921b5a1b471b4a39490b3b253a543a0726052b7327032a2b1b261b32194b064b0b960ba406540b7207420321021b57385a1b4b253a07260527032b261b3514351b051405132502150ba4065405310 box23860_16_gram71_run0_eq (run_from_eq row23860Orientation.signs 32 7 0xa064a693a072635260526532a6403210a3b9a0b963a921b5a675a375a253a543a0726052a532a2b1b2617621b321432161b0b9604260ba40654071203210a3b921b5a1b471b4a39490b3b253a543 box23860_16_gram71_run32_eq (box23860_16_gram71_run64_eq))

def box23860_16_gram71 : Tree 12 := .close 71 0xa064a693a072635260526532a6403210a3b9a0b963a921b5a675a375a253a543a0726052a532a2b1b2617621b321432161b0b9604260ba40654071203210a3b921b5a1b471b4a39490b3b253a543a0726052b7327032a2b1b261b32194b064b0b960ba406540b7207420321021b57385a1b4b253a07260527032b261b3514351b051405132502150ba4065405310
private theorem box23860_16_gram71_checked : box23860_16_gram71.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram70_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram71_run (by decide +kernel)

private def box23860_16_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram70_right.bind (run row23860Orientation.signs 32 0xba90ba40b930a0b9b3a9a37590a4a5439043a072a532753294b094a0ba40a3b973a5a375a543a243a043a072a53270324261a03161b0b960ba403210a3b92153a543a243a0726052ba40a3944253a24365b2a372a07294b0b96032107385b253425321537053a243b3514351b0514051425021505310))).map Grid.toRows)
private def box23860_16_gram72_run0 : Option (Grid 12) := box23860_16_gram72_run0Rows.map Grid.ofRows
private theorem box23860_16_gram72_run0_eq : (box23860_16_gram70_right.bind (run row23860Orientation.signs 32 0xba90ba40b930a0b9b3a9a37590a4a5439043a072a532753294b094a0ba40a3b973a5a375a543a243a043a072a53270324261a03161b0b960ba403210a3b92153a543a243a0726052ba40a3944253a24365b2a372a07294b0b96032107385b253425321537053a243b3514351b0514051425021505310)) = box23860_16_gram72_run0 := by decide +kernel

private def box23860_16_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram72_run0.bind (run row23860Orientation.signs 27 0xba90ba40b930a0b9b3a9a37590a4a5439043a072a532753294b094a0ba40a3b973a5a375a543a243a043a072a53270324261a03161b0))).map Grid.toRows)
private def box23860_16_gram72_run32 : Option (Grid 12) := box23860_16_gram72_run32Rows.map Grid.ofRows
private theorem box23860_16_gram72_run32_eq : (box23860_16_gram72_run0.bind (run row23860Orientation.signs 27 0xba90ba40b930a0b9b3a9a37590a4a5439043a072a532753294b094a0ba40a3b973a5a375a543a243a043a072a53270324261a03161b0)) = box23860_16_gram72_run32 := by decide +kernel

private theorem box23860_16_gram72_run : box23860_16_gram70_right.bind (run row23860Orientation.signs 59 0xba90ba40b930a0b9b3a9a37590a4a5439043a072a532753294b094a0ba40a3b973a5a375a543a243a043a072a53270324261a03161b0b960ba403210a3b92153a543a243a0726052ba40a3944253a24365b2a372a07294b0b96032107385b253425321537053a243b3514351b0514051425021505310) = box23860_16_gram72_run32 :=
  run_from_eq row23860Orientation.signs 32 27 0xba90ba40b930a0b9b3a9a37590a4a5439043a072a532753294b094a0ba40a3b973a5a375a543a243a043a072a53270324261a03161b0b960ba403210a3b92153a543a243a0726052ba40a3944253a24365b2a372a07294b0b96032107385b253425321537053a243b3514351b0514051425021505310 box23860_16_gram72_run0_eq (box23860_16_gram72_run32_eq)

def box23860_16_gram72 : Tree 12 := .close 59 0xba90ba40b930a0b9b3a9a37590a4a5439043a072a532753294b094a0ba40a3b973a5a375a543a243a043a072a53270324261a03161b0b960ba403210a3b92153a543a243a0726052ba40a3944253a24365b2a372a07294b0b96032107385b253425321537053a243b3514351b0514051425021505310
private theorem box23860_16_gram72_checked : box23860_16_gram72.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram70_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram72_run (by decide +kernel)

def box23860_16_gram70 : Tree 12 := .split 53 0xa243a372a07270324260321021b542532153a243a3726052b26142606540321021b542532153a243a3726052b26142606540321021b5ba6442532153a243a3726052b261a04164b042606540321021b542532153b2614351405164b0321061b521b5a1b454b1b261b051 0 5 (196662965604670) box23860_16_gram71 box23860_16_gram72
private theorem box23860_16_gram70_checked : box23860_16_gram70.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram66_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram70_run box23860_16_gram70_left_eq box23860_16_gram70_right_eq box23860_16_gram71_checked box23860_16_gram72_checked

def box23860_16_gram66 : Tree 12 := .split 2 0x73855310 1 11 (125897272457796) box23860_16_gram67 box23860_16_gram70
private theorem box23860_16_gram66_checked : box23860_16_gram66.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram60_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram66_run box23860_16_gram66_left_eq box23860_16_gram66_right_eq box23860_16_gram67_checked box23860_16_gram70_checked

def box23860_16_gram60 : Tree 12 := .split 3 0x61b5654054b1 0 5 (186397842861899) box23860_16_gram61 box23860_16_gram66
private theorem box23860_16_gram60_checked : box23860_16_gram60.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram59_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram60_run box23860_16_gram60_left_eq box23860_16_gram60_right_eq box23860_16_gram61_checked box23860_16_gram66_checked

private def box23860_16_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram59_right.bind (run row23860Orientation.signs 16 0x61b5654021b5b26164b061b521b5b2614051654061b5a1b465b254b1b251b051))).map Grid.toRows)
private def box23860_16_gram73_run0 : Option (Grid 12) := box23860_16_gram73_run0Rows.map Grid.ofRows
private theorem box23860_16_gram73_run0_eq : (box23860_16_gram59_right.bind (run row23860Orientation.signs 16 0x61b5654021b5b26164b061b521b5b2614051654061b5a1b465b254b1b251b051)) = box23860_16_gram73_run0 := by decide +kernel

private theorem box23860_16_gram73_run : box23860_16_gram59_right.bind (run row23860Orientation.signs 16 0x61b5654021b5b26164b061b521b5b2614051654061b5a1b465b254b1b251b051) = box23860_16_gram73_run0 :=
  box23860_16_gram73_run0_eq

private def box23860_16_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram73_run0 0 0 0 5 (186397842861899) false).map Grid.toRows)
private def box23860_16_gram73_left : Option (Grid 12) := box23860_16_gram73_leftRows.map Grid.ofRows
private theorem box23860_16_gram73_left_eq : splitChild? row23860Orientation.signs box23860_16_gram73_run0 0 0 0 5 (186397842861899) false = box23860_16_gram73_left := by decide +kernel

private def box23860_16_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram73_run0 0 0 0 5 (186397842861899) true).map Grid.toRows)
private def box23860_16_gram73_right : Option (Grid 12) := box23860_16_gram73_rightRows.map Grid.ofRows
private theorem box23860_16_gram73_right_eq : splitChild? row23860Orientation.signs box23860_16_gram73_run0 0 0 0 5 (186397842861899) true = box23860_16_gram73_right := by decide +kernel

private def box23860_16_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram73_left.bind (run row23860Orientation.signs 19 0x10b3b352b26161b021b06120321021b5b253b3526052b261b351b251b0512150654053103210))).map Grid.toRows)
private def box23860_16_gram74_run0 : Option (Grid 12) := box23860_16_gram74_run0Rows.map Grid.ofRows
private theorem box23860_16_gram74_run0_eq : (box23860_16_gram73_left.bind (run row23860Orientation.signs 19 0x10b3b352b26161b021b06120321021b5b253b3526052b261b351b251b0512150654053103210)) = box23860_16_gram74_run0 := by decide +kernel

private theorem box23860_16_gram74_run : box23860_16_gram73_left.bind (run row23860Orientation.signs 19 0x10b3b352b26161b021b06120321021b5b253b3526052b261b351b251b0512150654053103210) = box23860_16_gram74_run0 :=
  box23860_16_gram74_run0_eq

def box23860_16_gram74 : Tree 12 := .close 19 0x10b3b352b26161b021b06120321021b5b253b3526052b261b351b251b0512150654053103210
private theorem box23860_16_gram74_checked : box23860_16_gram74.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram73_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram74_run (by decide +kernel)

private def box23860_16_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram73_right.bind (run row23860Orientation.signs 32 0x61b521b52153a24365b2a372b26142314321321021b52153a243b261423143214260321061b521b5215365b2a3726052b26132102153321061b521b565b2b261425121b57385b2532153b261b3514351405153103210))).map Grid.toRows)
private def box23860_16_gram75_run0 : Option (Grid 12) := box23860_16_gram75_run0Rows.map Grid.ofRows
private theorem box23860_16_gram75_run0_eq : (box23860_16_gram73_right.bind (run row23860Orientation.signs 32 0x61b521b52153a24365b2a372b26142314321321021b52153a243b261423143214260321061b521b5215365b2a3726052b26132102153321061b521b565b2b261425121b57385b2532153b261b3514351405153103210)) = box23860_16_gram75_run0 := by decide +kernel

private def box23860_16_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram75_run0.bind (run row23860Orientation.signs 11 0x61b521b52153a24365b2a372b26142314321321021b5))).map Grid.toRows)
private def box23860_16_gram75_run32 : Option (Grid 12) := box23860_16_gram75_run32Rows.map Grid.ofRows
private theorem box23860_16_gram75_run32_eq : (box23860_16_gram75_run0.bind (run row23860Orientation.signs 11 0x61b521b52153a24365b2a372b26142314321321021b5)) = box23860_16_gram75_run32 := by decide +kernel

private theorem box23860_16_gram75_run : box23860_16_gram73_right.bind (run row23860Orientation.signs 43 0x61b521b52153a24365b2a372b26142314321321021b52153a243b261423143214260321061b521b5215365b2a3726052b26132102153321061b521b565b2b261425121b57385b2532153b261b3514351405153103210) = box23860_16_gram75_run32 :=
  run_from_eq row23860Orientation.signs 32 11 0x61b521b52153a24365b2a372b26142314321321021b52153a243b261423143214260321061b521b5215365b2a3726052b26132102153321061b521b565b2b261425121b57385b2532153b261b3514351405153103210 box23860_16_gram75_run0_eq (box23860_16_gram75_run32_eq)

private def box23860_16_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram75_run32 0 0 1 11 (148934214248842) false).map Grid.toRows)
private def box23860_16_gram75_left : Option (Grid 12) := box23860_16_gram75_leftRows.map Grid.ofRows
private theorem box23860_16_gram75_left_eq : splitChild? row23860Orientation.signs box23860_16_gram75_run32 0 0 1 11 (148934214248842) false = box23860_16_gram75_left := by decide +kernel

private def box23860_16_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_16_gram75_run32 0 0 1 11 (148934214248842) true).map Grid.toRows)
private def box23860_16_gram75_right : Option (Grid 12) := box23860_16_gram75_rightRows.map Grid.ofRows
private theorem box23860_16_gram75_right_eq : splitChild? row23860Orientation.signs box23860_16_gram75_run32 0 0 1 11 (148934214248842) true = box23860_16_gram75_right := by decide +kernel

private def box23860_16_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram75_left.bind (run row23860Orientation.signs 32 0x604343a2a34264314231a2b0ba403210a3b9a0b9b3a963a9a39621b5b25321539043a072b3526352a342a2b1b261b0614231b3215321432194a0b96094604260ba40a6403210a0b921b590b3b2532153a072b35270426042a2b1b261706142317621b321b02161b0b9604260ba4074207120321021b571b4ba6490b3b2532153a072b3526042b7327032b261a0414231b32164b021b0b9604260b7207420321042b521b5b2532153a243a372b352b2614351425140514260321061b521b52153a243a3726052703254b142b1b261b351b05143213210))).map Grid.toRows)
private def box23860_16_gram76_run0 : Option (Grid 12) := box23860_16_gram76_run0Rows.map Grid.ofRows
private theorem box23860_16_gram76_run0_eq : (box23860_16_gram75_left.bind (run row23860Orientation.signs 32 0x604343a2a34264314231a2b0ba403210a3b9a0b9b3a963a9a39621b5b25321539043a072b3526352a342a2b1b261b0614231b3215321432194a0b96094604260ba40a6403210a0b921b590b3b2532153a072b35270426042a2b1b261706142317621b321b02161b0b9604260ba4074207120321021b571b4ba6490b3b2532153a072b3526042b7327032b261a0414231b32164b021b0b9604260b7207420321042b521b5b2532153a243a372b352b2614351425140514260321061b521b52153a243a3726052703254b142b1b261b351b05143213210)) = box23860_16_gram76_run0 := by decide +kernel

private def box23860_16_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram76_run0.bind (run row23860Orientation.signs 32 0x604343a2a34264314231a2b0ba403210a3b9a0b9b3a963a9a39621b5b25321539043a072b3526352a342a2b1b261b0614231b3215321432194a0b96094604260ba40a6403210a0b921b590b3b2532153a072b35270426042a2b1b261706142317621b321b02161b0b9604260ba4074207120321021b571b4ba6490b3b2532153a072b3526042b7327032b261a0414231b32164b021b0))).map Grid.toRows)
private def box23860_16_gram76_run32 : Option (Grid 12) := box23860_16_gram76_run32Rows.map Grid.ofRows
private theorem box23860_16_gram76_run32_eq : (box23860_16_gram76_run0.bind (run row23860Orientation.signs 32 0x604343a2a34264314231a2b0ba403210a3b9a0b9b3a963a9a39621b5b25321539043a072b3526352a342a2b1b261b0614231b3215321432194a0b96094604260ba40a6403210a0b921b590b3b2532153a072b35270426042a2b1b261706142317621b321b02161b0b9604260ba4074207120321021b571b4ba6490b3b2532153a072b3526042b7327032b261a0414231b32164b021b0)) = box23860_16_gram76_run32 := by decide +kernel

private def box23860_16_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram76_run32.bind (run row23860Orientation.signs 32 0x604343a2a34264314231a2b0ba403210a3b9a0b9b3a963a9a39621b5b25321539043a072b3526352a342a2b1b261b0614231b3215321432194a0b96094604260ba40a6403210a0b921b590b3b2532153a072b3527042))).map Grid.toRows)
private def box23860_16_gram76_run64 : Option (Grid 12) := box23860_16_gram76_run64Rows.map Grid.ofRows
private theorem box23860_16_gram76_run64_eq : (box23860_16_gram76_run32.bind (run row23860Orientation.signs 32 0x604343a2a34264314231a2b0ba403210a3b9a0b9b3a963a9a39621b5b25321539043a072b3526352a342a2b1b261b0614231b3215321432194a0b96094604260ba40a6403210a0b921b590b3b2532153a072b3527042)) = box23860_16_gram76_run64 := by decide +kernel

private def box23860_16_gram76_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram76_run64.bind (run row23860Orientation.signs 11 0x604343a2a34264314231a2b0ba403210a3b9a0b9b3a9))).map Grid.toRows)
private def box23860_16_gram76_run96 : Option (Grid 12) := box23860_16_gram76_run96Rows.map Grid.ofRows
private theorem box23860_16_gram76_run96_eq : (box23860_16_gram76_run64.bind (run row23860Orientation.signs 11 0x604343a2a34264314231a2b0ba403210a3b9a0b9b3a9)) = box23860_16_gram76_run96 := by decide +kernel

private theorem box23860_16_gram76_run : box23860_16_gram75_left.bind (run row23860Orientation.signs 107 0x604343a2a34264314231a2b0ba403210a3b9a0b9b3a963a9a39621b5b25321539043a072b3526352a342a2b1b261b0614231b3215321432194a0b96094604260ba40a6403210a0b921b590b3b2532153a072b35270426042a2b1b261706142317621b321b02161b0b9604260ba4074207120321021b571b4ba6490b3b2532153a072b3526042b7327032b261a0414231b32164b021b0b9604260b7207420321042b521b5b2532153a243a372b352b2614351425140514260321061b521b52153a243a3726052703254b142b1b261b351b05143213210) = box23860_16_gram76_run96 :=
  run_from_eq row23860Orientation.signs 32 75 0x604343a2a34264314231a2b0ba403210a3b9a0b9b3a963a9a39621b5b25321539043a072b3526352a342a2b1b261b0614231b3215321432194a0b96094604260ba40a6403210a0b921b590b3b2532153a072b35270426042a2b1b261706142317621b321b02161b0b9604260ba4074207120321021b571b4ba6490b3b2532153a072b3526042b7327032b261a0414231b32164b021b0b9604260b7207420321042b521b5b2532153a243a372b352b2614351425140514260321061b521b52153a243a3726052703254b142b1b261b351b05143213210 box23860_16_gram76_run0_eq (run_from_eq row23860Orientation.signs 32 43 0x604343a2a34264314231a2b0ba403210a3b9a0b9b3a963a9a39621b5b25321539043a072b3526352a342a2b1b261b0614231b3215321432194a0b96094604260ba40a6403210a0b921b590b3b2532153a072b35270426042a2b1b261706142317621b321b02161b0b9604260ba4074207120321021b571b4ba6490b3b2532153a072b3526042b7327032b261a0414231b32164b021b0 box23860_16_gram76_run32_eq (run_from_eq row23860Orientation.signs 32 11 0x604343a2a34264314231a2b0ba403210a3b9a0b9b3a963a9a39621b5b25321539043a072b3526352a342a2b1b261b0614231b3215321432194a0b96094604260ba40a6403210a0b921b590b3b2532153a072b3527042 box23860_16_gram76_run64_eq (box23860_16_gram76_run96_eq)))

def box23860_16_gram76 : Tree 12 := .close 107 0x604343a2a34264314231a2b0ba403210a3b9a0b9b3a963a9a39621b5b25321539043a072b3526352a342a2b1b261b0614231b3215321432194a0b96094604260ba40a6403210a0b921b590b3b2532153a072b35270426042a2b1b261706142317621b321b02161b0b9604260ba4074207120321021b571b4ba6490b3b2532153a072b3526042b7327032b261a0414231b32164b021b0b9604260b7207420321042b521b5b2532153a243a372b352b2614351425140514260321061b521b52153a243a3726052703254b142b1b261b351b05143213210
private theorem box23860_16_gram76_checked : box23860_16_gram76.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram75_left = true :=
  Tree.checkToFrom_close_eq box23860_16_gram76_run (by decide +kernel)

private def box23860_16_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram75_right.bind (run row23860Orientation.signs 11 0xb352b2613251b32121b0612021b5b253b261b351b051))).map Grid.toRows)
private def box23860_16_gram77_run0 : Option (Grid 12) := box23860_16_gram77_run0Rows.map Grid.ofRows
private theorem box23860_16_gram77_run0_eq : (box23860_16_gram75_right.bind (run row23860Orientation.signs 11 0xb352b2613251b32121b0612021b5b253b261b351b051)) = box23860_16_gram77_run0 := by decide +kernel

private theorem box23860_16_gram77_run : box23860_16_gram75_right.bind (run row23860Orientation.signs 11 0xb352b2613251b32121b0612021b5b253b261b351b051) = box23860_16_gram77_run0 :=
  box23860_16_gram77_run0_eq

def box23860_16_gram77 : Tree 12 := .close 11 0xb352b2613251b32121b0612021b5b253b261b351b051
private theorem box23860_16_gram77_checked : box23860_16_gram77.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram75_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram77_run (by decide +kernel)

def box23860_16_gram75 : Tree 12 := .split 43 0x61b521b52153a24365b2a372b26142314321321021b52153a243b261423143214260321061b521b5215365b2a3726052b26132102153321061b521b565b2b261425121b57385b2532153b261b3514351405153103210 1 11 (148934214248842) box23860_16_gram76 box23860_16_gram77
private theorem box23860_16_gram75_checked : box23860_16_gram75.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram73_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram75_run box23860_16_gram75_left_eq box23860_16_gram75_right_eq box23860_16_gram76_checked box23860_16_gram77_checked

def box23860_16_gram73 : Tree 12 := .split 16 0x61b5654021b5b26164b061b521b5b2614051654061b5a1b465b254b1b251b051 0 5 (186397842861899) box23860_16_gram74 box23860_16_gram75
private theorem box23860_16_gram73_checked : box23860_16_gram73.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram59_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram73_run box23860_16_gram73_left_eq box23860_16_gram73_right_eq box23860_16_gram74_checked box23860_16_gram75_checked

def box23860_16_gram59 : Tree 12 := .split 0 0x0 1 11 (137415743353319) box23860_16_gram60 box23860_16_gram73
private theorem box23860_16_gram59_checked : box23860_16_gram59.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram57_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram59_run box23860_16_gram59_left_eq box23860_16_gram59_right_eq box23860_16_gram60_checked box23860_16_gram73_checked

def box23860_16_gram57 : Tree 12 := .split 0 0x0 0 5 (165867597376356) box23860_16_gram58 box23860_16_gram59
private theorem box23860_16_gram57_checked : box23860_16_gram57.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram56_left = true :=
  Tree.checkToFrom_split_eq box23860_16_gram57_run box23860_16_gram57_left_eq box23860_16_gram57_right_eq box23860_16_gram58_checked box23860_16_gram59_checked

private def box23860_16_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram56_right.bind (run row23860Orientation.signs 32 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b051b321502121b0b130321021b5b265b25365b2b051502121b0321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_16_gram78_run0 : Option (Grid 12) := box23860_16_gram78_run0Rows.map Grid.ofRows
private theorem box23860_16_gram78_run0_eq : (box23860_16_gram56_right.bind (run row23860Orientation.signs 32 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b051b321502121b0b130321021b5b265b25365b2b051502121b0321021b5b26565b2b062b253b351b051)) = box23860_16_gram78_run0 := by decide +kernel

private def box23860_16_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_16_gram78_run0.bind (run row23860Orientation.signs 14 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b253))).map Grid.toRows)
private def box23860_16_gram78_run32 : Option (Grid 12) := box23860_16_gram78_run32Rows.map Grid.ofRows
private theorem box23860_16_gram78_run32_eq : (box23860_16_gram78_run0.bind (run row23860Orientation.signs 14 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b253)) = box23860_16_gram78_run32 := by decide +kernel

private theorem box23860_16_gram78_run : box23860_16_gram56_right.bind (run row23860Orientation.signs 46 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b051b321502121b0b130321021b5b265b25365b2b051502121b0321021b5b26565b2b062b253b351b051) = box23860_16_gram78_run32 :=
  run_from_eq row23860Orientation.signs 32 14 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b051b321502121b0b130321021b5b265b25365b2b051502121b0321021b5b26565b2b062b253b351b051 box23860_16_gram78_run0_eq (box23860_16_gram78_run32_eq)

def box23860_16_gram78 : Tree 12 := .close 46 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b32121b0b130321021b5b265b25365b2b062b051b321502121b0b130321021b5b265b25365b2b051502121b0321021b5b26565b2b062b253b351b051
private theorem box23860_16_gram78_checked : box23860_16_gram78.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram56_right = true :=
  Tree.checkToFrom_close_eq box23860_16_gram78_run (by decide +kernel)

def box23860_16_gram56 : Tree 12 := .split 14 0x32102153502121303210215321303210215321303210215321303210 1 11 (160452685144365) box23860_16_gram57 box23860_16_gram78
theorem box23860_16_gram56_checked : box23860_16_gram56.checkToFrom row23860Orientation.signs (fun _ => false) box23860_16_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_16_gram56_run box23860_16_gram56_left_eq box23860_16_gram56_right_eq box23860_16_gram57_checked box23860_16_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
