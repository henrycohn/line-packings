module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box15.Bounds

/-! # Gram checks for row 23860 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23860_15_gram52_run0 : Option (Grid 12) := box23860_15_gram52_run0Rows.map Grid.ofRows
private theorem box23860_15_gram52_run0_eq : (box23860_15_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23860_15_gram52_run0 := by decide +kernel

private theorem box23860_15_gram52_run : box23860_15_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23860_15_gram52_run0 :=
  box23860_15_gram52_run0_eq

private def box23860_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram52_run0 0 0 1 11 (160479671668762) false).map Grid.toRows)
private def box23860_15_gram52_left : Option (Grid 12) := box23860_15_gram52_leftRows.map Grid.ofRows
private theorem box23860_15_gram52_left_eq : splitChild? row23860Orientation.signs box23860_15_gram52_run0 0 0 1 11 (160479671668762) false = box23860_15_gram52_left := by decide +kernel

private def box23860_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram52_run0 0 0 1 11 (160479671668762) true).map Grid.toRows)
private def box23860_15_gram52_right : Option (Grid 12) := box23860_15_gram52_rightRows.map Grid.ofRows
private theorem box23860_15_gram52_right_eq : splitChild? row23860Orientation.signs box23860_15_gram52_run0 0 0 1 11 (160479671668762) true = box23860_15_gram52_right := by decide +kernel

private def box23860_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram52_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_15_gram53_run0 : Option (Grid 12) := box23860_15_gram53_run0Rows.map Grid.ofRows
private theorem box23860_15_gram53_run0_eq : (box23860_15_gram52_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_15_gram53_run0 := by decide +kernel

private theorem box23860_15_gram53_run : box23860_15_gram52_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_15_gram53_run0 :=
  box23860_15_gram53_run0_eq

private def box23860_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram53_run0 0 0 0 5 (165662251246528) false).map Grid.toRows)
private def box23860_15_gram53_left : Option (Grid 12) := box23860_15_gram53_leftRows.map Grid.ofRows
private theorem box23860_15_gram53_left_eq : splitChild? row23860Orientation.signs box23860_15_gram53_run0 0 0 0 5 (165662251246528) false = box23860_15_gram53_left := by decide +kernel

private def box23860_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram53_run0 0 0 0 5 (165662251246528) true).map Grid.toRows)
private def box23860_15_gram53_right : Option (Grid 12) := box23860_15_gram53_rightRows.map Grid.ofRows
private theorem box23860_15_gram53_right_eq : splitChild? row23860Orientation.signs box23860_15_gram53_run0 0 0 0 5 (165662251246528) true = box23860_15_gram53_right := by decide +kernel

private def box23860_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram53_left.bind (run row23860Orientation.signs 32 0xb532b261b351b25132515321b160215053206120321021b5b0526052b261b061b2515021b1602150654021305420612032106052b061b0514051502161b05460426021502130321061b560524251b05140515021546021506540))).map Grid.toRows)
private def box23860_15_gram54_run0 : Option (Grid 12) := box23860_15_gram54_run0Rows.map Grid.ofRows
private theorem box23860_15_gram54_run0_eq : (box23860_15_gram53_left.bind (run row23860Orientation.signs 32 0xb532b261b351b25132515321b160215053206120321021b5b0526052b261b061b2515021b1602150654021305420612032106052b061b0514051502161b05460426021502130321061b560524251b05140515021546021506540)) = box23860_15_gram54_run0 := by decide +kernel

private def box23860_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram54_run0.bind (run row23860Orientation.signs 13 0xb532b261b351b25132515321b160215053206120321021b5b052))).map Grid.toRows)
private def box23860_15_gram54_run32 : Option (Grid 12) := box23860_15_gram54_run32Rows.map Grid.ofRows
private theorem box23860_15_gram54_run32_eq : (box23860_15_gram54_run0.bind (run row23860Orientation.signs 13 0xb532b261b351b25132515321b160215053206120321021b5b052)) = box23860_15_gram54_run32 := by decide +kernel

private theorem box23860_15_gram54_run : box23860_15_gram53_left.bind (run row23860Orientation.signs 45 0xb532b261b351b25132515321b160215053206120321021b5b0526052b261b061b2515021b1602150654021305420612032106052b061b0514051502161b05460426021502130321061b560524251b05140515021546021506540) = box23860_15_gram54_run32 :=
  run_from_eq row23860Orientation.signs 32 13 0xb532b261b351b25132515321b160215053206120321021b5b0526052b261b061b2515021b1602150654021305420612032106052b061b0514051502161b05460426021502130321061b560524251b05140515021546021506540 box23860_15_gram54_run0_eq (box23860_15_gram54_run32_eq)

def box23860_15_gram54 : Tree 12 := .close 45 0xb532b261b351b25132515321b160215053206120321021b5b0526052b261b061b2515021b1602150654021305420612032106052b061b0514051502161b05460426021502130321061b560524251b05140515021546021506540
private theorem box23860_15_gram54_checked : box23860_15_gram54.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram54_run (by decide +kernel)

private theorem box23860_15_gram55_run : box23860_15_gram53_right.bind (run row23860Orientation.signs 0 0x0) = box23860_15_gram53_right :=
  run_from_zero row23860Orientation.signs 0 box23860_15_gram53_right

private def box23860_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram53_right 0 0 1 11 (137347822306155) false).map Grid.toRows)
private def box23860_15_gram55_left : Option (Grid 12) := box23860_15_gram55_leftRows.map Grid.ofRows
private theorem box23860_15_gram55_left_eq : splitChild? row23860Orientation.signs box23860_15_gram53_right 0 0 1 11 (137347822306155) false = box23860_15_gram55_left := by decide +kernel

private def box23860_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram53_right 0 0 1 11 (137347822306155) true).map Grid.toRows)
private def box23860_15_gram55_right : Option (Grid 12) := box23860_15_gram55_rightRows.map Grid.ofRows
private theorem box23860_15_gram55_right_eq : splitChild? row23860Orientation.signs box23860_15_gram53_right 0 0 1 11 (137347822306155) true = box23860_15_gram55_right := by decide +kernel

private def box23860_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram55_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
private def box23860_15_gram56_run0 : Option (Grid 12) := box23860_15_gram56_run0Rows.map Grid.ofRows
private theorem box23860_15_gram56_run0_eq : (box23860_15_gram55_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_15_gram56_run0 := by decide +kernel

private theorem box23860_15_gram56_run : box23860_15_gram55_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_15_gram56_run0 :=
  box23860_15_gram56_run0_eq

private def box23860_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram56_run0 0 0 0 5 (186202810820252) false).map Grid.toRows)
private def box23860_15_gram56_left : Option (Grid 12) := box23860_15_gram56_leftRows.map Grid.ofRows
private theorem box23860_15_gram56_left_eq : splitChild? row23860Orientation.signs box23860_15_gram56_run0 0 0 0 5 (186202810820252) false = box23860_15_gram56_left := by decide +kernel

private def box23860_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram56_run0 0 0 0 5 (186202810820252) true).map Grid.toRows)
private def box23860_15_gram56_right : Option (Grid 12) := box23860_15_gram56_rightRows.map Grid.ofRows
private theorem box23860_15_gram56_right_eq : splitChild? row23860Orientation.signs box23860_15_gram56_run0 0 0 0 5 (186202810820252) true = box23860_15_gram56_right := by decide +kernel

private def box23860_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram56_left.bind (run row23860Orientation.signs 5 0x60527032405121505310))).map Grid.toRows)
private def box23860_15_gram57_run0 : Option (Grid 12) := box23860_15_gram57_run0Rows.map Grid.ofRows
private theorem box23860_15_gram57_run0_eq : (box23860_15_gram56_left.bind (run row23860Orientation.signs 5 0x60527032405121505310)) = box23860_15_gram57_run0 := by decide +kernel

private theorem box23860_15_gram57_run : box23860_15_gram56_left.bind (run row23860Orientation.signs 5 0x60527032405121505310) = box23860_15_gram57_run0 :=
  box23860_15_gram57_run0_eq

private def box23860_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram57_run0 0 0 1 11 (125781897624851) false).map Grid.toRows)
private def box23860_15_gram57_left : Option (Grid 12) := box23860_15_gram57_leftRows.map Grid.ofRows
private theorem box23860_15_gram57_left_eq : splitChild? row23860Orientation.signs box23860_15_gram57_run0 0 0 1 11 (125781897624851) false = box23860_15_gram57_left := by decide +kernel

private def box23860_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram57_run0 0 0 1 11 (125781897624851) true).map Grid.toRows)
private def box23860_15_gram57_right : Option (Grid 12) := box23860_15_gram57_rightRows.map Grid.ofRows
private theorem box23860_15_gram57_right_eq : splitChild? row23860Orientation.signs box23860_15_gram57_run0 0 0 1 11 (125781897624851) true = box23860_15_gram57_right := by decide +kernel

private def box23860_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram57_left.bind (run row23860Orientation.signs 32 0xa3b995b6a396ba40a6406340a07260527053a543a2434251a641b321432163103210a39621b5738561b021b0b9604260a64065406340a0727053a2437532b261b061b2514251a641432164b061b021b0b3106310321021b57385a1b4a39460527532b261b061432161b021b094604260654021b5738560527532b261b06164b021b06540321021b573856052b261b06164b021b0654060527532b261b06164b061b021b065406052b26143514251405164b0654061b5738554b1b05121303210))).map Grid.toRows)
private def box23860_15_gram58_run0 : Option (Grid 12) := box23860_15_gram58_run0Rows.map Grid.ofRows
private theorem box23860_15_gram58_run0_eq : (box23860_15_gram57_left.bind (run row23860Orientation.signs 32 0xa3b995b6a396ba40a6406340a07260527053a543a2434251a641b321432163103210a39621b5738561b021b0b9604260a64065406340a0727053a2437532b261b061b2514251a641432164b061b021b0b3106310321021b57385a1b4a39460527532b261b061432161b021b094604260654021b5738560527532b261b06164b021b06540321021b573856052b261b06164b021b0654060527532b261b06164b061b021b065406052b26143514251405164b0654061b5738554b1b05121303210)) = box23860_15_gram58_run0 := by decide +kernel

private def box23860_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram58_run0.bind (run row23860Orientation.signs 32 0xa3b995b6a396ba40a6406340a07260527053a543a2434251a641b321432163103210a39621b5738561b021b0b9604260a64065406340a0727053a2437532b261b061b2514251a641432164b061b021b0b3106310321021b57385a1b4a39460527532b261b061432161b021b094604260654021b5738560527532b261b06164b0))).map Grid.toRows)
private def box23860_15_gram58_run32 : Option (Grid 12) := box23860_15_gram58_run32Rows.map Grid.ofRows
private theorem box23860_15_gram58_run32_eq : (box23860_15_gram58_run0.bind (run row23860Orientation.signs 32 0xa3b995b6a396ba40a6406340a07260527053a543a2434251a641b321432163103210a39621b5738561b021b0b9604260a64065406340a0727053a2437532b261b061b2514251a641432164b061b021b0b3106310321021b57385a1b4a39460527532b261b061432161b021b094604260654021b5738560527532b261b06164b0)) = box23860_15_gram58_run32 := by decide +kernel

private def box23860_15_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram58_run32.bind (run row23860Orientation.signs 32 0xa3b995b6a396ba40a6406340a07260527053a543a2434251a641b321432163103210a39621b5738561b021b0b9604260a64065406340a0727053a2437532b261))).map Grid.toRows)
private def box23860_15_gram58_run64 : Option (Grid 12) := box23860_15_gram58_run64Rows.map Grid.ofRows
private theorem box23860_15_gram58_run64_eq : (box23860_15_gram58_run32.bind (run row23860Orientation.signs 32 0xa3b995b6a396ba40a6406340a07260527053a543a2434251a641b321432163103210a39621b5738561b021b0b9604260a64065406340a0727053a2437532b261)) = box23860_15_gram58_run64 := by decide +kernel

private theorem box23860_15_gram58_run : box23860_15_gram57_left.bind (run row23860Orientation.signs 96 0xa3b995b6a396ba40a6406340a07260527053a543a2434251a641b321432163103210a39621b5738561b021b0b9604260a64065406340a0727053a2437532b261b061b2514251a641432164b061b021b0b3106310321021b57385a1b4a39460527532b261b061432161b021b094604260654021b5738560527532b261b06164b021b06540321021b573856052b261b06164b021b0654060527532b261b06164b061b021b065406052b26143514251405164b0654061b5738554b1b05121303210) = box23860_15_gram58_run64 :=
  run_from_eq row23860Orientation.signs 32 64 0xa3b995b6a396ba40a6406340a07260527053a543a2434251a641b321432163103210a39621b5738561b021b0b9604260a64065406340a0727053a2437532b261b061b2514251a641432164b061b021b0b3106310321021b57385a1b4a39460527532b261b061432161b021b094604260654021b5738560527532b261b06164b021b06540321021b573856052b261b06164b021b0654060527532b261b06164b061b021b065406052b26143514251405164b0654061b5738554b1b05121303210 box23860_15_gram58_run0_eq (run_from_eq row23860Orientation.signs 32 32 0xa3b995b6a396ba40a6406340a07260527053a543a2434251a641b321432163103210a39621b5738561b021b0b9604260a64065406340a0727053a2437532b261b061b2514251a641432164b061b021b0b3106310321021b57385a1b4a39460527532b261b061432161b021b094604260654021b5738560527532b261b06164b0 box23860_15_gram58_run32_eq (box23860_15_gram58_run64_eq))

private def box23860_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram58_run64 0 0 0 5 (175932531033390) false).map Grid.toRows)
private def box23860_15_gram58_left : Option (Grid 12) := box23860_15_gram58_leftRows.map Grid.ofRows
private theorem box23860_15_gram58_left_eq : splitChild? row23860Orientation.signs box23860_15_gram58_run64 0 0 0 5 (175932531033390) false = box23860_15_gram58_left := by decide +kernel

private def box23860_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram58_run64 0 0 0 5 (175932531033390) true).map Grid.toRows)
private def box23860_15_gram58_right : Option (Grid 12) := box23860_15_gram58_rightRows.map Grid.ofRows
private theorem box23860_15_gram58_right_eq : splitChild? row23860Orientation.signs box23860_15_gram58_run64 0 0 0 5 (175932531033390) true = box23860_15_gram58_right := by decide +kernel

private def box23860_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram58_left.bind (run row23860Orientation.signs 22 0xa38773a5a895a3957385a87598b395b385b3a54343b2b352a5327532b261b3514351b2514251956021505310))).map Grid.toRows)
private def box23860_15_gram59_run0 : Option (Grid 12) := box23860_15_gram59_run0Rows.map Grid.ofRows
private theorem box23860_15_gram59_run0_eq : (box23860_15_gram58_left.bind (run row23860Orientation.signs 22 0xa38773a5a895a3957385a87598b395b385b3a54343b2b352a5327532b261b3514351b2514251956021505310)) = box23860_15_gram59_run0 := by decide +kernel

private theorem box23860_15_gram59_run : box23860_15_gram58_left.bind (run row23860Orientation.signs 22 0xa38773a5a895a3957385a87598b395b385b3a54343b2b352a5327532b261b3514351b2514251956021505310) = box23860_15_gram59_run0 :=
  box23860_15_gram59_run0_eq

def box23860_15_gram59 : Tree 12 := .close 22 0xa38773a5a895a3957385a87598b395b385b3a54343b2b352a5327532b261b3514351b2514251956021505310
private theorem box23860_15_gram59_checked : box23860_15_gram59.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram59_run (by decide +kernel)

private def box23860_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram58_right.bind (run row23860Orientation.signs 13 0x643164b063a943a9a37573a4a5436052a5327532435174205310))).map Grid.toRows)
private def box23860_15_gram60_run0 : Option (Grid 12) := box23860_15_gram60_run0Rows.map Grid.ofRows
private theorem box23860_15_gram60_run0_eq : (box23860_15_gram58_right.bind (run row23860Orientation.signs 13 0x643164b063a943a9a37573a4a5436052a5327532435174205310)) = box23860_15_gram60_run0 := by decide +kernel

private theorem box23860_15_gram60_run : box23860_15_gram58_right.bind (run row23860Orientation.signs 13 0x643164b063a943a9a37573a4a5436052a5327532435174205310) = box23860_15_gram60_run0 :=
  box23860_15_gram60_run0_eq

def box23860_15_gram60 : Tree 12 := .close 13 0x643164b063a943a9a37573a4a5436052a5327532435174205310
private theorem box23860_15_gram60_checked : box23860_15_gram60.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram60_run (by decide +kernel)

def box23860_15_gram58 : Tree 12 := .split 96 0xa3b995b6a396ba40a6406340a07260527053a543a2434251a641b321432163103210a39621b5738561b021b0b9604260a64065406340a0727053a2437532b261b061b2514251a641432164b061b021b0b3106310321021b57385a1b4a39460527532b261b061432161b021b094604260654021b5738560527532b261b06164b021b06540321021b573856052b261b06164b021b0654060527532b261b06164b061b021b065406052b26143514251405164b0654061b5738554b1b05121303210 0 5 (175932531033390) box23860_15_gram59 box23860_15_gram60
private theorem box23860_15_gram58_checked : box23860_15_gram58.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram57_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram58_run box23860_15_gram58_left_eq box23860_15_gram58_right_eq box23860_15_gram59_checked box23860_15_gram60_checked

private def box23860_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram57_right.bind (run row23860Orientation.signs 14 0xb26121b0b1206120b21021b5b26121b061b521b5b261b05121303210))).map Grid.toRows)
private def box23860_15_gram61_run0 : Option (Grid 12) := box23860_15_gram61_run0Rows.map Grid.ofRows
private theorem box23860_15_gram61_run0_eq : (box23860_15_gram57_right.bind (run row23860Orientation.signs 14 0xb26121b0b1206120b21021b5b26121b061b521b5b261b05121303210)) = box23860_15_gram61_run0 := by decide +kernel

private theorem box23860_15_gram61_run : box23860_15_gram57_right.bind (run row23860Orientation.signs 14 0xb26121b0b1206120b21021b5b26121b061b521b5b261b05121303210) = box23860_15_gram61_run0 :=
  box23860_15_gram61_run0_eq

def box23860_15_gram61 : Tree 12 := .close 14 0xb26121b0b1206120b21021b5b26121b061b521b5b261b05121303210
private theorem box23860_15_gram61_checked : box23860_15_gram61.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram61_run (by decide +kernel)

def box23860_15_gram57 : Tree 12 := .split 5 0x60527032405121505310 1 11 (125781897624851) box23860_15_gram58 box23860_15_gram61
private theorem box23860_15_gram57_checked : box23860_15_gram57.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram57_run box23860_15_gram57_left_eq box23860_15_gram57_right_eq box23860_15_gram58_checked box23860_15_gram61_checked

private def box23860_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram56_right.bind (run row23860Orientation.signs 6 0x321021533210738521505310))).map Grid.toRows)
private def box23860_15_gram62_run0 : Option (Grid 12) := box23860_15_gram62_run0Rows.map Grid.ofRows
private theorem box23860_15_gram62_run0_eq : (box23860_15_gram56_right.bind (run row23860Orientation.signs 6 0x321021533210738521505310)) = box23860_15_gram62_run0 := by decide +kernel

private theorem box23860_15_gram62_run : box23860_15_gram56_right.bind (run row23860Orientation.signs 6 0x321021533210738521505310) = box23860_15_gram62_run0 :=
  box23860_15_gram62_run0_eq

private def box23860_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram62_run0 0 0 1 11 (125781897624851) false).map Grid.toRows)
private def box23860_15_gram62_left : Option (Grid 12) := box23860_15_gram62_leftRows.map Grid.ofRows
private theorem box23860_15_gram62_left_eq : splitChild? row23860Orientation.signs box23860_15_gram62_run0 0 0 1 11 (125781897624851) false = box23860_15_gram62_left := by decide +kernel

private def box23860_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram62_run0 0 0 1 11 (125781897624851) true).map Grid.toRows)
private def box23860_15_gram62_right : Option (Grid 12) := box23860_15_gram62_rightRows.map Grid.ofRows
private theorem box23860_15_gram62_right_eq : splitChild? row23860Orientation.signs box23860_15_gram62_run0 0 0 1 11 (125781897624851) true = box23860_15_gram62_right := by decide +kernel

private def box23860_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram62_left.bind (run row23860Orientation.signs 11 0xa243a372a243a37242534351405161b061b554b1b051))).map Grid.toRows)
private def box23860_15_gram63_run0 : Option (Grid 12) := box23860_15_gram63_run0Rows.map Grid.ofRows
private theorem box23860_15_gram63_run0_eq : (box23860_15_gram62_left.bind (run row23860Orientation.signs 11 0xa243a372a243a37242534351405161b061b554b1b051)) = box23860_15_gram63_run0 := by decide +kernel

private theorem box23860_15_gram63_run : box23860_15_gram62_left.bind (run row23860Orientation.signs 11 0xa243a372a243a37242534351405161b061b554b1b051) = box23860_15_gram63_run0 :=
  box23860_15_gram63_run0_eq

private def box23860_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram63_run0 0 0 0 5 (196473090607114) false).map Grid.toRows)
private def box23860_15_gram63_left : Option (Grid 12) := box23860_15_gram63_leftRows.map Grid.ofRows
private theorem box23860_15_gram63_left_eq : splitChild? row23860Orientation.signs box23860_15_gram63_run0 0 0 0 5 (196473090607114) false = box23860_15_gram63_left := by decide +kernel

private def box23860_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram63_run0 0 0 0 5 (196473090607114) true).map Grid.toRows)
private def box23860_15_gram63_right : Option (Grid 12) := box23860_15_gram63_rightRows.map Grid.ofRows
private theorem box23860_15_gram63_right_eq : splitChild? row23860Orientation.signs box23860_15_gram63_run0 0 0 0 5 (196473090607114) true = box23860_15_gram63_right := by decide +kernel

private def box23860_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram63_left.bind (run row23860Orientation.signs 32 0x60a4a693a072a3b9b3a963a9b3a8a875a375a853a543a2436052a532ba40a6406540a3b9a543a243a0726052ba406540a39442537053a243a372a072635294b064b0b96042603210738542537053a243a372605270324261b35143514251b05140513250215065405310))).map Grid.toRows)
private def box23860_15_gram64_run0 : Option (Grid 12) := box23860_15_gram64_run0Rows.map Grid.ofRows
private theorem box23860_15_gram64_run0_eq : (box23860_15_gram63_left.bind (run row23860Orientation.signs 32 0x60a4a693a072a3b9b3a963a9b3a8a875a375a853a543a2436052a532ba40a6406540a3b9a543a243a0726052ba406540a39442537053a243a372a072635294b064b0b96042603210738542537053a243a372605270324261b35143514251b05140513250215065405310)) = box23860_15_gram64_run0 := by decide +kernel

private def box23860_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram64_run0.bind (run row23860Orientation.signs 21 0x60a4a693a072a3b9b3a963a9b3a8a875a375a853a543a2436052a532ba40a6406540a3b9a543a243a072))).map Grid.toRows)
private def box23860_15_gram64_run32 : Option (Grid 12) := box23860_15_gram64_run32Rows.map Grid.ofRows
private theorem box23860_15_gram64_run32_eq : (box23860_15_gram64_run0.bind (run row23860Orientation.signs 21 0x60a4a693a072a3b9b3a963a9b3a8a875a375a853a543a2436052a532ba40a6406540a3b9a543a243a072)) = box23860_15_gram64_run32 := by decide +kernel

private theorem box23860_15_gram64_run : box23860_15_gram63_left.bind (run row23860Orientation.signs 53 0x60a4a693a072a3b9b3a963a9b3a8a875a375a853a543a2436052a532ba40a6406540a3b9a543a243a0726052ba406540a39442537053a243a372a072635294b064b0b96042603210738542537053a243a372605270324261b35143514251b05140513250215065405310) = box23860_15_gram64_run32 :=
  run_from_eq row23860Orientation.signs 32 21 0x60a4a693a072a3b9b3a963a9b3a8a875a375a853a543a2436052a532ba40a6406540a3b9a543a243a0726052ba406540a39442537053a243a372a072635294b064b0b96042603210738542537053a243a372605270324261b35143514251b05140513250215065405310 box23860_15_gram64_run0_eq (box23860_15_gram64_run32_eq)

def box23860_15_gram64 : Tree 12 := .close 53 0x60a4a693a072a3b9b3a963a9b3a8a875a375a853a543a2436052a532ba40a6406540a3b9a543a243a0726052ba406540a39442537053a243a372a072635294b064b0b96042603210738542537053a243a372605270324261b35143514251b05140513250215065405310
private theorem box23860_15_gram64_checked : box23860_15_gram64.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram64_run (by decide +kernel)

private def box23860_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram63_right.bind (run row23860Orientation.signs 32 0x6031613063a9a3b8a875a853a543a532ba40a640a540a340a3b9a0b9a394a07294b064b061b0b960ba40a243a07260527032a394a24365b2a372b26194b0b96032107385b25342532153a243a372b2614261b3514351b051325021505310))).map Grid.toRows)
private def box23860_15_gram65_run0 : Option (Grid 12) := box23860_15_gram65_run0Rows.map Grid.ofRows
private theorem box23860_15_gram65_run0_eq : (box23860_15_gram63_right.bind (run row23860Orientation.signs 32 0x6031613063a9a3b8a875a853a543a532ba40a640a540a340a3b9a0b9a394a07294b064b061b0b960ba40a243a07260527032a394a24365b2a372b26194b0b96032107385b25342532153a243a372b2614261b3514351b051325021505310)) = box23860_15_gram65_run0 := by decide +kernel

private def box23860_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram65_run0.bind (run row23860Orientation.signs 15 0x6031613063a9a3b8a875a853a543a532ba40a640a540a340a3b9a0b9a394))).map Grid.toRows)
private def box23860_15_gram65_run32 : Option (Grid 12) := box23860_15_gram65_run32Rows.map Grid.ofRows
private theorem box23860_15_gram65_run32_eq : (box23860_15_gram65_run0.bind (run row23860Orientation.signs 15 0x6031613063a9a3b8a875a853a543a532ba40a640a540a340a3b9a0b9a394)) = box23860_15_gram65_run32 := by decide +kernel

private theorem box23860_15_gram65_run : box23860_15_gram63_right.bind (run row23860Orientation.signs 47 0x6031613063a9a3b8a875a853a543a532ba40a640a540a340a3b9a0b9a394a07294b064b061b0b960ba40a243a07260527032a394a24365b2a372b26194b0b96032107385b25342532153a243a372b2614261b3514351b051325021505310) = box23860_15_gram65_run32 :=
  run_from_eq row23860Orientation.signs 32 15 0x6031613063a9a3b8a875a853a543a532ba40a640a540a340a3b9a0b9a394a07294b064b061b0b960ba40a243a07260527032a394a24365b2a372b26194b0b96032107385b25342532153a243a372b2614261b3514351b051325021505310 box23860_15_gram65_run0_eq (box23860_15_gram65_run32_eq)

def box23860_15_gram65 : Tree 12 := .close 47 0x6031613063a9a3b8a875a853a543a532ba40a640a540a340a3b9a0b9a394a07294b064b061b0b960ba40a243a07260527032a394a24365b2a372b26194b0b96032107385b25342532153a243a372b2614261b3514351b051325021505310
private theorem box23860_15_gram65_checked : box23860_15_gram65.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram65_run (by decide +kernel)

def box23860_15_gram63 : Tree 12 := .split 11 0xa243a372a243a37242534351405161b061b554b1b051 0 5 (196473090607114) box23860_15_gram64 box23860_15_gram65
private theorem box23860_15_gram63_checked : box23860_15_gram63.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram63_run box23860_15_gram63_left_eq box23860_15_gram63_right_eq box23860_15_gram64_checked box23860_15_gram65_checked

private def box23860_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram62_right.bind (run row23860Orientation.signs 32 0x21b5a1b4a072b261ba402153a243a372a0727032321021b542532153a243a372b2614260321042532153a243a3726052321021b5ba6442532153a243a372b261a04164b042606540321021b542532153b26143514051321061b521b5a1b454b1b261b051))).map Grid.toRows)
private def box23860_15_gram66_run0 : Option (Grid 12) := box23860_15_gram66_run0Rows.map Grid.ofRows
private theorem box23860_15_gram66_run0_eq : (box23860_15_gram62_right.bind (run row23860Orientation.signs 32 0x21b5a1b4a072b261ba402153a243a372a0727032321021b542532153a243a372b2614260321042532153a243a3726052321021b5ba6442532153a243a372b261a04164b042606540321021b542532153b26143514051321061b521b5a1b454b1b261b051)) = box23860_15_gram66_run0 := by decide +kernel

private def box23860_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram66_run0.bind (run row23860Orientation.signs 18 0x21b5a1b4a072b261ba402153a243a372a0727032321021b542532153a243a372b2614260))).map Grid.toRows)
private def box23860_15_gram66_run32 : Option (Grid 12) := box23860_15_gram66_run32Rows.map Grid.ofRows
private theorem box23860_15_gram66_run32_eq : (box23860_15_gram66_run0.bind (run row23860Orientation.signs 18 0x21b5a1b4a072b261ba402153a243a372a0727032321021b542532153a243a372b2614260)) = box23860_15_gram66_run32 := by decide +kernel

private theorem box23860_15_gram66_run : box23860_15_gram62_right.bind (run row23860Orientation.signs 50 0x21b5a1b4a072b261ba402153a243a372a0727032321021b542532153a243a372b2614260321042532153a243a3726052321021b5ba6442532153a243a372b261a04164b042606540321021b542532153b26143514051321061b521b5a1b454b1b261b051) = box23860_15_gram66_run32 :=
  run_from_eq row23860Orientation.signs 32 18 0x21b5a1b4a072b261ba402153a243a372a0727032321021b542532153a243a372b2614260321042532153a243a3726052321021b5ba6442532153a243a372b261a04164b042606540321021b542532153b26143514051321061b521b5a1b454b1b261b051 box23860_15_gram66_run0_eq (box23860_15_gram66_run32_eq)

private def box23860_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram66_run32 0 0 0 5 (196473090607114) false).map Grid.toRows)
private def box23860_15_gram66_left : Option (Grid 12) := box23860_15_gram66_leftRows.map Grid.ofRows
private theorem box23860_15_gram66_left_eq : splitChild? row23860Orientation.signs box23860_15_gram66_run32 0 0 0 5 (196473090607114) false = box23860_15_gram66_left := by decide +kernel

private def box23860_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram66_run32 0 0 0 5 (196473090607114) true).map Grid.toRows)
private def box23860_15_gram66_right : Option (Grid 12) := box23860_15_gram66_rightRows.map Grid.ofRows
private theorem box23860_15_gram66_right_eq : splitChild? row23860Orientation.signs box23860_15_gram66_run32 0 0 0 5 (196473090607114) true = box23860_15_gram66_right := by decide +kernel

private def box23860_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram66_left.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a37573a4a54395439562a53276214321a2b092b061b094a0a6904260ba40a640a5406540a340742071203210a3b9a0b921b5a394a072605271327032a2b1b261b32194b064b0b96042604250ba406540321021b57385a1b4b253a07260527032a2b1b261b3514351b251b051405132502150ba4065405310))).map Grid.toRows)
private def box23860_15_gram67_run0 : Option (Grid 12) := box23860_15_gram67_run0Rows.map Grid.ofRows
private theorem box23860_15_gram67_run0_eq : (box23860_15_gram66_left.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a37573a4a54395439562a53276214321a2b092b061b094a0a6904260ba40a640a5406540a340742071203210a3b9a0b921b5a394a072605271327032a2b1b261b32194b064b0b96042604250ba406540321021b57385a1b4b253a07260527032a2b1b261b3514351b251b051405132502150ba4065405310)) = box23860_15_gram67_run0 := by decide +kernel

private def box23860_15_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram67_run0.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a37573a4a54395439562a53276214321a2b092b061b094a0a6904260ba40a640a5406540a340742071203210a3b9a0b921b5a394a0726052))).map Grid.toRows)
private def box23860_15_gram67_run32 : Option (Grid 12) := box23860_15_gram67_run32Rows.map Grid.ofRows
private theorem box23860_15_gram67_run32_eq : (box23860_15_gram67_run0.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a37573a4a54395439562a53276214321a2b092b061b094a0a6904260ba40a640a5406540a340742071203210a3b9a0b921b5a394a0726052)) = box23860_15_gram67_run32 := by decide +kernel

private theorem box23860_15_gram67_run : box23860_15_gram66_left.bind (run row23860Orientation.signs 64 0x53a9957697a576a5a37573a4a54395439562a53276214321a2b092b061b094a0a6904260ba40a640a5406540a340742071203210a3b9a0b921b5a394a072605271327032a2b1b261b32194b064b0b96042604250ba406540321021b57385a1b4b253a07260527032a2b1b261b3514351b251b051405132502150ba4065405310) = box23860_15_gram67_run32 :=
  run_from_eq row23860Orientation.signs 32 32 0x53a9957697a576a5a37573a4a54395439562a53276214321a2b092b061b094a0a6904260ba40a640a5406540a340742071203210a3b9a0b921b5a394a072605271327032a2b1b261b32194b064b0b96042604250ba406540321021b57385a1b4b253a07260527032a2b1b261b3514351b251b051405132502150ba4065405310 box23860_15_gram67_run0_eq (box23860_15_gram67_run32_eq)

def box23860_15_gram67 : Tree 12 := .close 64 0x53a9957697a576a5a37573a4a54395439562a53276214321a2b092b061b094a0a6904260ba40a640a5406540a340742071203210a3b9a0b921b5a394a072605271327032a2b1b261b32194b064b0b96042604250ba406540321021b57385a1b4b253a07260527032a2b1b261b3514351b251b051405132502150ba4065405310
private theorem box23860_15_gram67_checked : box23860_15_gram67.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram66_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram67_run (by decide +kernel)

private def box23860_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram66_right.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a354a693a543954365b276a26352a5327532b26194a0a6403210a3b973a5a375a2532153a543a532a0b1a641a03161b0b960ba406340a3b9a394a0729562605294b064b092b0b960ba40a543a24365b2a372a07232107385b253425321537053a243b3514351b05140514250215053103210))).map Grid.toRows)
private def box23860_15_gram68_run0 : Option (Grid 12) := box23860_15_gram68_run0Rows.map Grid.ofRows
private theorem box23860_15_gram68_run0_eq : (box23860_15_gram66_right.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a354a693a543954365b276a26352a5327532b26194a0a6403210a3b973a5a375a2532153a543a532a0b1a641a03161b0b960ba406340a3b9a394a0729562605294b064b092b0b960ba40a543a24365b2a372a07232107385b253425321537053a243b3514351b05140514250215053103210)) = box23860_15_gram68_run0 := by decide +kernel

private def box23860_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram68_run0.bind (run row23860Orientation.signs 29 0x53a9957697a576a5a354a693a543954365b276a26352a5327532b26194a0a6403210a3b973a5a375a2532153a543a532a0b1a641a03161b0b960))).map Grid.toRows)
private def box23860_15_gram68_run32 : Option (Grid 12) := box23860_15_gram68_run32Rows.map Grid.ofRows
private theorem box23860_15_gram68_run32_eq : (box23860_15_gram68_run0.bind (run row23860Orientation.signs 29 0x53a9957697a576a5a354a693a543954365b276a26352a5327532b26194a0a6403210a3b973a5a375a2532153a543a532a0b1a641a03161b0b960)) = box23860_15_gram68_run32 := by decide +kernel

private theorem box23860_15_gram68_run : box23860_15_gram66_right.bind (run row23860Orientation.signs 61 0x53a9957697a576a5a354a693a543954365b276a26352a5327532b26194a0a6403210a3b973a5a375a2532153a543a532a0b1a641a03161b0b960ba406340a3b9a394a0729562605294b064b092b0b960ba40a543a24365b2a372a07232107385b253425321537053a243b3514351b05140514250215053103210) = box23860_15_gram68_run32 :=
  run_from_eq row23860Orientation.signs 32 29 0x53a9957697a576a5a354a693a543954365b276a26352a5327532b26194a0a6403210a3b973a5a375a2532153a543a532a0b1a641a03161b0b960ba406340a3b9a394a0729562605294b064b092b0b960ba40a543a24365b2a372a07232107385b253425321537053a243b3514351b05140514250215053103210 box23860_15_gram68_run0_eq (box23860_15_gram68_run32_eq)

def box23860_15_gram68 : Tree 12 := .close 61 0x53a9957697a576a5a354a693a543954365b276a26352a5327532b26194a0a6403210a3b973a5a375a2532153a543a532a0b1a641a03161b0b960ba406340a3b9a394a0729562605294b064b092b0b960ba40a543a24365b2a372a07232107385b253425321537053a243b3514351b05140514250215053103210
private theorem box23860_15_gram68_checked : box23860_15_gram68.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram68_run (by decide +kernel)

def box23860_15_gram66 : Tree 12 := .split 50 0x21b5a1b4a072b261ba402153a243a372a0727032321021b542532153a243a372b2614260321042532153a243a3726052321021b5ba6442532153a243a372b261a04164b042606540321021b542532153b26143514051321061b521b5a1b454b1b261b051 0 5 (196473090607114) box23860_15_gram67 box23860_15_gram68
private theorem box23860_15_gram66_checked : box23860_15_gram66.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram66_run box23860_15_gram66_left_eq box23860_15_gram66_right_eq box23860_15_gram67_checked box23860_15_gram68_checked

def box23860_15_gram62 : Tree 12 := .split 6 0x321021533210738521505310 1 11 (125781897624851) box23860_15_gram63 box23860_15_gram66
private theorem box23860_15_gram62_checked : box23860_15_gram62.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram62_run box23860_15_gram62_left_eq box23860_15_gram62_right_eq box23860_15_gram63_checked box23860_15_gram66_checked

def box23860_15_gram56 : Tree 12 := .split 3 0x61b5654054b1 0 5 (186202810820252) box23860_15_gram57 box23860_15_gram62
private theorem box23860_15_gram56_checked : box23860_15_gram56.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram56_run box23860_15_gram56_left_eq box23860_15_gram56_right_eq box23860_15_gram57_checked box23860_15_gram62_checked

private def box23860_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram55_right.bind (run row23860Orientation.signs 10 0x61b521b5b261654061b543514051654054b143b1))).map Grid.toRows)
private def box23860_15_gram69_run0 : Option (Grid 12) := box23860_15_gram69_run0Rows.map Grid.ofRows
private theorem box23860_15_gram69_run0_eq : (box23860_15_gram55_right.bind (run row23860Orientation.signs 10 0x61b521b5b261654061b543514051654054b143b1)) = box23860_15_gram69_run0 := by decide +kernel

private theorem box23860_15_gram69_run : box23860_15_gram55_right.bind (run row23860Orientation.signs 10 0x61b521b5b261654061b543514051654054b143b1) = box23860_15_gram69_run0 :=
  box23860_15_gram69_run0_eq

private def box23860_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram69_run0 0 0 0 5 (186202810820252) false).map Grid.toRows)
private def box23860_15_gram69_left : Option (Grid 12) := box23860_15_gram69_leftRows.map Grid.ofRows
private theorem box23860_15_gram69_left_eq : splitChild? row23860Orientation.signs box23860_15_gram69_run0 0 0 0 5 (186202810820252) false = box23860_15_gram69_left := by decide +kernel

private def box23860_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram69_run0 0 0 0 5 (186202810820252) true).map Grid.toRows)
private def box23860_15_gram69_right : Option (Grid 12) := box23860_15_gram69_rightRows.map Grid.ofRows
private theorem box23860_15_gram69_right_eq : splitChild? row23860Orientation.signs box23860_15_gram69_run0 0 0 0 5 (186202810820252) true = box23860_15_gram69_right := by decide +kernel

private def box23860_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram69_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310))).map Grid.toRows)
private def box23860_15_gram70_run0 : Option (Grid 12) := box23860_15_gram70_run0Rows.map Grid.ofRows
private theorem box23860_15_gram70_run0_eq : (box23860_15_gram69_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310)) = box23860_15_gram70_run0 := by decide +kernel

private theorem box23860_15_gram70_run : box23860_15_gram69_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310) = box23860_15_gram70_run0 :=
  box23860_15_gram70_run0_eq

def box23860_15_gram70 : Tree 12 := .close 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310
private theorem box23860_15_gram70_checked : box23860_15_gram70.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram69_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram70_run (by decide +kernel)

private def box23860_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram69_right.bind (run row23860Orientation.signs 32 0x61b521b52153a24365b2a3726052b261423143214260321061b521b52153b261321021b5215365b2b261321061b521b5215365b2b261425132107385b2532153b351405153103210))).map Grid.toRows)
private def box23860_15_gram71_run0 : Option (Grid 12) := box23860_15_gram71_run0Rows.map Grid.ofRows
private theorem box23860_15_gram71_run0_eq : (box23860_15_gram69_right.bind (run row23860Orientation.signs 32 0x61b521b52153a24365b2a3726052b261423143214260321061b521b52153b261321021b5215365b2b261321061b521b5215365b2b261425132107385b2532153b351405153103210)) = box23860_15_gram71_run0 := by decide +kernel

private def box23860_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram71_run0.bind (run row23860Orientation.signs 4 0x61b521b52153a243))).map Grid.toRows)
private def box23860_15_gram71_run32 : Option (Grid 12) := box23860_15_gram71_run32Rows.map Grid.ofRows
private theorem box23860_15_gram71_run32_eq : (box23860_15_gram71_run0.bind (run row23860Orientation.signs 4 0x61b521b52153a243)) = box23860_15_gram71_run32 := by decide +kernel

private theorem box23860_15_gram71_run : box23860_15_gram69_right.bind (run row23860Orientation.signs 36 0x61b521b52153a24365b2a3726052b261423143214260321061b521b52153b261321021b5215365b2b261321061b521b5215365b2b261425132107385b2532153b351405153103210) = box23860_15_gram71_run32 :=
  run_from_eq row23860Orientation.signs 32 4 0x61b521b52153a24365b2a3726052b261423143214260321061b521b52153b261321021b5215365b2b261321061b521b5215365b2b261425132107385b2532153b351405153103210 box23860_15_gram71_run0_eq (box23860_15_gram71_run32_eq)

private def box23860_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram71_run32 0 0 1 11 (148913746987458) false).map Grid.toRows)
private def box23860_15_gram71_left : Option (Grid 12) := box23860_15_gram71_leftRows.map Grid.ofRows
private theorem box23860_15_gram71_left_eq : splitChild? row23860Orientation.signs box23860_15_gram71_run32 0 0 1 11 (148913746987458) false = box23860_15_gram71_left := by decide +kernel

private def box23860_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram71_run32 0 0 1 11 (148913746987458) true).map Grid.toRows)
private def box23860_15_gram71_right : Option (Grid 12) := box23860_15_gram71_rightRows.map Grid.ofRows
private theorem box23860_15_gram71_right_eq : splitChild? row23860Orientation.signs box23860_15_gram71_run32 0 0 1 11 (148913746987458) true = box23860_15_gram71_right := by decide +kernel

private def box23860_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram71_left.bind (run row23860Orientation.signs 32 0x63a96352a342423143214260a6403210a0b921b590b32153a072b35270426042b2617061a64142317621b321532164b061b021b0b9604260ba407120321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b021b0b9604260b7207420321021b5b2532153a243a372b35260527032b261435142514051321061b521b52153a24365b2a37254b142b1b261b051432142603210))).map Grid.toRows)
private def box23860_15_gram72_run0 : Option (Grid 12) := box23860_15_gram72_run0Rows.map Grid.ofRows
private theorem box23860_15_gram72_run0_eq : (box23860_15_gram71_left.bind (run row23860Orientation.signs 32 0x63a96352a342423143214260a6403210a0b921b590b32153a072b35270426042b2617061a64142317621b321532164b061b021b0b9604260ba407120321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b021b0b9604260b7207420321021b5b2532153a243a372b35260527032b261435142514051321061b521b52153a24365b2a37254b142b1b261b051432142603210)) = box23860_15_gram72_run0 := by decide +kernel

private def box23860_15_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram72_run0.bind (run row23860Orientation.signs 32 0x63a96352a342423143214260a6403210a0b921b590b32153a072b35270426042b2617061a64142317621b321532164b061b021b0b9604260ba407120321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b0))).map Grid.toRows)
private def box23860_15_gram72_run32 : Option (Grid 12) := box23860_15_gram72_run32Rows.map Grid.ofRows
private theorem box23860_15_gram72_run32_eq : (box23860_15_gram72_run0.bind (run row23860Orientation.signs 32 0x63a96352a342423143214260a6403210a0b921b590b32153a072b35270426042b2617061a64142317621b321532164b061b021b0b9604260ba407120321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b0)) = box23860_15_gram72_run32 := by decide +kernel

private def box23860_15_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram72_run32.bind (run row23860Orientation.signs 17 0x63a96352a342423143214260a6403210a0b921b590b32153a072b35270426042b261))).map Grid.toRows)
private def box23860_15_gram72_run64 : Option (Grid 12) := box23860_15_gram72_run64Rows.map Grid.ofRows
private theorem box23860_15_gram72_run64_eq : (box23860_15_gram72_run32.bind (run row23860Orientation.signs 17 0x63a96352a342423143214260a6403210a0b921b590b32153a072b35270426042b261)) = box23860_15_gram72_run64 := by decide +kernel

private theorem box23860_15_gram72_run : box23860_15_gram71_left.bind (run row23860Orientation.signs 81 0x63a96352a342423143214260a6403210a0b921b590b32153a072b35270426042b2617061a64142317621b321532164b061b021b0b9604260ba407120321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b021b0b9604260b7207420321021b5b2532153a243a372b35260527032b261435142514051321061b521b52153a24365b2a37254b142b1b261b051432142603210) = box23860_15_gram72_run64 :=
  run_from_eq row23860Orientation.signs 32 49 0x63a96352a342423143214260a6403210a0b921b590b32153a072b35270426042b2617061a64142317621b321532164b061b021b0b9604260ba407120321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b021b0b9604260b7207420321021b5b2532153a243a372b35260527032b261435142514051321061b521b52153a24365b2a37254b142b1b261b051432142603210 box23860_15_gram72_run0_eq (run_from_eq row23860Orientation.signs 32 17 0x63a96352a342423143214260a6403210a0b921b590b32153a072b35270426042b2617061a64142317621b321532164b061b021b0b9604260ba407120321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b0 box23860_15_gram72_run32_eq (box23860_15_gram72_run64_eq))

def box23860_15_gram72 : Tree 12 := .close 81 0x63a96352a342423143214260a6403210a0b921b590b32153a072b35270426042b2617061a64142317621b321532164b061b021b0b9604260ba407120321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b021b0b9604260b7207420321021b5b2532153a243a372b35260527032b261435142514051321061b521b52153a24365b2a37254b142b1b261b051432142603210
private theorem box23860_15_gram72_checked : box23860_15_gram72.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box23860_15_gram72_run (by decide +kernel)

private def box23860_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram71_right.bind (run row23860Orientation.signs 9 0xb352b2613251b321612021b5b253b261b351))).map Grid.toRows)
private def box23860_15_gram73_run0 : Option (Grid 12) := box23860_15_gram73_run0Rows.map Grid.ofRows
private theorem box23860_15_gram73_run0_eq : (box23860_15_gram71_right.bind (run row23860Orientation.signs 9 0xb352b2613251b321612021b5b253b261b351)) = box23860_15_gram73_run0 := by decide +kernel

private theorem box23860_15_gram73_run : box23860_15_gram71_right.bind (run row23860Orientation.signs 9 0xb352b2613251b321612021b5b253b261b351) = box23860_15_gram73_run0 :=
  box23860_15_gram73_run0_eq

def box23860_15_gram73 : Tree 12 := .close 9 0xb352b2613251b321612021b5b253b261b351
private theorem box23860_15_gram73_checked : box23860_15_gram73.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram73_run (by decide +kernel)

def box23860_15_gram71 : Tree 12 := .split 36 0x61b521b52153a24365b2a3726052b261423143214260321061b521b52153b261321021b5215365b2b261321061b521b5215365b2b261425132107385b2532153b351405153103210 1 11 (148913746987458) box23860_15_gram72 box23860_15_gram73
private theorem box23860_15_gram71_checked : box23860_15_gram71.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram69_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram71_run box23860_15_gram71_left_eq box23860_15_gram71_right_eq box23860_15_gram72_checked box23860_15_gram73_checked

def box23860_15_gram69 : Tree 12 := .split 10 0x61b521b5b261654061b543514051654054b143b1 0 5 (186202810820252) box23860_15_gram70 box23860_15_gram71
private theorem box23860_15_gram69_checked : box23860_15_gram69.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram69_run box23860_15_gram69_left_eq box23860_15_gram69_right_eq box23860_15_gram70_checked box23860_15_gram71_checked

def box23860_15_gram55 : Tree 12 := .split 0 0x0 1 11 (137347822306155) box23860_15_gram56 box23860_15_gram69
private theorem box23860_15_gram55_checked : box23860_15_gram55.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram55_run box23860_15_gram55_left_eq box23860_15_gram55_right_eq box23860_15_gram56_checked box23860_15_gram69_checked

def box23860_15_gram53 : Tree 12 := .split 1 0x54b1 0 5 (165662251246528) box23860_15_gram54 box23860_15_gram55
private theorem box23860_15_gram53_checked : box23860_15_gram53.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box23860_15_gram53_run box23860_15_gram53_left_eq box23860_15_gram53_right_eq box23860_15_gram54_checked box23860_15_gram55_checked

private def box23860_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram52_right.bind (run row23860Orientation.signs 32 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b321b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_15_gram74_run0 : Option (Grid 12) := box23860_15_gram74_run0Rows.map Grid.ofRows
private theorem box23860_15_gram74_run0_eq : (box23860_15_gram52_right.bind (run row23860Orientation.signs 32 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b321b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051)) = box23860_15_gram74_run0 := by decide +kernel

private def box23860_15_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram74_run0.bind (run row23860Orientation.signs 3 0xb21021b6b265))).map Grid.toRows)
private def box23860_15_gram74_run32 : Option (Grid 12) := box23860_15_gram74_run32Rows.map Grid.ofRows
private theorem box23860_15_gram74_run32_eq : (box23860_15_gram74_run0.bind (run row23860Orientation.signs 3 0xb21021b6b265)) = box23860_15_gram74_run32 := by decide +kernel

private theorem box23860_15_gram74_run : box23860_15_gram52_right.bind (run row23860Orientation.signs 35 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b321b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051) = box23860_15_gram74_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b321b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051 box23860_15_gram74_run0_eq (box23860_15_gram74_run32_eq)

def box23860_15_gram74 : Tree 12 := .close 35 0xb21021b6b265b25365b2b0626152b321532121b0321021b5b265b25365b2b062b321b130321021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051
private theorem box23860_15_gram74_checked : box23860_15_gram74.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box23860_15_gram74_run (by decide +kernel)

def box23860_15_gram52 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (160479671668762) box23860_15_gram53 box23860_15_gram74
theorem box23860_15_gram52_checked : box23860_15_gram52.checkToFrom row23860Orientation.signs (fun _ => false) box23860_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_15_gram52_run box23860_15_gram52_left_eq box23860_15_gram52_right_eq box23860_15_gram53_checked box23860_15_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
