module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box13.Bounds

/-! # Gram checks for row 23860 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23860_13_gram48_run0 : Option (Grid 12) := box23860_13_gram48_run0Rows.map Grid.ofRows
private theorem box23860_13_gram48_run0_eq : (box23860_13_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23860_13_gram48_run0 := by decide +kernel

private theorem box23860_13_gram48_run : box23860_13_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23860_13_gram48_run0 :=
  box23860_13_gram48_run0_eq

private def box23860_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram48_run0 0 0 1 11 (159931728949547) false).map Grid.toRows)
private def box23860_13_gram48_left : Option (Grid 12) := box23860_13_gram48_leftRows.map Grid.ofRows
private theorem box23860_13_gram48_left_eq : splitChild? row23860Orientation.signs box23860_13_gram48_run0 0 0 1 11 (159931728949547) false = box23860_13_gram48_left := by decide +kernel

private def box23860_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram48_run0 0 0 1 11 (159931728949547) true).map Grid.toRows)
private def box23860_13_gram48_right : Option (Grid 12) := box23860_13_gram48_rightRows.map Grid.ofRows
private theorem box23860_13_gram48_right_eq : splitChild? row23860Orientation.signs box23860_13_gram48_run0 0 0 1 11 (159931728949547) true = box23860_13_gram48_right := by decide +kernel

private def box23860_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram48_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_13_gram49_run0 : Option (Grid 12) := box23860_13_gram49_run0Rows.map Grid.ofRows
private theorem box23860_13_gram49_run0_eq : (box23860_13_gram48_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_13_gram49_run0 := by decide +kernel

private theorem box23860_13_gram49_run : box23860_13_gram48_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_13_gram49_run0 :=
  box23860_13_gram49_run0_eq

private def box23860_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram49_run0 0 0 0 5 (165249489511284) false).map Grid.toRows)
private def box23860_13_gram49_left : Option (Grid 12) := box23860_13_gram49_leftRows.map Grid.ofRows
private theorem box23860_13_gram49_left_eq : splitChild? row23860Orientation.signs box23860_13_gram49_run0 0 0 0 5 (165249489511284) false = box23860_13_gram49_left := by decide +kernel

private def box23860_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram49_run0 0 0 0 5 (165249489511284) true).map Grid.toRows)
private def box23860_13_gram49_right : Option (Grid 12) := box23860_13_gram49_rightRows.map Grid.ofRows
private theorem box23860_13_gram49_right_eq : splitChild? row23860Orientation.signs box23860_13_gram49_run0 0 0 0 5 (165249489511284) true = box23860_13_gram49_right := by decide +kernel

private def box23860_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram49_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753753295609460954065407420531042107385705395626052753240519231502194605460426091602150654021305320321061b573856052405150215460215065405310))).map Grid.toRows)
private def box23860_13_gram50_run0 : Option (Grid 12) := box23860_13_gram50_run0Rows.map Grid.ofRows
private theorem box23860_13_gram50_run0_eq : (box23860_13_gram49_left.bind (run row23860Orientation.signs 32 0x74a994a797a49753753295609460954065407420531042107385705395626052753240519231502194605460426091602150654021305320321061b573856052405150215460215065405310)) = box23860_13_gram50_run0 := by decide +kernel

private def box23860_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram50_run0.bind (run row23860Orientation.signs 6 0x74a994a797a4975375329560))).map Grid.toRows)
private def box23860_13_gram50_run32 : Option (Grid 12) := box23860_13_gram50_run32Rows.map Grid.ofRows
private theorem box23860_13_gram50_run32_eq : (box23860_13_gram50_run0.bind (run row23860Orientation.signs 6 0x74a994a797a4975375329560)) = box23860_13_gram50_run32 := by decide +kernel

private theorem box23860_13_gram50_run : box23860_13_gram49_left.bind (run row23860Orientation.signs 38 0x74a994a797a49753753295609460954065407420531042107385705395626052753240519231502194605460426091602150654021305320321061b573856052405150215460215065405310) = box23860_13_gram50_run32 :=
  run_from_eq row23860Orientation.signs 32 6 0x74a994a797a49753753295609460954065407420531042107385705395626052753240519231502194605460426091602150654021305320321061b573856052405150215460215065405310 box23860_13_gram50_run0_eq (box23860_13_gram50_run32_eq)

def box23860_13_gram50 : Tree 12 := .close 38 0x74a994a797a49753753295609460954065407420531042107385705395626052753240519231502194605460426091602150654021305320321061b573856052405150215460215065405310
private theorem box23860_13_gram50_checked : box23860_13_gram50.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram50_run (by decide +kernel)

private theorem box23860_13_gram51_run : box23860_13_gram49_right.bind (run row23860Orientation.signs 0 0x0) = box23860_13_gram49_right :=
  run_from_zero row23860Orientation.signs 0 box23860_13_gram49_right

private def box23860_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram49_right 0 0 1 11 (136710626180799) false).map Grid.toRows)
private def box23860_13_gram51_left : Option (Grid 12) := box23860_13_gram51_leftRows.map Grid.ofRows
private theorem box23860_13_gram51_left_eq : splitChild? row23860Orientation.signs box23860_13_gram49_right 0 0 1 11 (136710626180799) false = box23860_13_gram51_left := by decide +kernel

private def box23860_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram49_right 0 0 1 11 (136710626180799) true).map Grid.toRows)
private def box23860_13_gram51_right : Option (Grid 12) := box23860_13_gram51_rightRows.map Grid.ofRows
private theorem box23860_13_gram51_right_eq : splitChild? row23860Orientation.signs box23860_13_gram49_right 0 0 1 11 (136710626180799) true = box23860_13_gram51_right := by decide +kernel

private def box23860_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram51_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
private def box23860_13_gram52_run0 : Option (Grid 12) := box23860_13_gram52_run0Rows.map Grid.ofRows
private theorem box23860_13_gram52_run0_eq : (box23860_13_gram51_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_13_gram52_run0 := by decide +kernel

private theorem box23860_13_gram52_run : box23860_13_gram51_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_13_gram52_run0 :=
  box23860_13_gram52_run0_eq

private def box23860_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram52_run0 0 0 0 5 (185811711999163) false).map Grid.toRows)
private def box23860_13_gram52_left : Option (Grid 12) := box23860_13_gram52_leftRows.map Grid.ofRows
private theorem box23860_13_gram52_left_eq : splitChild? row23860Orientation.signs box23860_13_gram52_run0 0 0 0 5 (185811711999163) false = box23860_13_gram52_left := by decide +kernel

private def box23860_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram52_run0 0 0 0 5 (185811711999163) true).map Grid.toRows)
private def box23860_13_gram52_right : Option (Grid 12) := box23860_13_gram52_rightRows.map Grid.ofRows
private theorem box23860_13_gram52_right_eq : splitChild? row23860Orientation.signs box23860_13_gram52_run0 0 0 0 5 (185811711999163) true = box23860_13_gram52_right := by decide +kernel

private def box23860_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram52_left.bind (run row23860Orientation.signs 8 0x21536052654032107032405121505310))).map Grid.toRows)
private def box23860_13_gram53_run0 : Option (Grid 12) := box23860_13_gram53_run0Rows.map Grid.ofRows
private theorem box23860_13_gram53_run0_eq : (box23860_13_gram52_left.bind (run row23860Orientation.signs 8 0x21536052654032107032405121505310)) = box23860_13_gram53_run0 := by decide +kernel

private theorem box23860_13_gram53_run : box23860_13_gram52_left.bind (run row23860Orientation.signs 8 0x21536052654032107032405121505310) = box23860_13_gram53_run0 :=
  box23860_13_gram53_run0_eq

private def box23860_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram53_run0 0 0 1 11 (125100074796425) false).map Grid.toRows)
private def box23860_13_gram53_left : Option (Grid 12) := box23860_13_gram53_leftRows.map Grid.ofRows
private theorem box23860_13_gram53_left_eq : splitChild? row23860Orientation.signs box23860_13_gram53_run0 0 0 1 11 (125100074796425) false = box23860_13_gram53_left := by decide +kernel

private def box23860_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram53_run0 0 0 1 11 (125100074796425) true).map Grid.toRows)
private def box23860_13_gram53_right : Option (Grid 12) := box23860_13_gram53_rightRows.map Grid.ofRows
private theorem box23860_13_gram53_right_eq : splitChild? row23860Orientation.signs box23860_13_gram53_run0 0 0 1 11 (125100074796425) true = box23860_13_gram53_right := by decide +kernel

private def box23860_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram53_left.bind (run row23860Orientation.signs 32 0x63a9a375a543a5327532a54143214260a64063103210a3b9a39621b57385a1b4a07260527532b261b32161b021b0b960ba40a6406540634073857053a243a07260527532b261b2514251a641432164b06540b3106310321021b57385a3947053a2437532b261b0614251432161b021b094604260321021b57385a39460527532b261b061432164b021b0946042606540321021b5738560527532b261b061425164b021b06540321021b5738560527532b261b0614351405164b061b0654061b5738554b1b0512130))).map Grid.toRows)
private def box23860_13_gram54_run0 : Option (Grid 12) := box23860_13_gram54_run0Rows.map Grid.ofRows
private theorem box23860_13_gram54_run0_eq : (box23860_13_gram53_left.bind (run row23860Orientation.signs 32 0x63a9a375a543a5327532a54143214260a64063103210a3b9a39621b57385a1b4a07260527532b261b32161b021b0b960ba40a6406540634073857053a243a07260527532b261b2514251a641432164b06540b3106310321021b57385a3947053a2437532b261b0614251432161b021b094604260321021b57385a39460527532b261b061432164b021b0946042606540321021b5738560527532b261b061425164b021b06540321021b5738560527532b261b0614351405164b061b0654061b5738554b1b0512130)) = box23860_13_gram54_run0 := by decide +kernel

private def box23860_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram54_run0.bind (run row23860Orientation.signs 32 0x63a9a375a543a5327532a54143214260a64063103210a3b9a39621b57385a1b4a07260527532b261b32161b021b0b960ba40a6406540634073857053a243a07260527532b261b2514251a641432164b06540b3106310321021b57385a3947053a2437532b261b0614251432161b021b094604260321021b57385a39460527532b261b061432164b0))).map Grid.toRows)
private def box23860_13_gram54_run32 : Option (Grid 12) := box23860_13_gram54_run32Rows.map Grid.ofRows
private theorem box23860_13_gram54_run32_eq : (box23860_13_gram54_run0.bind (run row23860Orientation.signs 32 0x63a9a375a543a5327532a54143214260a64063103210a3b9a39621b57385a1b4a07260527532b261b32161b021b0b960ba40a6406540634073857053a243a07260527532b261b2514251a641432164b06540b3106310321021b57385a3947053a2437532b261b0614251432161b021b094604260321021b57385a39460527532b261b061432164b0)) = box23860_13_gram54_run32 := by decide +kernel

private def box23860_13_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram54_run32.bind (run row23860Orientation.signs 32 0x63a9a375a543a5327532a54143214260a64063103210a3b9a39621b57385a1b4a07260527532b261b32161b021b0b960ba40a6406540634073857053a243a07260527532b261b251))).map Grid.toRows)
private def box23860_13_gram54_run64 : Option (Grid 12) := box23860_13_gram54_run64Rows.map Grid.ofRows
private theorem box23860_13_gram54_run64_eq : (box23860_13_gram54_run32.bind (run row23860Orientation.signs 32 0x63a9a375a543a5327532a54143214260a64063103210a3b9a39621b57385a1b4a07260527532b261b32161b021b0b960ba40a6406540634073857053a243a07260527532b261b251)) = box23860_13_gram54_run64 := by decide +kernel

private def box23860_13_gram54_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram54_run64.bind (run row23860Orientation.signs 4 0x63a9a375a543a532))).map Grid.toRows)
private def box23860_13_gram54_run96 : Option (Grid 12) := box23860_13_gram54_run96Rows.map Grid.ofRows
private theorem box23860_13_gram54_run96_eq : (box23860_13_gram54_run64.bind (run row23860Orientation.signs 4 0x63a9a375a543a532)) = box23860_13_gram54_run96 := by decide +kernel

private theorem box23860_13_gram54_run : box23860_13_gram53_left.bind (run row23860Orientation.signs 100 0x63a9a375a543a5327532a54143214260a64063103210a3b9a39621b57385a1b4a07260527532b261b32161b021b0b960ba40a6406540634073857053a243a07260527532b261b2514251a641432164b06540b3106310321021b57385a3947053a2437532b261b0614251432161b021b094604260321021b57385a39460527532b261b061432164b021b0946042606540321021b5738560527532b261b061425164b021b06540321021b5738560527532b261b0614351405164b061b0654061b5738554b1b0512130) = box23860_13_gram54_run96 :=
  run_from_eq row23860Orientation.signs 32 68 0x63a9a375a543a5327532a54143214260a64063103210a3b9a39621b57385a1b4a07260527532b261b32161b021b0b960ba40a6406540634073857053a243a07260527532b261b2514251a641432164b06540b3106310321021b57385a3947053a2437532b261b0614251432161b021b094604260321021b57385a39460527532b261b061432164b021b0946042606540321021b5738560527532b261b061425164b021b06540321021b5738560527532b261b0614351405164b061b0654061b5738554b1b0512130 box23860_13_gram54_run0_eq (run_from_eq row23860Orientation.signs 32 36 0x63a9a375a543a5327532a54143214260a64063103210a3b9a39621b57385a1b4a07260527532b261b32161b021b0b960ba40a6406540634073857053a243a07260527532b261b2514251a641432164b06540b3106310321021b57385a3947053a2437532b261b0614251432161b021b094604260321021b57385a39460527532b261b061432164b0 box23860_13_gram54_run32_eq (run_from_eq row23860Orientation.signs 32 4 0x63a9a375a543a5327532a54143214260a64063103210a3b9a39621b57385a1b4a07260527532b261b32161b021b0b960ba40a6406540634073857053a243a07260527532b261b251 box23860_13_gram54_run64_eq (box23860_13_gram54_run96_eq)))

def box23860_13_gram54 : Tree 12 := .close 100 0x63a9a375a543a5327532a54143214260a64063103210a3b9a39621b57385a1b4a07260527532b261b32161b021b0b960ba40a6406540634073857053a243a07260527532b261b2514251a641432164b06540b3106310321021b57385a3947053a2437532b261b0614251432161b021b094604260321021b57385a39460527532b261b061432164b021b0946042606540321021b5738560527532b261b061425164b021b06540321021b5738560527532b261b0614351405164b061b0654061b5738554b1b0512130
private theorem box23860_13_gram54_checked : box23860_13_gram54.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram54_run (by decide +kernel)

private def box23860_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram53_right.bind (run row23860Orientation.signs 15 0xb26121b0b1206120b21021b5b261b06161b021b061b521b5b261b0512130))).map Grid.toRows)
private def box23860_13_gram55_run0 : Option (Grid 12) := box23860_13_gram55_run0Rows.map Grid.ofRows
private theorem box23860_13_gram55_run0_eq : (box23860_13_gram53_right.bind (run row23860Orientation.signs 15 0xb26121b0b1206120b21021b5b261b06161b021b061b521b5b261b0512130)) = box23860_13_gram55_run0 := by decide +kernel

private theorem box23860_13_gram55_run : box23860_13_gram53_right.bind (run row23860Orientation.signs 15 0xb26121b0b1206120b21021b5b261b06161b021b061b521b5b261b0512130) = box23860_13_gram55_run0 :=
  box23860_13_gram55_run0_eq

def box23860_13_gram55 : Tree 12 := .close 15 0xb26121b0b1206120b21021b5b261b06161b021b061b521b5b261b0512130
private theorem box23860_13_gram55_checked : box23860_13_gram55.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram55_run (by decide +kernel)

def box23860_13_gram53 : Tree 12 := .split 8 0x21536052654032107032405121505310 1 11 (125100074796425) box23860_13_gram54 box23860_13_gram55
private theorem box23860_13_gram53_checked : box23860_13_gram53.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box23860_13_gram53_run box23860_13_gram53_left_eq box23860_13_gram53_right_eq box23860_13_gram54_checked box23860_13_gram55_checked

private def box23860_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram52_right.bind (run row23860Orientation.signs 4 0x3210738521505310))).map Grid.toRows)
private def box23860_13_gram56_run0 : Option (Grid 12) := box23860_13_gram56_run0Rows.map Grid.ofRows
private theorem box23860_13_gram56_run0_eq : (box23860_13_gram52_right.bind (run row23860Orientation.signs 4 0x3210738521505310)) = box23860_13_gram56_run0 := by decide +kernel

private theorem box23860_13_gram56_run : box23860_13_gram52_right.bind (run row23860Orientation.signs 4 0x3210738521505310) = box23860_13_gram56_run0 :=
  box23860_13_gram56_run0_eq

private def box23860_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram56_run0 0 0 1 11 (125100074796425) false).map Grid.toRows)
private def box23860_13_gram56_left : Option (Grid 12) := box23860_13_gram56_leftRows.map Grid.ofRows
private theorem box23860_13_gram56_left_eq : splitChild? row23860Orientation.signs box23860_13_gram56_run0 0 0 1 11 (125100074796425) false = box23860_13_gram56_left := by decide +kernel

private def box23860_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram56_run0 0 0 1 11 (125100074796425) true).map Grid.toRows)
private def box23860_13_gram56_right : Option (Grid 12) := box23860_13_gram56_rightRows.map Grid.ofRows
private theorem box23860_13_gram56_right_eq : splitChild? row23860Orientation.signs box23860_13_gram56_run0 0 0 1 11 (125100074796425) true = box23860_13_gram56_right := by decide +kernel

private def box23860_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram56_left.bind (run row23860Orientation.signs 7 0x94b04051a54161b0b96054b1b051))).map Grid.toRows)
private def box23860_13_gram57_run0 : Option (Grid 12) := box23860_13_gram57_run0Rows.map Grid.ofRows
private theorem box23860_13_gram57_run0_eq : (box23860_13_gram56_left.bind (run row23860Orientation.signs 7 0x94b04051a54161b0b96054b1b051)) = box23860_13_gram57_run0 := by decide +kernel

private theorem box23860_13_gram57_run : box23860_13_gram56_left.bind (run row23860Orientation.signs 7 0x94b04051a54161b0b96054b1b051) = box23860_13_gram57_run0 :=
  box23860_13_gram57_run0_eq

private def box23860_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram57_run0 0 0 0 5 (196092823243103) false).map Grid.toRows)
private def box23860_13_gram57_left : Option (Grid 12) := box23860_13_gram57_leftRows.map Grid.ofRows
private theorem box23860_13_gram57_left_eq : splitChild? row23860Orientation.signs box23860_13_gram57_run0 0 0 0 5 (196092823243103) false = box23860_13_gram57_left := by decide +kernel

private def box23860_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram57_run0 0 0 0 5 (196092823243103) true).map Grid.toRows)
private def box23860_13_gram57_right : Option (Grid 12) := box23860_13_gram57_rightRows.map Grid.ofRows
private theorem box23860_13_gram57_right_eq : splitChild? row23860Orientation.signs box23860_13_gram57_run0 0 0 0 5 (196092823243103) true = box23860_13_gram57_right := by decide +kernel

private def box23860_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram57_left.bind (run row23860Orientation.signs 32 0x63a9a375a543a532a6406340a3b9a0b97385a054a543a072ba40a394a243a372a07294b064b0b96032107053a243a372605270324261b35143514251b0514051325021505310))).map Grid.toRows)
private def box23860_13_gram58_run0 : Option (Grid 12) := box23860_13_gram58_run0Rows.map Grid.ofRows
private theorem box23860_13_gram58_run0_eq : (box23860_13_gram57_left.bind (run row23860Orientation.signs 32 0x63a9a375a543a532a6406340a3b9a0b97385a054a543a072ba40a394a243a372a07294b064b0b96032107053a243a372605270324261b35143514251b0514051325021505310)) = box23860_13_gram58_run0 := by decide +kernel

private def box23860_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram58_run0.bind (run row23860Orientation.signs 3 0x63a9a375a543))).map Grid.toRows)
private def box23860_13_gram58_run32 : Option (Grid 12) := box23860_13_gram58_run32Rows.map Grid.ofRows
private theorem box23860_13_gram58_run32_eq : (box23860_13_gram58_run0.bind (run row23860Orientation.signs 3 0x63a9a375a543)) = box23860_13_gram58_run32 := by decide +kernel

private theorem box23860_13_gram58_run : box23860_13_gram57_left.bind (run row23860Orientation.signs 35 0x63a9a375a543a532a6406340a3b9a0b97385a054a543a072ba40a394a243a372a07294b064b0b96032107053a243a372605270324261b35143514251b0514051325021505310) = box23860_13_gram58_run32 :=
  run_from_eq row23860Orientation.signs 32 3 0x63a9a375a543a532a6406340a3b9a0b97385a054a543a072ba40a394a243a372a07294b064b0b96032107053a243a372605270324261b35143514251b0514051325021505310 box23860_13_gram58_run0_eq (box23860_13_gram58_run32_eq)

def box23860_13_gram58 : Tree 12 := .close 35 0x63a9a375a543a532a6406340a3b9a0b97385a054a543a072ba40a394a243a372a07294b064b0b96032107053a243a372605270324261b35143514251b0514051325021505310
private theorem box23860_13_gram58_checked : box23860_13_gram58.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram58_run (by decide +kernel)

private def box23860_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram57_right.bind (run row23860Orientation.signs 32 0x95a895a797a5a8959785a875987597a498b3a5439543a532954194b0b9a094a0b960ba40a340a24091307420a3b9a0b990a4a072ba40a243a072605270323210a39442532153a24394b091b0b960654032107385a39442532153b3514351b051325021505310))).map Grid.toRows)
private def box23860_13_gram59_run0 : Option (Grid 12) := box23860_13_gram59_run0Rows.map Grid.ofRows
private theorem box23860_13_gram59_run0_eq : (box23860_13_gram57_right.bind (run row23860Orientation.signs 32 0x95a895a797a5a8959785a875987597a498b3a5439543a532954194b0b9a094a0b960ba40a340a24091307420a3b9a0b990a4a072ba40a243a072605270323210a39442532153a24394b091b0b960654032107385a39442532153b3514351b051325021505310)) = box23860_13_gram59_run0 := by decide +kernel

private def box23860_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram59_run0.bind (run row23860Orientation.signs 19 0x95a895a797a5a8959785a875987597a498b3a5439543a532954194b0b9a094a0b960ba40a340))).map Grid.toRows)
private def box23860_13_gram59_run32 : Option (Grid 12) := box23860_13_gram59_run32Rows.map Grid.ofRows
private theorem box23860_13_gram59_run32_eq : (box23860_13_gram59_run0.bind (run row23860Orientation.signs 19 0x95a895a797a5a8959785a875987597a498b3a5439543a532954194b0b9a094a0b960ba40a340)) = box23860_13_gram59_run32 := by decide +kernel

private theorem box23860_13_gram59_run : box23860_13_gram57_right.bind (run row23860Orientation.signs 51 0x95a895a797a5a8959785a875987597a498b3a5439543a532954194b0b9a094a0b960ba40a340a24091307420a3b9a0b990a4a072ba40a243a072605270323210a39442532153a24394b091b0b960654032107385a39442532153b3514351b051325021505310) = box23860_13_gram59_run32 :=
  run_from_eq row23860Orientation.signs 32 19 0x95a895a797a5a8959785a875987597a498b3a5439543a532954194b0b9a094a0b960ba40a340a24091307420a3b9a0b990a4a072ba40a243a072605270323210a39442532153a24394b091b0b960654032107385a39442532153b3514351b051325021505310 box23860_13_gram59_run0_eq (box23860_13_gram59_run32_eq)

def box23860_13_gram59 : Tree 12 := .close 51 0x95a895a797a5a8959785a875987597a498b3a5439543a532954194b0b9a094a0b960ba40a340a24091307420a3b9a0b990a4a072ba40a243a072605270323210a39442532153a24394b091b0b960654032107385a39442532153b3514351b051325021505310
private theorem box23860_13_gram59_checked : box23860_13_gram59.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram59_run (by decide +kernel)

def box23860_13_gram57 : Tree 12 := .split 7 0x94b04051a54161b0b96054b1b051 0 5 (196092823243103) box23860_13_gram58 box23860_13_gram59
private theorem box23860_13_gram57_checked : box23860_13_gram57.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box23860_13_gram57_run box23860_13_gram57_left_eq box23860_13_gram57_right_eq box23860_13_gram58_checked box23860_13_gram59_checked

private def box23860_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram56_right.bind (run row23860Orientation.signs 32 0xa1b4a0727032a2b1ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a072a2b1ba40a1b4a0727032a2b1b261ba40321021b5a1b4a072a2b1b261ba4021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba40321021b52153a243a0727032b261321021b542532153a243b2614260321021b5a394ba64425321536052b261a04194b064b06540321021b52153b26143514051b96061b521b5a1b4b25354b1b261b351b251b051))).map Grid.toRows)
private def box23860_13_gram60_run0 : Option (Grid 12) := box23860_13_gram60_run0Rows.map Grid.ofRows
private theorem box23860_13_gram60_run0_eq : (box23860_13_gram56_right.bind (run row23860Orientation.signs 32 0xa1b4a0727032a2b1ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a072a2b1ba40a1b4a0727032a2b1b261ba40321021b5a1b4a072a2b1b261ba4021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba40321021b52153a243a0727032b261321021b542532153a243b2614260321021b5a394ba64425321536052b261a04194b064b06540321021b52153b26143514051b96061b521b5a1b4b25354b1b261b351b251b051)) = box23860_13_gram60_run0 := by decide +kernel

private def box23860_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram60_run0.bind (run row23860Orientation.signs 32 0xa1b4a0727032a2b1ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a072a2b1ba40a1b4a0727032a2b1b261ba40321021b5a1b4a072a2b1b261ba4021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba40321021b52153a243a0727032b261321021b54253))).map Grid.toRows)
private def box23860_13_gram60_run32 : Option (Grid 12) := box23860_13_gram60_run32Rows.map Grid.ofRows
private theorem box23860_13_gram60_run32_eq : (box23860_13_gram60_run0.bind (run row23860Orientation.signs 32 0xa1b4a0727032a2b1ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a072a2b1ba40a1b4a0727032a2b1b261ba40321021b5a1b4a072a2b1b261ba4021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba40321021b52153a243a0727032b261321021b54253)) = box23860_13_gram60_run32 := by decide +kernel

private def box23860_13_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram60_run32.bind (run row23860Orientation.signs 28 0xa1b4a0727032a2b1ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a072a2b1ba40a1b4a0727032a2b1b261ba403210))).map Grid.toRows)
private def box23860_13_gram60_run64 : Option (Grid 12) := box23860_13_gram60_run64Rows.map Grid.ofRows
private theorem box23860_13_gram60_run64_eq : (box23860_13_gram60_run32.bind (run row23860Orientation.signs 28 0xa1b4a0727032a2b1ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a072a2b1ba40a1b4a0727032a2b1b261ba403210)) = box23860_13_gram60_run64 := by decide +kernel

private theorem box23860_13_gram60_run : box23860_13_gram56_right.bind (run row23860Orientation.signs 92 0xa1b4a0727032a2b1ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a072a2b1ba40a1b4a0727032a2b1b261ba40321021b5a1b4a072a2b1b261ba4021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba40321021b52153a243a0727032b261321021b542532153a243b2614260321021b5a394ba64425321536052b261a04194b064b06540321021b52153b26143514051b96061b521b5a1b4b25354b1b261b351b251b051) = box23860_13_gram60_run64 :=
  run_from_eq row23860Orientation.signs 32 60 0xa1b4a0727032a2b1ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a072a2b1ba40a1b4a0727032a2b1b261ba40321021b5a1b4a072a2b1b261ba4021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba40321021b52153a243a0727032b261321021b542532153a243b2614260321021b5a394ba64425321536052b261a04194b064b06540321021b52153b26143514051b96061b521b5a1b4b25354b1b261b351b251b051 box23860_13_gram60_run0_eq (run_from_eq row23860Orientation.signs 32 28 0xa1b4a0727032a2b1ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a072a2b1ba40a1b4a0727032a2b1b261ba40321021b5a1b4a072a2b1b261ba4021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba40321021b52153a243a0727032b261321021b54253 box23860_13_gram60_run32_eq (box23860_13_gram60_run64_eq))

private def box23860_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram60_run64 0 0 0 5 (196092823243103) false).map Grid.toRows)
private def box23860_13_gram60_left : Option (Grid 12) := box23860_13_gram60_leftRows.map Grid.ofRows
private theorem box23860_13_gram60_left_eq : splitChild? row23860Orientation.signs box23860_13_gram60_run64 0 0 0 5 (196092823243103) false = box23860_13_gram60_left := by decide +kernel

private def box23860_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram60_run64 0 0 0 5 (196092823243103) true).map Grid.toRows)
private def box23860_13_gram60_right : Option (Grid 12) := box23860_13_gram60_rightRows.map Grid.ofRows
private theorem box23860_13_gram60_right_eq : splitChild? row23860Orientation.signs box23860_13_gram60_run64 0 0 0 5 (196092823243103) true = box23860_13_gram60_right := by decide +kernel

private def box23860_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram60_left.bind (run row23860Orientation.signs 27 0x409394a090a4a0727032a2b194b0b960ba40321021b5a1b4b253a07260527032a2b1b261b3514351b251b051405132502150ba405310))).map Grid.toRows)
private def box23860_13_gram61_run0 : Option (Grid 12) := box23860_13_gram61_run0Rows.map Grid.ofRows
private theorem box23860_13_gram61_run0_eq : (box23860_13_gram60_left.bind (run row23860Orientation.signs 27 0x409394a090a4a0727032a2b194b0b960ba40321021b5a1b4b253a07260527032a2b1b261b3514351b251b051405132502150ba405310)) = box23860_13_gram61_run0 := by decide +kernel

private theorem box23860_13_gram61_run : box23860_13_gram60_left.bind (run row23860Orientation.signs 27 0x409394a090a4a0727032a2b194b0b960ba40321021b5a1b4b253a07260527032a2b1b261b3514351b251b051405132502150ba405310) = box23860_13_gram61_run0 :=
  box23860_13_gram61_run0_eq

def box23860_13_gram61 : Tree 12 := .close 27 0x409394a090a4a0727032a2b194b0b960ba40321021b5a1b4b253a07260527032a2b1b261b3514351b251b051405132502150ba405310
private theorem box23860_13_gram61_checked : box23860_13_gram61.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram61_run (by decide +kernel)

private def box23860_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram60_right.bind (run row23860Orientation.signs 32 0x43a943a5a354a543a53294b0a2b0b960ba40a540a3403210a3b9a0b9a3942153a07260527032a2b1b960ba4065403210a1b4b2532153a0726052a2b1b3514351b05140512150ba4065405310))).map Grid.toRows)
private def box23860_13_gram62_run0 : Option (Grid 12) := box23860_13_gram62_run0Rows.map Grid.ofRows
private theorem box23860_13_gram62_run0_eq : (box23860_13_gram60_right.bind (run row23860Orientation.signs 32 0x43a943a5a354a543a53294b0a2b0b960ba40a540a3403210a3b9a0b9a3942153a07260527032a2b1b960ba4065403210a1b4b2532153a0726052a2b1b3514351b05140512150ba4065405310)) = box23860_13_gram62_run0 := by decide +kernel

private def box23860_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram62_run0.bind (run row23860Orientation.signs 6 0x43a943a5a354a543a53294b0))).map Grid.toRows)
private def box23860_13_gram62_run32 : Option (Grid 12) := box23860_13_gram62_run32Rows.map Grid.ofRows
private theorem box23860_13_gram62_run32_eq : (box23860_13_gram62_run0.bind (run row23860Orientation.signs 6 0x43a943a5a354a543a53294b0)) = box23860_13_gram62_run32 := by decide +kernel

private theorem box23860_13_gram62_run : box23860_13_gram60_right.bind (run row23860Orientation.signs 38 0x43a943a5a354a543a53294b0a2b0b960ba40a540a3403210a3b9a0b9a3942153a07260527032a2b1b960ba4065403210a1b4b2532153a0726052a2b1b3514351b05140512150ba4065405310) = box23860_13_gram62_run32 :=
  run_from_eq row23860Orientation.signs 32 6 0x43a943a5a354a543a53294b0a2b0b960ba40a540a3403210a3b9a0b9a3942153a07260527032a2b1b960ba4065403210a1b4b2532153a0726052a2b1b3514351b05140512150ba4065405310 box23860_13_gram62_run0_eq (box23860_13_gram62_run32_eq)

def box23860_13_gram62 : Tree 12 := .close 38 0x43a943a5a354a543a53294b0a2b0b960ba40a540a3403210a3b9a0b9a3942153a07260527032a2b1b960ba4065403210a1b4b2532153a0726052a2b1b3514351b05140512150ba4065405310
private theorem box23860_13_gram62_checked : box23860_13_gram62.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram62_run (by decide +kernel)

def box23860_13_gram60 : Tree 12 := .split 92 0xa1b4a0727032a2b1ba40321021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a072a2b1ba40a1b4a0727032a2b1b261ba40321021b5a1b4a072a2b1b261ba4021b5a1b42153a0727032a2b1b261ba40321021b5a1b42153a0727032b261ba40321021b52153a243a0727032b261321021b542532153a243b2614260321021b5a394ba64425321536052b261a04194b064b06540321021b52153b26143514051b96061b521b5a1b4b25354b1b261b351b251b051 0 5 (196092823243103) box23860_13_gram61 box23860_13_gram62
private theorem box23860_13_gram60_checked : box23860_13_gram60.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box23860_13_gram60_run box23860_13_gram60_left_eq box23860_13_gram60_right_eq box23860_13_gram61_checked box23860_13_gram62_checked

def box23860_13_gram56 : Tree 12 := .split 4 0x3210738521505310 1 11 (125100074796425) box23860_13_gram57 box23860_13_gram60
private theorem box23860_13_gram56_checked : box23860_13_gram56.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box23860_13_gram56_run box23860_13_gram56_left_eq box23860_13_gram56_right_eq box23860_13_gram57_checked box23860_13_gram60_checked

def box23860_13_gram52 : Tree 12 := .split 3 0x61b5654054b1 0 5 (185811711999163) box23860_13_gram53 box23860_13_gram56
private theorem box23860_13_gram52_checked : box23860_13_gram52.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box23860_13_gram52_run box23860_13_gram52_left_eq box23860_13_gram52_right_eq box23860_13_gram53_checked box23860_13_gram56_checked

private def box23860_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram51_right.bind (run row23860Orientation.signs 12 0x61b521b5b2614251654061b5435140516540a1b454b143b1))).map Grid.toRows)
private def box23860_13_gram63_run0 : Option (Grid 12) := box23860_13_gram63_run0Rows.map Grid.ofRows
private theorem box23860_13_gram63_run0_eq : (box23860_13_gram51_right.bind (run row23860Orientation.signs 12 0x61b521b5b2614251654061b5435140516540a1b454b143b1)) = box23860_13_gram63_run0 := by decide +kernel

private theorem box23860_13_gram63_run : box23860_13_gram51_right.bind (run row23860Orientation.signs 12 0x61b521b5b2614251654061b5435140516540a1b454b143b1) = box23860_13_gram63_run0 :=
  box23860_13_gram63_run0_eq

private def box23860_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram63_run0 0 0 0 5 (185811711999163) false).map Grid.toRows)
private def box23860_13_gram63_left : Option (Grid 12) := box23860_13_gram63_leftRows.map Grid.ofRows
private theorem box23860_13_gram63_left_eq : splitChild? row23860Orientation.signs box23860_13_gram63_run0 0 0 0 5 (185811711999163) false = box23860_13_gram63_left := by decide +kernel

private def box23860_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram63_run0 0 0 0 5 (185811711999163) true).map Grid.toRows)
private def box23860_13_gram63_right : Option (Grid 12) := box23860_13_gram63_rightRows.map Grid.ofRows
private theorem box23860_13_gram63_right_eq : splitChild? row23860Orientation.signs box23860_13_gram63_run0 0 0 0 5 (185811711999163) true = box23860_13_gram63_right := by decide +kernel

private def box23860_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram63_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310))).map Grid.toRows)
private def box23860_13_gram64_run0 : Option (Grid 12) := box23860_13_gram64_run0Rows.map Grid.ofRows
private theorem box23860_13_gram64_run0_eq : (box23860_13_gram63_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310)) = box23860_13_gram64_run0 := by decide +kernel

private theorem box23860_13_gram64_run : box23860_13_gram63_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310) = box23860_13_gram64_run0 :=
  box23860_13_gram64_run0_eq

def box23860_13_gram64 : Tree 12 := .close 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310
private theorem box23860_13_gram64_checked : box23860_13_gram64.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram64_run (by decide +kernel)

private def box23860_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram63_right.bind (run row23860Orientation.signs 32 0x21b52153a243a372b261423143214260321061b521b52153a24365b2a3726052b261423143214260321021b52153b261321061b521b5215365b2b261321021b52153b261a041321021b57385b2532153b261b351405153103210))).map Grid.toRows)
private def box23860_13_gram65_run0 : Option (Grid 12) := box23860_13_gram65_run0Rows.map Grid.ofRows
private theorem box23860_13_gram65_run0_eq : (box23860_13_gram63_right.bind (run row23860Orientation.signs 32 0x21b52153a243a372b261423143214260321061b521b52153a24365b2a3726052b261423143214260321021b52153b261321061b521b5215365b2b261321021b52153b261a041321021b57385b2532153b261b351405153103210)) = box23860_13_gram65_run0 := by decide +kernel

private def box23860_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram65_run0.bind (run row23860Orientation.signs 13 0x21b52153a243a372b261423143214260321061b521b52153a243))).map Grid.toRows)
private def box23860_13_gram65_run32 : Option (Grid 12) := box23860_13_gram65_run32Rows.map Grid.ofRows
private theorem box23860_13_gram65_run32_eq : (box23860_13_gram65_run0.bind (run row23860Orientation.signs 13 0x21b52153a243a372b261423143214260321061b521b52153a243)) = box23860_13_gram65_run32 := by decide +kernel

private theorem box23860_13_gram65_run : box23860_13_gram63_right.bind (run row23860Orientation.signs 45 0x21b52153a243a372b261423143214260321061b521b52153a24365b2a3726052b261423143214260321021b52153b261321061b521b5215365b2b261321021b52153b261a041321021b57385b2532153b261b351405153103210) = box23860_13_gram65_run32 :=
  run_from_eq row23860Orientation.signs 32 13 0x21b52153a243a372b261423143214260321061b521b52153a24365b2a3726052b261423143214260321021b52153b261321061b521b5215365b2b261321021b52153b261a041321021b57385b2532153b261b351405153103210 box23860_13_gram65_run0_eq (box23860_13_gram65_run32_eq)

private def box23860_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram65_run32 0 0 1 11 (148321177565173) false).map Grid.toRows)
private def box23860_13_gram65_left : Option (Grid 12) := box23860_13_gram65_leftRows.map Grid.ofRows
private theorem box23860_13_gram65_left_eq : splitChild? row23860Orientation.signs box23860_13_gram65_run32 0 0 1 11 (148321177565173) false = box23860_13_gram65_left := by decide +kernel

private def box23860_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram65_run32 0 0 1 11 (148321177565173) true).map Grid.toRows)
private def box23860_13_gram65_right : Option (Grid 12) := box23860_13_gram65_rightRows.map Grid.ofRows
private theorem box23860_13_gram65_right_eq : splitChild? row23860Orientation.signs box23860_13_gram65_run32 0 0 1 11 (148321177565173) true = box23860_13_gram65_right := by decide +kernel

private def box23860_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram65_left.bind (run row23860Orientation.signs 32 0x94a0943043a990a490b3a072a342a2b14231b321432194b0b9604260ba40321021b590b3b2532153a172a072b352604271327032a2b1b261a0414231b32121b04260ba40321021b571b4ba64b253a0727032b2614351405164b0b960b7207420321061b521b54253a243a372b732703254b142b1b261b351b05143213210))).map Grid.toRows)
private def box23860_13_gram66_run0 : Option (Grid 12) := box23860_13_gram66_run0Rows.map Grid.ofRows
private theorem box23860_13_gram66_run0_eq : (box23860_13_gram65_left.bind (run row23860Orientation.signs 32 0x94a0943043a990a490b3a072a342a2b14231b321432194b0b9604260ba40321021b590b3b2532153a172a072b352604271327032a2b1b261a0414231b32121b04260ba40321021b571b4ba64b253a0727032b2614351405164b0b960b7207420321061b521b54253a243a372b732703254b142b1b261b351b05143213210)) = box23860_13_gram66_run0 := by decide +kernel

private def box23860_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram66_run0.bind (run row23860Orientation.signs 31 0x94a0943043a990a490b3a072a342a2b14231b321432194b0b9604260ba40321021b590b3b2532153a172a072b352604271327032a2b1b261a0414231b321))).map Grid.toRows)
private def box23860_13_gram66_run32 : Option (Grid 12) := box23860_13_gram66_run32Rows.map Grid.ofRows
private theorem box23860_13_gram66_run32_eq : (box23860_13_gram66_run0.bind (run row23860Orientation.signs 31 0x94a0943043a990a490b3a072a342a2b14231b321432194b0b9604260ba40321021b590b3b2532153a172a072b352604271327032a2b1b261a0414231b321)) = box23860_13_gram66_run32 := by decide +kernel

private theorem box23860_13_gram66_run : box23860_13_gram65_left.bind (run row23860Orientation.signs 63 0x94a0943043a990a490b3a072a342a2b14231b321432194b0b9604260ba40321021b590b3b2532153a172a072b352604271327032a2b1b261a0414231b32121b04260ba40321021b571b4ba64b253a0727032b2614351405164b0b960b7207420321061b521b54253a243a372b732703254b142b1b261b351b05143213210) = box23860_13_gram66_run32 :=
  run_from_eq row23860Orientation.signs 32 31 0x94a0943043a990a490b3a072a342a2b14231b321432194b0b9604260ba40321021b590b3b2532153a172a072b352604271327032a2b1b261a0414231b32121b04260ba40321021b571b4ba64b253a0727032b2614351405164b0b960b7207420321061b521b54253a243a372b732703254b142b1b261b351b05143213210 box23860_13_gram66_run0_eq (box23860_13_gram66_run32_eq)

def box23860_13_gram66 : Tree 12 := .close 63 0x94a0943043a990a490b3a072a342a2b14231b321432194b0b9604260ba40321021b590b3b2532153a172a072b352604271327032a2b1b261a0414231b32121b04260ba40321021b571b4ba64b253a0727032b2614351405164b0b960b7207420321061b521b54253a243a372b732703254b142b1b261b351b05143213210
private theorem box23860_13_gram66_checked : box23860_13_gram66.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram65_left = true :=
  Tree.checkToFrom_close_eq box23860_13_gram66_run (by decide +kernel)

private def box23860_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram65_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051))).map Grid.toRows)
private def box23860_13_gram67_run0 : Option (Grid 12) := box23860_13_gram67_run0Rows.map Grid.ofRows
private theorem box23860_13_gram67_run0_eq : (box23860_13_gram65_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051)) = box23860_13_gram67_run0 := by decide +kernel

private theorem box23860_13_gram67_run : box23860_13_gram65_right.bind (run row23860Orientation.signs 11 0xb532b2613251b32121b0612021b5b253b261b351b051) = box23860_13_gram67_run0 :=
  box23860_13_gram67_run0_eq

def box23860_13_gram67 : Tree 12 := .close 11 0xb532b2613251b32121b0612021b5b253b261b351b051
private theorem box23860_13_gram67_checked : box23860_13_gram67.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram67_run (by decide +kernel)

def box23860_13_gram65 : Tree 12 := .split 45 0x21b52153a243a372b261423143214260321061b521b52153a24365b2a3726052b261423143214260321021b52153b261321061b521b5215365b2b261321021b52153b261a041321021b57385b2532153b261b351405153103210 1 11 (148321177565173) box23860_13_gram66 box23860_13_gram67
private theorem box23860_13_gram65_checked : box23860_13_gram65.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram63_right = true :=
  Tree.checkToFrom_split_eq box23860_13_gram65_run box23860_13_gram65_left_eq box23860_13_gram65_right_eq box23860_13_gram66_checked box23860_13_gram67_checked

def box23860_13_gram63 : Tree 12 := .split 12 0x61b521b5b2614251654061b5435140516540a1b454b143b1 0 5 (185811711999163) box23860_13_gram64 box23860_13_gram65
private theorem box23860_13_gram63_checked : box23860_13_gram63.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram51_right = true :=
  Tree.checkToFrom_split_eq box23860_13_gram63_run box23860_13_gram63_left_eq box23860_13_gram63_right_eq box23860_13_gram64_checked box23860_13_gram65_checked

def box23860_13_gram51 : Tree 12 := .split 0 0x0 1 11 (136710626180799) box23860_13_gram52 box23860_13_gram63
private theorem box23860_13_gram51_checked : box23860_13_gram51.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram49_right = true :=
  Tree.checkToFrom_split_eq box23860_13_gram51_run box23860_13_gram51_left_eq box23860_13_gram51_right_eq box23860_13_gram52_checked box23860_13_gram63_checked

def box23860_13_gram49 : Tree 12 := .split 1 0x54b1 0 5 (165249489511284) box23860_13_gram50 box23860_13_gram51
private theorem box23860_13_gram49_checked : box23860_13_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box23860_13_gram49_run box23860_13_gram49_left_eq box23860_13_gram49_right_eq box23860_13_gram50_checked box23860_13_gram51_checked

private def box23860_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram48_right.bind (run row23860Orientation.signs 27 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b32121b5b265b25365b2b32121b0321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_13_gram68_run0 : Option (Grid 12) := box23860_13_gram68_run0Rows.map Grid.ofRows
private theorem box23860_13_gram68_run0_eq : (box23860_13_gram48_right.bind (run row23860Orientation.signs 27 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b32121b5b265b25365b2b32121b0321021b5b26565b2b062b253b351b051)) = box23860_13_gram68_run0 := by decide +kernel

private theorem box23860_13_gram68_run : box23860_13_gram48_right.bind (run row23860Orientation.signs 27 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b32121b5b265b25365b2b32121b0321021b5b26565b2b062b253b351b051) = box23860_13_gram68_run0 :=
  box23860_13_gram68_run0_eq

def box23860_13_gram68 : Tree 12 := .close 27 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b32121b5b265b25365b2b32121b0321021b5b26565b2b062b253b351b051
private theorem box23860_13_gram68_checked : box23860_13_gram68.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box23860_13_gram68_run (by decide +kernel)

def box23860_13_gram48 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (159931728949547) box23860_13_gram49 box23860_13_gram68
theorem box23860_13_gram48_checked : box23860_13_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_13_gram48_run box23860_13_gram48_left_eq box23860_13_gram48_right_eq box23860_13_gram49_checked box23860_13_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
