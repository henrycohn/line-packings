module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box14.Bounds

/-! # Gram checks for row 23860 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23860_14_gram50_run0 : Option (Grid 12) := box23860_14_gram50_run0Rows.map Grid.ofRows
private theorem box23860_14_gram50_run0_eq : (box23860_14_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23860_14_gram50_run0 := by decide +kernel

private theorem box23860_14_gram50_run : box23860_14_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23860_14_gram50_run0 :=
  box23860_14_gram50_run0_eq

private def box23860_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram50_run0 0 0 1 11 (160205639698576) false).map Grid.toRows)
private def box23860_14_gram50_left : Option (Grid 12) := box23860_14_gram50_leftRows.map Grid.ofRows
private theorem box23860_14_gram50_left_eq : splitChild? row23860Orientation.signs box23860_14_gram50_run0 0 0 1 11 (160205639698576) false = box23860_14_gram50_left := by decide +kernel

private def box23860_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram50_run0 0 0 1 11 (160205639698576) true).map Grid.toRows)
private def box23860_14_gram50_right : Option (Grid 12) := box23860_14_gram50_rightRows.map Grid.ofRows
private theorem box23860_14_gram50_right_eq : splitChild? row23860Orientation.signs box23860_14_gram50_run0 0 0 1 11 (160205639698576) true = box23860_14_gram50_right := by decide +kernel

private theorem box23860_14_gram51_run : box23860_14_gram50_left.bind (run row23860Orientation.signs 0 0x0) = box23860_14_gram50_left :=
  run_from_zero row23860Orientation.signs 0 box23860_14_gram50_left

private def box23860_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram50_left 0 0 0 5 (165456212858516) false).map Grid.toRows)
private def box23860_14_gram51_left : Option (Grid 12) := box23860_14_gram51_leftRows.map Grid.ofRows
private theorem box23860_14_gram51_left_eq : splitChild? row23860Orientation.signs box23860_14_gram50_left 0 0 0 5 (165456212858516) false = box23860_14_gram51_left := by decide +kernel

private def box23860_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram50_left 0 0 0 5 (165456212858516) true).map Grid.toRows)
private def box23860_14_gram51_right : Option (Grid 12) := box23860_14_gram51_rightRows.map Grid.ofRows
private theorem box23860_14_gram51_right_eq : splitChild? row23860Orientation.signs box23860_14_gram50_left 0 0 0 5 (165456212858516) true = box23860_14_gram51_right := by decide +kernel

private def box23860_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram51_left.bind (run row23860Orientation.signs 25 0xb152b261b251b1602150612021b5b052b261b2515021b16021502130612032106052b0515021215065402130321050212150))).map Grid.toRows)
private def box23860_14_gram52_run0 : Option (Grid 12) := box23860_14_gram52_run0Rows.map Grid.ofRows
private theorem box23860_14_gram52_run0_eq : (box23860_14_gram51_left.bind (run row23860Orientation.signs 25 0xb152b261b251b1602150612021b5b052b261b2515021b16021502130612032106052b0515021215065402130321050212150)) = box23860_14_gram52_run0 := by decide +kernel

private theorem box23860_14_gram52_run : box23860_14_gram51_left.bind (run row23860Orientation.signs 25 0xb152b261b251b1602150612021b5b052b261b2515021b16021502130612032106052b0515021215065402130321050212150) = box23860_14_gram52_run0 :=
  box23860_14_gram52_run0_eq

def box23860_14_gram52 : Tree 12 := .close 25 0xb152b261b251b1602150612021b5b052b261b2515021b16021502130612032106052b0515021215065402130321050212150
private theorem box23860_14_gram52_checked : box23860_14_gram52.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram52_run (by decide +kernel)

private theorem box23860_14_gram53_run : box23860_14_gram51_right.bind (run row23860Orientation.signs 0 0x0) = box23860_14_gram51_right :=
  run_from_zero row23860Orientation.signs 0 box23860_14_gram51_right

private def box23860_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram51_right 0 0 1 11 (137029133327610) false).map Grid.toRows)
private def box23860_14_gram53_left : Option (Grid 12) := box23860_14_gram53_leftRows.map Grid.ofRows
private theorem box23860_14_gram53_left_eq : splitChild? row23860Orientation.signs box23860_14_gram51_right 0 0 1 11 (137029133327610) false = box23860_14_gram53_left := by decide +kernel

private def box23860_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram51_right 0 0 1 11 (137029133327610) true).map Grid.toRows)
private def box23860_14_gram53_right : Option (Grid 12) := box23860_14_gram53_rightRows.map Grid.ofRows
private theorem box23860_14_gram53_right_eq : splitChild? row23860Orientation.signs box23860_14_gram51_right 0 0 1 11 (137029133327610) true = box23860_14_gram53_right := by decide +kernel

private def box23860_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram53_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
private def box23860_14_gram54_run0 : Option (Grid 12) := box23860_14_gram54_run0Rows.map Grid.ofRows
private theorem box23860_14_gram54_run0_eq : (box23860_14_gram53_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_14_gram54_run0 := by decide +kernel

private theorem box23860_14_gram54_run : box23860_14_gram53_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_14_gram54_run0 :=
  box23860_14_gram54_run0_eq

private def box23860_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram54_run0 0 0 0 5 (186007432649512) false).map Grid.toRows)
private def box23860_14_gram54_left : Option (Grid 12) := box23860_14_gram54_leftRows.map Grid.ofRows
private theorem box23860_14_gram54_left_eq : splitChild? row23860Orientation.signs box23860_14_gram54_run0 0 0 0 5 (186007432649512) false = box23860_14_gram54_left := by decide +kernel

private def box23860_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram54_run0 0 0 0 5 (186007432649512) true).map Grid.toRows)
private def box23860_14_gram54_right : Option (Grid 12) := box23860_14_gram54_rightRows.map Grid.ofRows
private theorem box23860_14_gram54_right_eq : splitChild? row23860Orientation.signs box23860_14_gram54_run0 0 0 0 5 (186007432649512) true = box23860_14_gram54_right := by decide +kernel

private def box23860_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram54_left.bind (run row23860Orientation.signs 32 0x7385215375322130321073852153213032102153605275326540213032107385215360527532654021303210738521536052753264b0654021303210738560527032b051405121505310))).map Grid.toRows)
private def box23860_14_gram55_run0 : Option (Grid 12) := box23860_14_gram55_run0Rows.map Grid.ofRows
private theorem box23860_14_gram55_run0_eq : (box23860_14_gram54_left.bind (run row23860Orientation.signs 32 0x7385215375322130321073852153213032102153605275326540213032107385215360527532654021303210738521536052753264b0654021303210738560527032b051405121505310)) = box23860_14_gram55_run0 := by decide +kernel

private def box23860_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram55_run0.bind (run row23860Orientation.signs 5 0x73852153753221303210))).map Grid.toRows)
private def box23860_14_gram55_run32 : Option (Grid 12) := box23860_14_gram55_run32Rows.map Grid.ofRows
private theorem box23860_14_gram55_run32_eq : (box23860_14_gram55_run0.bind (run row23860Orientation.signs 5 0x73852153753221303210)) = box23860_14_gram55_run32 := by decide +kernel

private theorem box23860_14_gram55_run : box23860_14_gram54_left.bind (run row23860Orientation.signs 37 0x7385215375322130321073852153213032102153605275326540213032107385215360527532654021303210738521536052753264b0654021303210738560527032b051405121505310) = box23860_14_gram55_run32 :=
  run_from_eq row23860Orientation.signs 32 5 0x7385215375322130321073852153213032102153605275326540213032107385215360527532654021303210738521536052753264b0654021303210738560527032b051405121505310 box23860_14_gram55_run0_eq (box23860_14_gram55_run32_eq)

private def box23860_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram55_run32 0 0 1 11 (125440880142127) false).map Grid.toRows)
private def box23860_14_gram55_left : Option (Grid 12) := box23860_14_gram55_leftRows.map Grid.ofRows
private theorem box23860_14_gram55_left_eq : splitChild? row23860Orientation.signs box23860_14_gram55_run32 0 0 1 11 (125440880142127) false = box23860_14_gram55_left := by decide +kernel

private def box23860_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram55_run32 0 0 1 11 (125440880142127) true).map Grid.toRows)
private def box23860_14_gram55_right : Option (Grid 12) := box23860_14_gram55_rightRows.map Grid.ofRows
private theorem box23860_14_gram55_right_eq : splitChild? row23860Orientation.signs box23860_14_gram55_run32 0 0 1 11 (125440880142127) true = box23860_14_gram55_right := by decide +kernel

private def box23860_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram55_left.bind (run row23860Orientation.signs 32 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40b3103210a39621b57385a375a1b47053a543a243a07260527532b261b061b2514251a541432121b04260ba40a640654063103210a39621b57385a1b4a243a07260527532b261b0614251a641432164b061b021b04260ba40a640654063406310321021b57385a1b4a394a243a07260527532b261b0614251432164b061b021b0946042606540321021b57385a3947053a24360527532b261b0614251432164b021b0946042606540321021b57385a39460527532b261b061432164b021b0946042606540321021b5738560527532b261b06164b021b06540321021b5738560527532b261b06143514251405164b061b0654061b57385753254b1b05121303210))).map Grid.toRows)
private def box23860_14_gram56_run0 : Option (Grid 12) := box23860_14_gram56_run0Rows.map Grid.ofRows
private theorem box23860_14_gram56_run0_eq : (box23860_14_gram55_left.bind (run row23860Orientation.signs 32 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40b3103210a39621b57385a375a1b47053a543a243a07260527532b261b061b2514251a541432121b04260ba40a640654063103210a39621b57385a1b4a243a07260527532b261b0614251a641432164b061b021b04260ba40a640654063406310321021b57385a1b4a394a243a07260527532b261b0614251432164b061b021b0946042606540321021b57385a3947053a24360527532b261b0614251432164b021b0946042606540321021b57385a39460527532b261b061432164b021b0946042606540321021b5738560527532b261b06164b021b06540321021b5738560527532b261b06143514251405164b061b0654061b57385753254b1b05121303210)) = box23860_14_gram56_run0 := by decide +kernel

private def box23860_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram56_run0.bind (run row23860Orientation.signs 32 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40b3103210a39621b57385a375a1b47053a543a243a07260527532b261b061b2514251a541432121b04260ba40a640654063103210a39621b57385a1b4a243a07260527532b261b0614251a641432164b061b021b04260ba40a640654063406310321021b57385a1b4a394a243a07260527532b261b0614251432164b061b021b0946042606540321021b57385a3947053a24360527532b261b0614251432164b021b0946042606540321021b57385a39460527532b261b061432164b021b09460))).map Grid.toRows)
private def box23860_14_gram56_run32 : Option (Grid 12) := box23860_14_gram56_run32Rows.map Grid.ofRows
private theorem box23860_14_gram56_run32_eq : (box23860_14_gram56_run0.bind (run row23860Orientation.signs 32 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40b3103210a39621b57385a375a1b47053a543a243a07260527532b261b061b2514251a541432121b04260ba40a640654063103210a39621b57385a1b4a243a07260527532b261b0614251a641432164b061b021b04260ba40a640654063406310321021b57385a1b4a394a243a07260527532b261b0614251432164b061b021b0946042606540321021b57385a3947053a24360527532b261b0614251432164b021b0946042606540321021b57385a39460527532b261b061432164b021b09460)) = box23860_14_gram56_run32 := by decide +kernel

private def box23860_14_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram56_run32.bind (run row23860Orientation.signs 32 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40b3103210a39621b57385a375a1b47053a543a243a07260527532b261b061b2514251a541432121b04260ba40a640654063103210a39621b57385a1b4a243a07260527532b261b0614251a641432164b061b021b04260ba40a640654063406310321021b57385a1b4a394a243a07260527532b261b0614251432164b061b021b0))).map Grid.toRows)
private def box23860_14_gram56_run64 : Option (Grid 12) := box23860_14_gram56_run64Rows.map Grid.ofRows
private theorem box23860_14_gram56_run64_eq : (box23860_14_gram56_run32.bind (run row23860Orientation.signs 32 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40b3103210a39621b57385a375a1b47053a543a243a07260527532b261b061b2514251a541432121b04260ba40a640654063103210a39621b57385a1b4a243a07260527532b261b0614251a641432164b061b021b04260ba40a640654063406310321021b57385a1b4a394a243a07260527532b261b0614251432164b061b021b0)) = box23860_14_gram56_run64 := by decide +kernel

private def box23860_14_gram56_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram56_run64.bind (run row23860Orientation.signs 32 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40b3103210a39621b57385a375a1b47053a543a243a07260527532b261b061b2514251a541432121b04260ba40a640654063103210a39621b57385a1b4a243a072))).map Grid.toRows)
private def box23860_14_gram56_run96 : Option (Grid 12) := box23860_14_gram56_run96Rows.map Grid.ofRows
private theorem box23860_14_gram56_run96_eq : (box23860_14_gram56_run64.bind (run row23860Orientation.signs 32 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40b3103210a39621b57385a375a1b47053a543a243a07260527532b261b061b2514251a541432121b04260ba40a640654063103210a39621b57385a1b4a243a072)) = box23860_14_gram56_run96 := by decide +kernel

private def box23860_14_gram56_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram56_run96.bind (run row23860Orientation.signs 28 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40))).map Grid.toRows)
private def box23860_14_gram56_run128 : Option (Grid 12) := box23860_14_gram56_run128Rows.map Grid.ofRows
private theorem box23860_14_gram56_run128_eq : (box23860_14_gram56_run96.bind (run row23860Orientation.signs 28 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40)) = box23860_14_gram56_run128 := by decide +kernel

private theorem box23860_14_gram56_run : box23860_14_gram55_left.bind (run row23860Orientation.signs 156 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40b3103210a39621b57385a375a1b47053a543a243a07260527532b261b061b2514251a541432121b04260ba40a640654063103210a39621b57385a1b4a243a07260527532b261b0614251a641432164b061b021b04260ba40a640654063406310321021b57385a1b4a394a243a07260527532b261b0614251432164b061b021b0946042606540321021b57385a3947053a24360527532b261b0614251432164b021b0946042606540321021b57385a39460527532b261b061432164b021b0946042606540321021b5738560527532b261b06164b021b06540321021b5738560527532b261b06143514251405164b061b0654061b57385753254b1b05121303210) = box23860_14_gram56_run128 :=
  run_from_eq row23860Orientation.signs 32 124 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40b3103210a39621b57385a375a1b47053a543a243a07260527532b261b061b2514251a541432121b04260ba40a640654063103210a39621b57385a1b4a243a07260527532b261b0614251a641432164b061b021b04260ba40a640654063406310321021b57385a1b4a394a243a07260527532b261b0614251432164b061b021b0946042606540321021b57385a3947053a24360527532b261b0614251432164b021b0946042606540321021b57385a39460527532b261b061432164b021b0946042606540321021b5738560527532b261b06164b021b06540321021b5738560527532b261b06143514251405164b061b0654061b57385753254b1b05121303210 box23860_14_gram56_run0_eq (run_from_eq row23860Orientation.signs 32 92 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40b3103210a39621b57385a375a1b47053a543a243a07260527532b261b061b2514251a541432121b04260ba40a640654063103210a39621b57385a1b4a243a07260527532b261b0614251a641432164b061b021b04260ba40a640654063406310321021b57385a1b4a394a243a07260527532b261b0614251432164b061b021b0946042606540321021b57385a3947053a24360527532b261b0614251432164b021b0946042606540321021b57385a39460527532b261b061432164b021b09460 box23860_14_gram56_run32_eq (run_from_eq row23860Orientation.signs 32 60 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40b3103210a39621b57385a375a1b47053a543a243a07260527532b261b061b2514251a541432121b04260ba40a640654063103210a39621b57385a1b4a243a07260527532b261b0614251a641432164b061b021b04260ba40a640654063406310321021b57385a1b4a394a243a07260527532b261b0614251432164b061b021b0 box23860_14_gram56_run64_eq (run_from_eq row23860Orientation.signs 32 28 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40b3103210a39621b57385a375a1b47053a543a243a07260527532b261b061b2514251a541432121b04260ba40a640654063103210a39621b57385a1b4a243a072 box23860_14_gram56_run96_eq (box23860_14_gram56_run128_eq))))

def box23860_14_gram56 : Tree 12 := .close 156 0x613063a9a375a5436052a532753243214260a64065403210a3b921b57385a375a543a243a0727532b261a541b321432164b021b0b960ba40b3103210a39621b57385a375a1b47053a543a243a07260527532b261b061b2514251a541432121b04260ba40a640654063103210a39621b57385a1b4a243a07260527532b261b0614251a641432164b061b021b04260ba40a640654063406310321021b57385a1b4a394a243a07260527532b261b0614251432164b061b021b0946042606540321021b57385a3947053a24360527532b261b0614251432164b021b0946042606540321021b57385a39460527532b261b061432164b021b0946042606540321021b5738560527532b261b06164b021b06540321021b5738560527532b261b06143514251405164b061b0654061b57385753254b1b05121303210
private theorem box23860_14_gram56_checked : box23860_14_gram56.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram56_run (by decide +kernel)

private def box23860_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram55_right.bind (run row23860Orientation.signs 11 0xb26121b06120b21021b5b26121b061b521b5b261b051))).map Grid.toRows)
private def box23860_14_gram57_run0 : Option (Grid 12) := box23860_14_gram57_run0Rows.map Grid.ofRows
private theorem box23860_14_gram57_run0_eq : (box23860_14_gram55_right.bind (run row23860Orientation.signs 11 0xb26121b06120b21021b5b26121b061b521b5b261b051)) = box23860_14_gram57_run0 := by decide +kernel

private theorem box23860_14_gram57_run : box23860_14_gram55_right.bind (run row23860Orientation.signs 11 0xb26121b06120b21021b5b26121b061b521b5b261b051) = box23860_14_gram57_run0 :=
  box23860_14_gram57_run0_eq

def box23860_14_gram57 : Tree 12 := .close 11 0xb26121b06120b21021b5b26121b061b521b5b261b051
private theorem box23860_14_gram57_checked : box23860_14_gram57.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram57_run (by decide +kernel)

def box23860_14_gram55 : Tree 12 := .split 37 0x7385215375322130321073852153213032102153605275326540213032107385215360527532654021303210738521536052753264b0654021303210738560527032b051405121505310 1 11 (125440880142127) box23860_14_gram56 box23860_14_gram57
private theorem box23860_14_gram55_checked : box23860_14_gram55.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box23860_14_gram55_run box23860_14_gram55_left_eq box23860_14_gram55_right_eq box23860_14_gram56_checked box23860_14_gram57_checked

private def box23860_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram54_right.bind (run row23860Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23860_14_gram58_run0 : Option (Grid 12) := box23860_14_gram58_run0Rows.map Grid.ofRows
private theorem box23860_14_gram58_run0_eq : (box23860_14_gram54_right.bind (run row23860Orientation.signs 2 0x73855310)) = box23860_14_gram58_run0 := by decide +kernel

private theorem box23860_14_gram58_run : box23860_14_gram54_right.bind (run row23860Orientation.signs 2 0x73855310) = box23860_14_gram58_run0 :=
  box23860_14_gram58_run0_eq

private def box23860_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram58_run0 0 0 1 11 (125440880142127) false).map Grid.toRows)
private def box23860_14_gram58_left : Option (Grid 12) := box23860_14_gram58_leftRows.map Grid.ofRows
private theorem box23860_14_gram58_left_eq : splitChild? row23860Orientation.signs box23860_14_gram58_run0 0 0 1 11 (125440880142127) false = box23860_14_gram58_left := by decide +kernel

private def box23860_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram58_run0 0 0 1 11 (125440880142127) true).map Grid.toRows)
private def box23860_14_gram58_right : Option (Grid 12) := box23860_14_gram58_rightRows.map Grid.ofRows
private theorem box23860_14_gram58_right_eq : splitChild? row23860Orientation.signs box23860_14_gram58_run0 0 0 1 11 (125440880142127) true = box23860_14_gram58_right := by decide +kernel

private def box23860_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram58_left.bind (run row23860Orientation.signs 2 0x405154b1))).map Grid.toRows)
private def box23860_14_gram59_run0 : Option (Grid 12) := box23860_14_gram59_run0Rows.map Grid.ofRows
private theorem box23860_14_gram59_run0_eq : (box23860_14_gram58_left.bind (run row23860Orientation.signs 2 0x405154b1)) = box23860_14_gram59_run0 := by decide +kernel

private theorem box23860_14_gram59_run : box23860_14_gram58_left.bind (run row23860Orientation.signs 2 0x405154b1) = box23860_14_gram59_run0 :=
  box23860_14_gram59_run0_eq

private def box23860_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram59_run0 0 0 0 5 (196283042545010) false).map Grid.toRows)
private def box23860_14_gram59_left : Option (Grid 12) := box23860_14_gram59_leftRows.map Grid.ofRows
private theorem box23860_14_gram59_left_eq : splitChild? row23860Orientation.signs box23860_14_gram59_run0 0 0 0 5 (196283042545010) false = box23860_14_gram59_left := by decide +kernel

private def box23860_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram59_run0 0 0 0 5 (196283042545010) true).map Grid.toRows)
private def box23860_14_gram59_right : Option (Grid 12) := box23860_14_gram59_rightRows.map Grid.ofRows
private theorem box23860_14_gram59_right_eq : splitChild? row23860Orientation.signs box23860_14_gram59_run0 0 0 0 5 (196283042545010) true = box23860_14_gram59_right := by decide +kernel

private def box23860_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram59_left.bind (run row23860Orientation.signs 32 0x94a0943043a9a37590a4a543a072a532a3b9a543a243ba40a394ba644253a07294b064b0b960321073857053a243a37260527032b35143514251b0514051325021505310))).map Grid.toRows)
private def box23860_14_gram60_run0 : Option (Grid 12) := box23860_14_gram60_run0Rows.map Grid.ofRows
private theorem box23860_14_gram60_run0_eq : (box23860_14_gram59_left.bind (run row23860Orientation.signs 32 0x94a0943043a9a37590a4a543a072a532a3b9a543a243ba40a394ba644253a07294b064b0b960321073857053a243a37260527032b35143514251b0514051325021505310)) = box23860_14_gram60_run0 := by decide +kernel

private def box23860_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram60_run0.bind (run row23860Orientation.signs 2 0x94a09430))).map Grid.toRows)
private def box23860_14_gram60_run32 : Option (Grid 12) := box23860_14_gram60_run32Rows.map Grid.ofRows
private theorem box23860_14_gram60_run32_eq : (box23860_14_gram60_run0.bind (run row23860Orientation.signs 2 0x94a09430)) = box23860_14_gram60_run32 := by decide +kernel

private theorem box23860_14_gram60_run : box23860_14_gram59_left.bind (run row23860Orientation.signs 34 0x94a0943043a9a37590a4a543a072a532a3b9a543a243ba40a394ba644253a07294b064b0b960321073857053a243a37260527032b35143514251b0514051325021505310) = box23860_14_gram60_run32 :=
  run_from_eq row23860Orientation.signs 32 2 0x94a0943043a9a37590a4a543a072a532a3b9a543a243ba40a394ba644253a07294b064b0b960321073857053a243a37260527032b35143514251b0514051325021505310 box23860_14_gram60_run0_eq (box23860_14_gram60_run32_eq)

def box23860_14_gram60 : Tree 12 := .close 34 0x94a0943043a9a37590a4a543a072a532a3b9a543a243ba40a394ba644253a07294b064b0b960321073857053a243a37260527032b35143514251b0514051325021505310
private theorem box23860_14_gram60_checked : box23860_14_gram60.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram60_run (by decide +kernel)

private def box23860_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram59_right.bind (run row23860Orientation.signs 32 0x63a9a3b8a875a543a532ba40a640a5406340a3b9a0b9a072ba40a243a0727032a394ba64a243a37294b064b0b9603210738542532153b3514351b051325021505310))).map Grid.toRows)
private def box23860_14_gram61_run0 : Option (Grid 12) := box23860_14_gram61_run0Rows.map Grid.ofRows
private theorem box23860_14_gram61_run0_eq : (box23860_14_gram59_right.bind (run row23860Orientation.signs 32 0x63a9a3b8a875a543a532ba40a640a5406340a3b9a0b9a072ba40a243a0727032a394ba64a243a37294b064b0b9603210738542532153b3514351b051325021505310)) = box23860_14_gram61_run0 := by decide +kernel

private def box23860_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram61_run0.bind (run row23860Orientation.signs 1 0x63a9))).map Grid.toRows)
private def box23860_14_gram61_run32 : Option (Grid 12) := box23860_14_gram61_run32Rows.map Grid.ofRows
private theorem box23860_14_gram61_run32_eq : (box23860_14_gram61_run0.bind (run row23860Orientation.signs 1 0x63a9)) = box23860_14_gram61_run32 := by decide +kernel

private theorem box23860_14_gram61_run : box23860_14_gram59_right.bind (run row23860Orientation.signs 33 0x63a9a3b8a875a543a532ba40a640a5406340a3b9a0b9a072ba40a243a0727032a394ba64a243a37294b064b0b9603210738542532153b3514351b051325021505310) = box23860_14_gram61_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x63a9a3b8a875a543a532ba40a640a5406340a3b9a0b9a072ba40a243a0727032a394ba64a243a37294b064b0b9603210738542532153b3514351b051325021505310 box23860_14_gram61_run0_eq (box23860_14_gram61_run32_eq)

def box23860_14_gram61 : Tree 12 := .close 33 0x63a9a3b8a875a543a532ba40a640a5406340a3b9a0b9a072ba40a243a0727032a394ba64a243a37294b064b0b9603210738542532153b3514351b051325021505310
private theorem box23860_14_gram61_checked : box23860_14_gram61.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram61_run (by decide +kernel)

def box23860_14_gram59 : Tree 12 := .split 2 0x405154b1 0 5 (196283042545010) box23860_14_gram60 box23860_14_gram61
private theorem box23860_14_gram59_checked : box23860_14_gram59.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box23860_14_gram59_run box23860_14_gram59_left_eq box23860_14_gram59_right_eq box23860_14_gram60_checked box23860_14_gram61_checked

private def box23860_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram58_right.bind (run row23860Orientation.signs 32 0x21b5a1b42153a0727032b261ba40321021b52153a243a372a07260527032b26142606540a243a372605242606540321021b542532153a243a372b261321021b5ba6442532153b261a04194b064b0321021b52153b26142614351405161b0b960321061b521b5a1b4b25354b1b261b351b251b051))).map Grid.toRows)
private def box23860_14_gram62_run0 : Option (Grid 12) := box23860_14_gram62_run0Rows.map Grid.ofRows
private theorem box23860_14_gram62_run0_eq : (box23860_14_gram58_right.bind (run row23860Orientation.signs 32 0x21b5a1b42153a0727032b261ba40321021b52153a243a372a07260527032b26142606540a243a372605242606540321021b542532153a243a372b261321021b5ba6442532153b261a04194b064b0321021b52153b26142614351405161b0b960321061b521b5a1b4b25354b1b261b351b251b051)) = box23860_14_gram62_run0 := by decide +kernel

private def box23860_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram62_run0.bind (run row23860Orientation.signs 26 0x21b5a1b42153a0727032b261ba40321021b52153a243a372a07260527032b26142606540a243a372605242606540321021b54253))).map Grid.toRows)
private def box23860_14_gram62_run32 : Option (Grid 12) := box23860_14_gram62_run32Rows.map Grid.ofRows
private theorem box23860_14_gram62_run32_eq : (box23860_14_gram62_run0.bind (run row23860Orientation.signs 26 0x21b5a1b42153a0727032b261ba40321021b52153a243a372a07260527032b26142606540a243a372605242606540321021b54253)) = box23860_14_gram62_run32 := by decide +kernel

private theorem box23860_14_gram62_run : box23860_14_gram58_right.bind (run row23860Orientation.signs 58 0x21b5a1b42153a0727032b261ba40321021b52153a243a372a07260527032b26142606540a243a372605242606540321021b542532153a243a372b261321021b5ba6442532153b261a04194b064b0321021b52153b26142614351405161b0b960321061b521b5a1b4b25354b1b261b351b251b051) = box23860_14_gram62_run32 :=
  run_from_eq row23860Orientation.signs 32 26 0x21b5a1b42153a0727032b261ba40321021b52153a243a372a07260527032b26142606540a243a372605242606540321021b542532153a243a372b261321021b5ba6442532153b261a04194b064b0321021b52153b26142614351405161b0b960321061b521b5a1b4b25354b1b261b351b251b051 box23860_14_gram62_run0_eq (box23860_14_gram62_run32_eq)

private def box23860_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram62_run32 0 0 0 5 (196283042545010) false).map Grid.toRows)
private def box23860_14_gram62_left : Option (Grid 12) := box23860_14_gram62_leftRows.map Grid.ofRows
private theorem box23860_14_gram62_left_eq : splitChild? row23860Orientation.signs box23860_14_gram62_run32 0 0 0 5 (196283042545010) false = box23860_14_gram62_left := by decide +kernel

private def box23860_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram62_run32 0 0 0 5 (196283042545010) true).map Grid.toRows)
private def box23860_14_gram62_right : Option (Grid 12) := box23860_14_gram62_rightRows.map Grid.ofRows
private theorem box23860_14_gram62_right_eq : splitChild? row23860Orientation.signs box23860_14_gram62_run32 0 0 0 5 (196283042545010) true = box23860_14_gram62_right := by decide +kernel

private def box23860_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram62_left.bind (run row23860Orientation.signs 32 0x639797a576a573a5a6939753a54395626352a5327621a2b092b0ba40a640a5406540a340634071203210a3b9a0b921b590a4a39495b3a0729562605271327032a2b1b26194b064b092b0b960ba406540321021b57385b253a07260527032a2b17681b261b3514351b251b051405132502150ba4071205310))).map Grid.toRows)
private def box23860_14_gram63_run0 : Option (Grid 12) := box23860_14_gram63_run0Rows.map Grid.ofRows
private theorem box23860_14_gram63_run0_eq : (box23860_14_gram62_left.bind (run row23860Orientation.signs 32 0x639797a576a573a5a6939753a54395626352a5327621a2b092b0ba40a640a5406540a340634071203210a3b9a0b921b590a4a39495b3a0729562605271327032a2b1b26194b064b092b0b960ba406540321021b57385b253a07260527032a2b17681b261b3514351b251b051405132502150ba4071205310)) = box23860_14_gram63_run0 := by decide +kernel

private def box23860_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram63_run0.bind (run row23860Orientation.signs 28 0x639797a576a573a5a6939753a54395626352a5327621a2b092b0ba40a640a5406540a340634071203210a3b9a0b921b590a4a39495b3a072))).map Grid.toRows)
private def box23860_14_gram63_run32 : Option (Grid 12) := box23860_14_gram63_run32Rows.map Grid.ofRows
private theorem box23860_14_gram63_run32_eq : (box23860_14_gram63_run0.bind (run row23860Orientation.signs 28 0x639797a576a573a5a6939753a54395626352a5327621a2b092b0ba40a640a5406540a340634071203210a3b9a0b921b590a4a39495b3a072)) = box23860_14_gram63_run32 := by decide +kernel

private theorem box23860_14_gram63_run : box23860_14_gram62_left.bind (run row23860Orientation.signs 60 0x639797a576a573a5a6939753a54395626352a5327621a2b092b0ba40a640a5406540a340634071203210a3b9a0b921b590a4a39495b3a0729562605271327032a2b1b26194b064b092b0b960ba406540321021b57385b253a07260527032a2b17681b261b3514351b251b051405132502150ba4071205310) = box23860_14_gram63_run32 :=
  run_from_eq row23860Orientation.signs 32 28 0x639797a576a573a5a6939753a54395626352a5327621a2b092b0ba40a640a5406540a340634071203210a3b9a0b921b590a4a39495b3a0729562605271327032a2b1b26194b064b092b0b960ba406540321021b57385b253a07260527032a2b17681b261b3514351b251b051405132502150ba4071205310 box23860_14_gram63_run0_eq (box23860_14_gram63_run32_eq)

def box23860_14_gram63 : Tree 12 := .close 60 0x639797a576a573a5a6939753a54395626352a5327621a2b092b0ba40a640a5406540a340634071203210a3b9a0b921b590a4a39495b3a0729562605271327032a2b1b26194b064b092b0b960ba406540321021b57385b253a07260527032a2b17681b261b3514351b251b051405132502150ba4071205310
private theorem box23860_14_gram63_checked : box23860_14_gram63.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram62_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram63_run (by decide +kernel)

private def box23860_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram62_right.bind (run row23860Orientation.signs 32 0x907697a576a570a560a4a06495a3a693a5439043a07263526052a53275326532436194b064b061b094a0b960a6403210a3b963a9957697a573a5a675a3752153a543a243a043a07295626052a5324261a031762192b061b0b960ba4071203210a3b971b4a39442532153a543a24365b2a0726052b7327032a2b1b2614261a04194b061b0b960ba40a6406540b720742032107385a1b4a394b253425321537053a07260527032a2b17681b3514351b05140512150ba406540712053103210))).map Grid.toRows)
private def box23860_14_gram64_run0 : Option (Grid 12) := box23860_14_gram64_run0Rows.map Grid.ofRows
private theorem box23860_14_gram64_run0_eq : (box23860_14_gram62_right.bind (run row23860Orientation.signs 32 0x907697a576a570a560a4a06495a3a693a5439043a07263526052a53275326532436194b064b061b094a0b960a6403210a3b963a9957697a573a5a675a3752153a543a243a043a07295626052a5324261a031762192b061b0b960ba4071203210a3b971b4a39442532153a543a24365b2a0726052b7327032a2b1b2614261a04194b061b0b960ba40a6406540b720742032107385a1b4a394b253425321537053a07260527032a2b17681b3514351b05140512150ba406540712053103210)) = box23860_14_gram64_run0 := by decide +kernel

private def box23860_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram64_run0.bind (run row23860Orientation.signs 32 0x907697a576a570a560a4a06495a3a693a5439043a07263526052a53275326532436194b064b061b094a0b960a6403210a3b963a9957697a573a5a675a3752153a543a243a043a07295626052a5324261a031762192b061b0b960ba4071203210a3b971b4a39442532153a543a24365b2a0726052b7327032a2b1b2614261))).map Grid.toRows)
private def box23860_14_gram64_run32 : Option (Grid 12) := box23860_14_gram64_run32Rows.map Grid.ofRows
private theorem box23860_14_gram64_run32_eq : (box23860_14_gram64_run0.bind (run row23860Orientation.signs 32 0x907697a576a570a560a4a06495a3a693a5439043a07263526052a53275326532436194b064b061b094a0b960a6403210a3b963a9957697a573a5a675a3752153a543a243a043a07295626052a5324261a031762192b061b0b960ba4071203210a3b971b4a39442532153a543a24365b2a0726052b7327032a2b1b2614261)) = box23860_14_gram64_run32 := by decide +kernel

private def box23860_14_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram64_run32.bind (run row23860Orientation.signs 31 0x907697a576a570a560a4a06495a3a693a5439043a07263526052a53275326532436194b064b061b094a0b960a6403210a3b963a9957697a573a5a675a375))).map Grid.toRows)
private def box23860_14_gram64_run64 : Option (Grid 12) := box23860_14_gram64_run64Rows.map Grid.ofRows
private theorem box23860_14_gram64_run64_eq : (box23860_14_gram64_run32.bind (run row23860Orientation.signs 31 0x907697a576a570a560a4a06495a3a693a5439043a07263526052a53275326532436194b064b061b094a0b960a6403210a3b963a9957697a573a5a675a375)) = box23860_14_gram64_run64 := by decide +kernel

private theorem box23860_14_gram64_run : box23860_14_gram62_right.bind (run row23860Orientation.signs 95 0x907697a576a570a560a4a06495a3a693a5439043a07263526052a53275326532436194b064b061b094a0b960a6403210a3b963a9957697a573a5a675a3752153a543a243a043a07295626052a5324261a031762192b061b0b960ba4071203210a3b971b4a39442532153a543a24365b2a0726052b7327032a2b1b2614261a04194b061b0b960ba40a6406540b720742032107385a1b4a394b253425321537053a07260527032a2b17681b3514351b05140512150ba406540712053103210) = box23860_14_gram64_run64 :=
  run_from_eq row23860Orientation.signs 32 63 0x907697a576a570a560a4a06495a3a693a5439043a07263526052a53275326532436194b064b061b094a0b960a6403210a3b963a9957697a573a5a675a3752153a543a243a043a07295626052a5324261a031762192b061b0b960ba4071203210a3b971b4a39442532153a543a24365b2a0726052b7327032a2b1b2614261a04194b061b0b960ba40a6406540b720742032107385a1b4a394b253425321537053a07260527032a2b17681b3514351b05140512150ba406540712053103210 box23860_14_gram64_run0_eq (run_from_eq row23860Orientation.signs 32 31 0x907697a576a570a560a4a06495a3a693a5439043a07263526052a53275326532436194b064b061b094a0b960a6403210a3b963a9957697a573a5a675a3752153a543a243a043a07295626052a5324261a031762192b061b0b960ba4071203210a3b971b4a39442532153a543a24365b2a0726052b7327032a2b1b2614261 box23860_14_gram64_run32_eq (box23860_14_gram64_run64_eq))

def box23860_14_gram64 : Tree 12 := .close 95 0x907697a576a570a560a4a06495a3a693a5439043a07263526052a53275326532436194b064b061b094a0b960a6403210a3b963a9957697a573a5a675a3752153a543a243a043a07295626052a5324261a031762192b061b0b960ba4071203210a3b971b4a39442532153a543a24365b2a0726052b7327032a2b1b2614261a04194b061b0b960ba40a6406540b720742032107385a1b4a394b253425321537053a07260527032a2b17681b3514351b05140512150ba406540712053103210
private theorem box23860_14_gram64_checked : box23860_14_gram64.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram64_run (by decide +kernel)

def box23860_14_gram62 : Tree 12 := .split 58 0x21b5a1b42153a0727032b261ba40321021b52153a243a372a07260527032b26142606540a243a372605242606540321021b542532153a243a372b261321021b5ba6442532153b261a04194b064b0321021b52153b26142614351405161b0b960321061b521b5a1b4b25354b1b261b351b251b051 0 5 (196283042545010) box23860_14_gram63 box23860_14_gram64
private theorem box23860_14_gram62_checked : box23860_14_gram62.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram62_run box23860_14_gram62_left_eq box23860_14_gram62_right_eq box23860_14_gram63_checked box23860_14_gram64_checked

def box23860_14_gram58 : Tree 12 := .split 2 0x73855310 1 11 (125440880142127) box23860_14_gram59 box23860_14_gram62
private theorem box23860_14_gram58_checked : box23860_14_gram58.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram58_run box23860_14_gram58_left_eq box23860_14_gram58_right_eq box23860_14_gram59_checked box23860_14_gram62_checked

def box23860_14_gram54 : Tree 12 := .split 3 0x61b5654054b1 0 5 (186007432649512) box23860_14_gram55 box23860_14_gram58
private theorem box23860_14_gram54_checked : box23860_14_gram54.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box23860_14_gram54_run box23860_14_gram54_left_eq box23860_14_gram54_right_eq box23860_14_gram55_checked box23860_14_gram58_checked

private def box23860_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram53_right.bind (run row23860Orientation.signs 10 0x61b521b5b261654061b543514051654054b143b1))).map Grid.toRows)
private def box23860_14_gram65_run0 : Option (Grid 12) := box23860_14_gram65_run0Rows.map Grid.ofRows
private theorem box23860_14_gram65_run0_eq : (box23860_14_gram53_right.bind (run row23860Orientation.signs 10 0x61b521b5b261654061b543514051654054b143b1)) = box23860_14_gram65_run0 := by decide +kernel

private theorem box23860_14_gram65_run : box23860_14_gram53_right.bind (run row23860Orientation.signs 10 0x61b521b5b261654061b543514051654054b143b1) = box23860_14_gram65_run0 :=
  box23860_14_gram65_run0_eq

private def box23860_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram65_run0 0 0 0 5 (186007432649512) false).map Grid.toRows)
private def box23860_14_gram65_left : Option (Grid 12) := box23860_14_gram65_leftRows.map Grid.ofRows
private theorem box23860_14_gram65_left_eq : splitChild? row23860Orientation.signs box23860_14_gram65_run0 0 0 0 5 (186007432649512) false = box23860_14_gram65_left := by decide +kernel

private def box23860_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram65_run0 0 0 0 5 (186007432649512) true).map Grid.toRows)
private def box23860_14_gram65_right : Option (Grid 12) := box23860_14_gram65_rightRows.map Grid.ofRows
private theorem box23860_14_gram65_right_eq : splitChild? row23860Orientation.signs box23860_14_gram65_run0 0 0 0 5 (186007432649512) true = box23860_14_gram65_right := by decide +kernel

private def box23860_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram65_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310))).map Grid.toRows)
private def box23860_14_gram66_run0 : Option (Grid 12) := box23860_14_gram66_run0Rows.map Grid.ofRows
private theorem box23860_14_gram66_run0_eq : (box23860_14_gram65_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310)) = box23860_14_gram66_run0 := by decide +kernel

private theorem box23860_14_gram66_run : box23860_14_gram65_left.bind (run row23860Orientation.signs 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310) = box23860_14_gram66_run0 :=
  box23860_14_gram66_run0_eq

def box23860_14_gram66 : Tree 12 := .close 14 0x10b3b352b26121b06120321021b5b2536052b261b351b05121505310
private theorem box23860_14_gram66_checked : box23860_14_gram66.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram65_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram66_run (by decide +kernel)

private def box23860_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram65_right.bind (run row23860Orientation.signs 31 0x61b521b5215365b2b261321061b521b5215365b2b261321021b52153b261321061b521b5215365b2b2614251321021b57385b2532153b261b35153103210))).map Grid.toRows)
private def box23860_14_gram67_run0 : Option (Grid 12) := box23860_14_gram67_run0Rows.map Grid.ofRows
private theorem box23860_14_gram67_run0_eq : (box23860_14_gram65_right.bind (run row23860Orientation.signs 31 0x61b521b5215365b2b261321061b521b5215365b2b261321021b52153b261321061b521b5215365b2b2614251321021b57385b2532153b261b35153103210)) = box23860_14_gram67_run0 := by decide +kernel

private theorem box23860_14_gram67_run : box23860_14_gram65_right.bind (run row23860Orientation.signs 31 0x61b521b5215365b2b261321061b521b5215365b2b261321021b52153b261321061b521b5215365b2b2614251321021b57385b2532153b261b35153103210) = box23860_14_gram67_run0 :=
  box23860_14_gram67_run0_eq

private def box23860_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram67_run0 0 0 1 11 (148617386513093) false).map Grid.toRows)
private def box23860_14_gram67_left : Option (Grid 12) := box23860_14_gram67_leftRows.map Grid.ofRows
private theorem box23860_14_gram67_left_eq : splitChild? row23860Orientation.signs box23860_14_gram67_run0 0 0 1 11 (148617386513093) false = box23860_14_gram67_left := by decide +kernel

private def box23860_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram67_run0 0 0 1 11 (148617386513093) true).map Grid.toRows)
private def box23860_14_gram67_right : Option (Grid 12) := box23860_14_gram67_rightRows.map Grid.ofRows
private theorem box23860_14_gram67_right_eq : splitChild? row23860Orientation.signs box23860_14_gram67_run0 0 0 1 11 (148617386513093) true = box23860_14_gram67_right := by decide +kernel

private def box23860_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram67_left.bind (run row23860Orientation.signs 32 0xa1939163a143914343a2a342634263414231432164b0a2b061b04260ba403210a3b9a0b943a921b5a39490b3b2532153a072b352a34270426042b261706142317621b32153214321b02194b061b021b0b9604260ba40321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b021b0b9604260b7207420321021b5b2532153a243a372b35260527032b2614351425140514260321061b521b5b2532153a24365b2a372605254b142b1b261b351b051432142603210))).map Grid.toRows)
private def box23860_14_gram68_run0 : Option (Grid 12) := box23860_14_gram68_run0Rows.map Grid.ofRows
private theorem box23860_14_gram68_run0_eq : (box23860_14_gram67_left.bind (run row23860Orientation.signs 32 0xa1939163a143914343a2a342634263414231432164b0a2b061b04260ba403210a3b9a0b943a921b5a39490b3b2532153a072b352a34270426042b261706142317621b32153214321b02194b061b021b0b9604260ba40321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b021b0b9604260b7207420321021b5b2532153a243a372b35260527032b2614351425140514260321061b521b5b2532153a24365b2a372605254b142b1b261b351b051432142603210)) = box23860_14_gram68_run0 := by decide +kernel

private def box23860_14_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram68_run0.bind (run row23860Orientation.signs 32 0xa1939163a143914343a2a342634263414231432164b0a2b061b04260ba403210a3b9a0b943a921b5a39490b3b2532153a072b352a34270426042b261706142317621b32153214321b02194b061b021b0b9604260ba40321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b021b0b9604260b720))).map Grid.toRows)
private def box23860_14_gram68_run32 : Option (Grid 12) := box23860_14_gram68_run32Rows.map Grid.ofRows
private theorem box23860_14_gram68_run32_eq : (box23860_14_gram68_run0.bind (run row23860Orientation.signs 32 0xa1939163a143914343a2a342634263414231432164b0a2b061b04260ba403210a3b9a0b943a921b5a39490b3b2532153a072b352a34270426042b261706142317621b32153214321b02194b061b021b0b9604260ba40321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b021b0b9604260b720)) = box23860_14_gram68_run32 := by decide +kernel

private def box23860_14_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram68_run32.bind (run row23860Orientation.signs 32 0xa1939163a143914343a2a342634263414231432164b0a2b061b04260ba403210a3b9a0b943a921b5a39490b3b2532153a072b352a34270426042b261706142317621b321))).map Grid.toRows)
private def box23860_14_gram68_run64 : Option (Grid 12) := box23860_14_gram68_run64Rows.map Grid.ofRows
private theorem box23860_14_gram68_run64_eq : (box23860_14_gram68_run32.bind (run row23860Orientation.signs 32 0xa1939163a143914343a2a342634263414231432164b0a2b061b04260ba403210a3b9a0b943a921b5a39490b3b2532153a072b352a34270426042b261706142317621b321)) = box23860_14_gram68_run64 := by decide +kernel

private def box23860_14_gram68_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram68_run64.bind (run row23860Orientation.signs 2 0xa1939163))).map Grid.toRows)
private def box23860_14_gram68_run96 : Option (Grid 12) := box23860_14_gram68_run96Rows.map Grid.ofRows
private theorem box23860_14_gram68_run96_eq : (box23860_14_gram68_run64.bind (run row23860Orientation.signs 2 0xa1939163)) = box23860_14_gram68_run96 := by decide +kernel

private theorem box23860_14_gram68_run : box23860_14_gram67_left.bind (run row23860Orientation.signs 98 0xa1939163a143914343a2a342634263414231432164b0a2b061b04260ba403210a3b9a0b943a921b5a39490b3b2532153a072b352a34270426042b261706142317621b32153214321b02194b061b021b0b9604260ba40321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b021b0b9604260b7207420321021b5b2532153a243a372b35260527032b2614351425140514260321061b521b5b2532153a24365b2a372605254b142b1b261b351b051432142603210) = box23860_14_gram68_run96 :=
  run_from_eq row23860Orientation.signs 32 66 0xa1939163a143914343a2a342634263414231432164b0a2b061b04260ba403210a3b9a0b943a921b5a39490b3b2532153a072b352a34270426042b261706142317621b32153214321b02194b061b021b0b9604260ba40321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b021b0b9604260b7207420321021b5b2532153a243a372b35260527032b2614351425140514260321061b521b5b2532153a24365b2a372605254b142b1b261b351b051432142603210 box23860_14_gram68_run0_eq (run_from_eq row23860Orientation.signs 32 34 0xa1939163a143914343a2a342634263414231432164b0a2b061b04260ba403210a3b9a0b943a921b5a39490b3b2532153a072b352a34270426042b261706142317621b32153214321b02194b061b021b0b9604260ba40321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b021b0b9604260b720 box23860_14_gram68_run32_eq (run_from_eq row23860Orientation.signs 32 2 0xa1939163a143914343a2a342634263414231432164b0a2b061b04260ba403210a3b9a0b943a921b5a39490b3b2532153a072b352a34270426042b261706142317621b321 box23860_14_gram68_run64_eq (box23860_14_gram68_run96_eq)))

def box23860_14_gram68 : Tree 12 := .close 98 0xa1939163a143914343a2a342634263414231432164b0a2b061b04260ba403210a3b9a0b943a921b5a39490b3b2532153a072b352a34270426042b261706142317621b32153214321b02194b061b021b0b9604260ba40321021b571b4ba6490b3b2532153a243a372a072b3526042b7327032b2614231b321432164b021b0b9604260b7207420321021b5b2532153a243a372b35260527032b2614351425140514260321061b521b5b2532153a24365b2a372605254b142b1b261b351b051432142603210
private theorem box23860_14_gram68_checked : box23860_14_gram68.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram68_run (by decide +kernel)

private def box23860_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram67_right.bind (run row23860Orientation.signs 12 0xb532b2613251b32121b0612021b5b253b352b261b351b051))).map Grid.toRows)
private def box23860_14_gram69_run0 : Option (Grid 12) := box23860_14_gram69_run0Rows.map Grid.ofRows
private theorem box23860_14_gram69_run0_eq : (box23860_14_gram67_right.bind (run row23860Orientation.signs 12 0xb532b2613251b32121b0612021b5b253b352b261b351b051)) = box23860_14_gram69_run0 := by decide +kernel

private theorem box23860_14_gram69_run : box23860_14_gram67_right.bind (run row23860Orientation.signs 12 0xb532b2613251b32121b0612021b5b253b352b261b351b051) = box23860_14_gram69_run0 :=
  box23860_14_gram69_run0_eq

def box23860_14_gram69 : Tree 12 := .close 12 0xb532b2613251b32121b0612021b5b253b352b261b351b051
private theorem box23860_14_gram69_checked : box23860_14_gram69.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram69_run (by decide +kernel)

def box23860_14_gram67 : Tree 12 := .split 31 0x61b521b5215365b2b261321061b521b5215365b2b261321021b52153b261321061b521b5215365b2b2614251321021b57385b2532153b261b35153103210 1 11 (148617386513093) box23860_14_gram68 box23860_14_gram69
private theorem box23860_14_gram67_checked : box23860_14_gram67.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram65_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram67_run box23860_14_gram67_left_eq box23860_14_gram67_right_eq box23860_14_gram68_checked box23860_14_gram69_checked

def box23860_14_gram65 : Tree 12 := .split 10 0x61b521b5b261654061b543514051654054b143b1 0 5 (186007432649512) box23860_14_gram66 box23860_14_gram67
private theorem box23860_14_gram65_checked : box23860_14_gram65.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram65_run box23860_14_gram65_left_eq box23860_14_gram65_right_eq box23860_14_gram66_checked box23860_14_gram67_checked

def box23860_14_gram53 : Tree 12 := .split 0 0x0 1 11 (137029133327610) box23860_14_gram54 box23860_14_gram65
private theorem box23860_14_gram53_checked : box23860_14_gram53.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram53_run box23860_14_gram53_left_eq box23860_14_gram53_right_eq box23860_14_gram54_checked box23860_14_gram65_checked

def box23860_14_gram51 : Tree 12 := .split 0 0x0 0 5 (165456212858516) box23860_14_gram52 box23860_14_gram53
private theorem box23860_14_gram51_checked : box23860_14_gram51.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box23860_14_gram51_run box23860_14_gram51_left_eq box23860_14_gram51_right_eq box23860_14_gram52_checked box23860_14_gram53_checked

private def box23860_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram50_right.bind (run row23860Orientation.signs 31 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b32121b0b13021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051))).map Grid.toRows)
private def box23860_14_gram70_run0 : Option (Grid 12) := box23860_14_gram70_run0Rows.map Grid.ofRows
private theorem box23860_14_gram70_run0_eq : (box23860_14_gram50_right.bind (run row23860Orientation.signs 31 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b32121b0b13021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051)) = box23860_14_gram70_run0 := by decide +kernel

private theorem box23860_14_gram70_run : box23860_14_gram50_right.bind (run row23860Orientation.signs 31 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b32121b0b13021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051) = box23860_14_gram70_run0 :=
  box23860_14_gram70_run0_eq

def box23860_14_gram70 : Tree 12 := .close 31 0x62b5b25365b2b321532121b0321021b5b265b25365b2b062b32121b0b13021b5b265b25365b2b051b321502121b0321021b5b26565b2b062b253b351b051
private theorem box23860_14_gram70_checked : box23860_14_gram70.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram70_run (by decide +kernel)

def box23860_14_gram50 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (160205639698576) box23860_14_gram51 box23860_14_gram70
theorem box23860_14_gram50_checked : box23860_14_gram50.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram50_run box23860_14_gram50_left_eq box23860_14_gram50_right_eq box23860_14_gram51_checked box23860_14_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
