module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21898 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21898_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21898Pattern row21898Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box21898_2_start : Option (Grid 12) := box21898_2_startRows.map Grid.ofRows
private theorem box21898_2_start_eq : (some (angleStart row21898Pattern row21898Cuts (204526754952379, 204896190859312))) = box21898_2_start := by decide +kernel

private def box21898_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_2_start.bind (run row21898Orientation.signs 23 0x21303210215321303210215321303210215321303210b375215321303210ba85738598b1b7818571735194602130))).map Grid.toRows)
private def box21898_2_gram0_run0 : Option (Grid 12) := box21898_2_gram0_run0Rows.map Grid.ofRows
private theorem box21898_2_gram0_run0_eq : (box21898_2_start.bind (run row21898Orientation.signs 23 0x21303210215321303210215321303210215321303210b375215321303210ba85738598b1b7818571735194602130)) = box21898_2_gram0_run0 := by decide +kernel

private theorem box21898_2_gram0_run : box21898_2_start.bind (run row21898Orientation.signs 23 0x21303210215321303210215321303210215321303210b375215321303210ba85738598b1b7818571735194602130) = box21898_2_gram0_run0 :=
  box21898_2_gram0_run0_eq

private def box21898_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_2_gram0_run0 0 0 2 4 (-98318768201831) false).map Grid.toRows)
private def box21898_2_gram0_left : Option (Grid 12) := box21898_2_gram0_leftRows.map Grid.ofRows
private theorem box21898_2_gram0_left_eq : splitChild? row21898Orientation.signs box21898_2_gram0_run0 0 0 2 4 (-98318768201831) false = box21898_2_gram0_left := by decide +kernel

private def box21898_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_2_gram0_run0 0 0 2 4 (-98318768201831) true).map Grid.toRows)
private def box21898_2_gram0_right : Option (Grid 12) := box21898_2_gram0_rightRows.map Grid.ofRows
private theorem box21898_2_gram0_right_eq : splitChild? row21898Orientation.signs box21898_2_gram0_run0 0 0 2 4 (-98318768201831) true = box21898_2_gram0_right := by decide +kernel

private def box21898_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_2_gram0_left.bind (run row21898Orientation.signs 32 0x429692a3a9b898a3a940a042429692a3a9b898a3a940321063a2a042a05121303210a9b842a32153a142435150212130321021535432543121303210215343a221303210))).map Grid.toRows)
private def box21898_2_gram1_run0 : Option (Grid 12) := box21898_2_gram1_run0Rows.map Grid.ofRows
private theorem box21898_2_gram1_run0_eq : (box21898_2_gram0_left.bind (run row21898Orientation.signs 32 0x429692a3a9b898a3a940a042429692a3a9b898a3a940321063a2a042a05121303210a9b842a32153a142435150212130321021535432543121303210215343a221303210)) = box21898_2_gram1_run0 := by decide +kernel

private def box21898_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_2_gram1_run0.bind (run row21898Orientation.signs 2 0x429692a3))).map Grid.toRows)
private def box21898_2_gram1_run32 : Option (Grid 12) := box21898_2_gram1_run32Rows.map Grid.ofRows
private theorem box21898_2_gram1_run32_eq : (box21898_2_gram1_run0.bind (run row21898Orientation.signs 2 0x429692a3)) = box21898_2_gram1_run32 := by decide +kernel

private theorem box21898_2_gram1_run : box21898_2_gram0_left.bind (run row21898Orientation.signs 34 0x429692a3a9b898a3a940a042429692a3a9b898a3a940321063a2a042a05121303210a9b842a32153a142435150212130321021535432543121303210215343a221303210) = box21898_2_gram1_run32 :=
  run_from_eq row21898Orientation.signs 32 2 0x429692a3a9b898a3a940a042429692a3a9b898a3a940321063a2a042a05121303210a9b842a32153a142435150212130321021535432543121303210215343a221303210 box21898_2_gram1_run0_eq (box21898_2_gram1_run32_eq)

private def box21898_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_2_gram1_run32 0 0 2 4 (-137740992921612) false).map Grid.toRows)
private def box21898_2_gram1_left : Option (Grid 12) := box21898_2_gram1_leftRows.map Grid.ofRows
private theorem box21898_2_gram1_left_eq : splitChild? row21898Orientation.signs box21898_2_gram1_run32 0 0 2 4 (-137740992921612) false = box21898_2_gram1_left := by decide +kernel

private def box21898_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_2_gram1_run32 0 0 2 4 (-137740992921612) true).map Grid.toRows)
private def box21898_2_gram1_right : Option (Grid 12) := box21898_2_gram1_rightRows.map Grid.ofRows
private theorem box21898_2_gram1_right_eq : splitChild? row21898Orientation.signs box21898_2_gram1_run32 0 0 2 4 (-137740992921612) true = box21898_2_gram1_right := by decide +kernel

private def box21898_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_2_gram1_left.bind (run row21898Orientation.signs 15 0x429694b5b4a5926492a3b4939543a24343a2a342543243515341a2405420))).map Grid.toRows)
private def box21898_2_gram2_run0 : Option (Grid 12) := box21898_2_gram2_run0Rows.map Grid.ofRows
private theorem box21898_2_gram2_run0_eq : (box21898_2_gram1_left.bind (run row21898Orientation.signs 15 0x429694b5b4a5926492a3b4939543a24343a2a342543243515341a2405420)) = box21898_2_gram2_run0 := by decide +kernel

private theorem box21898_2_gram2_run : box21898_2_gram1_left.bind (run row21898Orientation.signs 15 0x429694b5b4a5926492a3b4939543a24343a2a342543243515341a2405420) = box21898_2_gram2_run0 :=
  box21898_2_gram2_run0_eq

def box21898_2_gram2 : Tree 12 := .close 15 0x429694b5b4a5926492a3b4939543a24343a2a342543243515341a2405420
private theorem box21898_2_gram2_checked : box21898_2_gram2.checkToFrom row21898Orientation.signs (fun _ => false) box21898_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box21898_2_gram2_run (by decide +kernel)

private def box21898_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_2_gram1_right.bind (run row21898Orientation.signs 24 0xa396a9b5a6749573a753765363729762736265326531613063a992a6a9b595a395b79721a940951091b797627642a042))).map Grid.toRows)
private def box21898_2_gram3_run0 : Option (Grid 12) := box21898_2_gram3_run0Rows.map Grid.ofRows
private theorem box21898_2_gram3_run0_eq : (box21898_2_gram1_right.bind (run row21898Orientation.signs 24 0xa396a9b5a6749573a753765363729762736265326531613063a992a6a9b595a395b79721a940951091b797627642a042)) = box21898_2_gram3_run0 := by decide +kernel

private theorem box21898_2_gram3_run : box21898_2_gram1_right.bind (run row21898Orientation.signs 24 0xa396a9b5a6749573a753765363729762736265326531613063a992a6a9b595a395b79721a940951091b797627642a042) = box21898_2_gram3_run0 :=
  box21898_2_gram3_run0_eq

def box21898_2_gram3 : Tree 12 := .close 24 0xa396a9b5a6749573a753765363729762736265326531613063a992a6a9b595a395b79721a940951091b797627642a042
private theorem box21898_2_gram3_checked : box21898_2_gram3.checkToFrom row21898Orientation.signs (fun _ => false) box21898_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box21898_2_gram3_run (by decide +kernel)

def box21898_2_gram1 : Tree 12 := .split 34 0x429692a3a9b898a3a940a042429692a3a9b898a3a940321063a2a042a05121303210a9b842a32153a142435150212130321021535432543121303210215343a221303210 2 4 (-137740992921612) box21898_2_gram2 box21898_2_gram3
private theorem box21898_2_gram1_checked : box21898_2_gram1.checkToFrom row21898Orientation.signs (fun _ => false) box21898_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box21898_2_gram1_run box21898_2_gram1_left_eq box21898_2_gram1_right_eq box21898_2_gram2_checked box21898_2_gram3_checked

private def box21898_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_2_gram0_right.bind (run row21898Orientation.signs 1 0x2153))).map Grid.toRows)
private def box21898_2_gram4_run0 : Option (Grid 12) := box21898_2_gram4_run0Rows.map Grid.ofRows
private theorem box21898_2_gram4_run0_eq : (box21898_2_gram0_right.bind (run row21898Orientation.signs 1 0x2153)) = box21898_2_gram4_run0 := by decide +kernel

private theorem box21898_2_gram4_run : box21898_2_gram0_right.bind (run row21898Orientation.signs 1 0x2153) = box21898_2_gram4_run0 :=
  box21898_2_gram4_run0_eq

private def box21898_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_2_gram4_run0 0 0 2 4 (-57036149062859) false).map Grid.toRows)
private def box21898_2_gram4_left : Option (Grid 12) := box21898_2_gram4_leftRows.map Grid.ofRows
private theorem box21898_2_gram4_left_eq : splitChild? row21898Orientation.signs box21898_2_gram4_run0 0 0 2 4 (-57036149062859) false = box21898_2_gram4_left := by decide +kernel

private def box21898_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_2_gram4_run0 0 0 2 4 (-57036149062859) true).map Grid.toRows)
private def box21898_2_gram4_right : Option (Grid 12) := box21898_2_gram4_rightRows.map Grid.ofRows
private theorem box21898_2_gram4_right_eq : splitChild? row21898Orientation.signs box21898_2_gram4_run0 0 0 2 4 (-57036149062859) true = box21898_2_gram4_right := by decide +kernel

private def box21898_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_2_gram4_left.bind (run row21898Orientation.signs 2 0x43a27642))).map Grid.toRows)
private def box21898_2_gram5_run0 : Option (Grid 12) := box21898_2_gram5_run0Rows.map Grid.ofRows
private theorem box21898_2_gram5_run0_eq : (box21898_2_gram4_left.bind (run row21898Orientation.signs 2 0x43a27642)) = box21898_2_gram5_run0 := by decide +kernel

private theorem box21898_2_gram5_run : box21898_2_gram4_left.bind (run row21898Orientation.signs 2 0x43a27642) = box21898_2_gram5_run0 :=
  box21898_2_gram5_run0_eq

private def box21898_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_2_gram5_run0 0 0 1 2 (78145238837730) false).map Grid.toRows)
private def box21898_2_gram5_left : Option (Grid 12) := box21898_2_gram5_leftRows.map Grid.ofRows
private theorem box21898_2_gram5_left_eq : splitChild? row21898Orientation.signs box21898_2_gram5_run0 0 0 1 2 (78145238837730) false = box21898_2_gram5_left := by decide +kernel

private def box21898_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_2_gram5_run0 0 0 1 2 (78145238837730) true).map Grid.toRows)
private def box21898_2_gram5_right : Option (Grid 12) := box21898_2_gram5_rightRows.map Grid.ofRows
private theorem box21898_2_gram5_right_eq : splitChild? row21898Orientation.signs box21898_2_gram5_run0 0 0 1 2 (78145238837730) true = box21898_2_gram5_right := by decide +kernel

private def box21898_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_2_gram5_left.bind (run row21898Orientation.signs 32 0x43b9b396b4a5b67454a3b69363a26372b352b2714351b25173215321432194b0b49094603210a3b8b4a5b1a571a454a3b493a2532153b352b052a142a732a132b2513251405154315421532143215021))).map Grid.toRows)
private def box21898_2_gram6_run0 : Option (Grid 12) := box21898_2_gram6_run0Rows.map Grid.ofRows
private theorem box21898_2_gram6_run0_eq : (box21898_2_gram5_left.bind (run row21898Orientation.signs 32 0x43b9b396b4a5b67454a3b69363a26372b352b2714351b25173215321432194b0b49094603210a3b8b4a5b1a571a454a3b493a2532153b352b052a142a732a132b2513251405154315421532143215021)) = box21898_2_gram6_run0 := by decide +kernel

private def box21898_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_2_gram6_run0.bind (run row21898Orientation.signs 8 0x43b9b396b4a5b67454a3b69363a26372))).map Grid.toRows)
private def box21898_2_gram6_run32 : Option (Grid 12) := box21898_2_gram6_run32Rows.map Grid.ofRows
private theorem box21898_2_gram6_run32_eq : (box21898_2_gram6_run0.bind (run row21898Orientation.signs 8 0x43b9b396b4a5b67454a3b69363a26372)) = box21898_2_gram6_run32 := by decide +kernel

private theorem box21898_2_gram6_run : box21898_2_gram5_left.bind (run row21898Orientation.signs 40 0x43b9b396b4a5b67454a3b69363a26372b352b2714351b25173215321432194b0b49094603210a3b8b4a5b1a571a454a3b493a2532153b352b052a142a732a132b2513251405154315421532143215021) = box21898_2_gram6_run32 :=
  run_from_eq row21898Orientation.signs 32 8 0x43b9b396b4a5b67454a3b69363a26372b352b2714351b25173215321432194b0b49094603210a3b8b4a5b1a571a454a3b493a2532153b352b052a142a732a132b2513251405154315421532143215021 box21898_2_gram6_run0_eq (box21898_2_gram6_run32_eq)

def box21898_2_gram6 : Tree 12 := .close 40 0x43b9b396b4a5b67454a3b69363a26372b352b2714351b25173215321432194b0b49094603210a3b8b4a5b1a571a454a3b493a2532153b352b052a142a732a132b2513251405154315421532143215021
private theorem box21898_2_gram6_checked : box21898_2_gram6.checkToFrom row21898Orientation.signs (fun _ => false) box21898_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box21898_2_gram6_run (by decide +kernel)

private def box21898_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_2_gram5_right.bind (run row21898Orientation.signs 30 0xa64343a2a3624362a632321063b9a3b8b375b674a2536372b352753273215321b49021303210b4a5b475b0525432b271b25154214321502121303210))).map Grid.toRows)
private def box21898_2_gram7_run0 : Option (Grid 12) := box21898_2_gram7_run0Rows.map Grid.ofRows
private theorem box21898_2_gram7_run0_eq : (box21898_2_gram5_right.bind (run row21898Orientation.signs 30 0xa64343a2a3624362a632321063b9a3b8b375b674a2536372b352753273215321b49021303210b4a5b475b0525432b271b25154214321502121303210)) = box21898_2_gram7_run0 := by decide +kernel

private theorem box21898_2_gram7_run : box21898_2_gram5_right.bind (run row21898Orientation.signs 30 0xa64343a2a3624362a632321063b9a3b8b375b674a2536372b352753273215321b49021303210b4a5b475b0525432b271b25154214321502121303210) = box21898_2_gram7_run0 :=
  box21898_2_gram7_run0_eq

def box21898_2_gram7 : Tree 12 := .close 30 0xa64343a2a3624362a632321063b9a3b8b375b674a2536372b352753273215321b49021303210b4a5b475b0525432b271b25154214321502121303210
private theorem box21898_2_gram7_checked : box21898_2_gram7.checkToFrom row21898Orientation.signs (fun _ => false) box21898_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box21898_2_gram7_run (by decide +kernel)

def box21898_2_gram5 : Tree 12 := .split 2 0x43a27642 1 2 (78145238837730) box21898_2_gram6 box21898_2_gram7
private theorem box21898_2_gram5_checked : box21898_2_gram5.checkToFrom row21898Orientation.signs (fun _ => false) box21898_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box21898_2_gram5_run box21898_2_gram5_left_eq box21898_2_gram5_right_eq box21898_2_gram6_checked box21898_2_gram7_checked

private def box21898_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_2_gram4_right.bind (run row21898Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21898_2_gram8_run0 : Option (Grid 12) := box21898_2_gram8_run0Rows.map Grid.ofRows
private theorem box21898_2_gram8_run0_eq : (box21898_2_gram4_right.bind (run row21898Orientation.signs 1 0x7642)) = box21898_2_gram8_run0 := by decide +kernel

private theorem box21898_2_gram8_run : box21898_2_gram4_right.bind (run row21898Orientation.signs 1 0x7642) = box21898_2_gram8_run0 :=
  box21898_2_gram8_run0_eq

def box21898_2_gram8 : Tree 12 := .close 1 0x7642
private theorem box21898_2_gram8_checked : box21898_2_gram8.checkToFrom row21898Orientation.signs (fun _ => false) box21898_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box21898_2_gram8_run (by decide +kernel)

def box21898_2_gram4 : Tree 12 := .split 1 0x2153 2 4 (-57036149062859) box21898_2_gram5 box21898_2_gram8
private theorem box21898_2_gram4_checked : box21898_2_gram4.checkToFrom row21898Orientation.signs (fun _ => false) box21898_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21898_2_gram4_run box21898_2_gram4_left_eq box21898_2_gram4_right_eq box21898_2_gram5_checked box21898_2_gram8_checked

def box21898_2_gram0 : Tree 12 := .split 23 0x21303210215321303210215321303210215321303210b375215321303210ba85738598b1b7818571735194602130 2 4 (-98318768201831) box21898_2_gram1 box21898_2_gram4
private theorem box21898_2_gram0_checked : box21898_2_gram0.checkToFrom row21898Orientation.signs (fun _ => false) box21898_2_start = true :=
  Tree.checkToFrom_split_eq box21898_2_gram0_run box21898_2_gram0_left_eq box21898_2_gram0_right_eq box21898_2_gram1_checked box21898_2_gram4_checked

def box21898_2 : CoherenceTree 12 := .box box21898_2_gram0

theorem box21898_2_checked : box21898_2.withAngles row21898Pattern row21898Orientation.signs row21898Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21898Pattern) (s := row21898Orientation.signs) (cuts := row21898Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box21898_2_gram0)
    box21898_2_start_eq box21898_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
