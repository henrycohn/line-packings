module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21898 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21898_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21898Pattern row21898Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box21898_6_start : Option (Grid 12) := box21898_6_startRows.map Grid.ofRows
private theorem box21898_6_start_eq : (some (angleStart row21898Pattern row21898Cuts (206004498580110, 206373934487043))) = box21898_6_start := by decide +kernel

private def box21898_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_6_start.bind (run row21898Orientation.signs 7 0x5371b3a5ba857385857173519460))).map Grid.toRows)
private def box21898_6_gram0_run0 : Option (Grid 12) := box21898_6_gram0_run0Rows.map Grid.ofRows
private theorem box21898_6_gram0_run0_eq : (box21898_6_start.bind (run row21898Orientation.signs 7 0x5371b3a5ba857385857173519460)) = box21898_6_gram0_run0 := by decide +kernel

private theorem box21898_6_gram0_run : box21898_6_start.bind (run row21898Orientation.signs 7 0x5371b3a5ba857385857173519460) = box21898_6_gram0_run0 :=
  box21898_6_gram0_run0_eq

private def box21898_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_6_gram0_run0 0 0 2 4 (-99326558114357) false).map Grid.toRows)
private def box21898_6_gram0_left : Option (Grid 12) := box21898_6_gram0_leftRows.map Grid.ofRows
private theorem box21898_6_gram0_left_eq : splitChild? row21898Orientation.signs box21898_6_gram0_run0 0 0 2 4 (-99326558114357) false = box21898_6_gram0_left := by decide +kernel

private def box21898_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_6_gram0_run0 0 0 2 4 (-99326558114357) true).map Grid.toRows)
private def box21898_6_gram0_right : Option (Grid 12) := box21898_6_gram0_rightRows.map Grid.ofRows
private theorem box21898_6_gram0_right_eq : splitChild? row21898Orientation.signs box21898_6_gram0_run0 0 0 2 4 (-99326558114357) true = box21898_6_gram0_right := by decide +kernel

private def box21898_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_6_gram0_left.bind (run row21898Orientation.signs 26 0x21303210b4a52153543221303210b17542a32153b781435121303210b1752153543121303210215363a243a2b781213054203210))).map Grid.toRows)
private def box21898_6_gram1_run0 : Option (Grid 12) := box21898_6_gram1_run0Rows.map Grid.ofRows
private theorem box21898_6_gram1_run0_eq : (box21898_6_gram0_left.bind (run row21898Orientation.signs 26 0x21303210b4a52153543221303210b17542a32153b781435121303210b1752153543121303210215363a243a2b781213054203210)) = box21898_6_gram1_run0 := by decide +kernel

private theorem box21898_6_gram1_run : box21898_6_gram0_left.bind (run row21898Orientation.signs 26 0x21303210b4a52153543221303210b17542a32153b781435121303210b1752153543121303210215363a243a2b781213054203210) = box21898_6_gram1_run0 :=
  box21898_6_gram1_run0_eq

private def box21898_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_6_gram1_run0 0 0 1 2 (81301086813516) false).map Grid.toRows)
private def box21898_6_gram1_left : Option (Grid 12) := box21898_6_gram1_leftRows.map Grid.ofRows
private theorem box21898_6_gram1_left_eq : splitChild? row21898Orientation.signs box21898_6_gram1_run0 0 0 1 2 (81301086813516) false = box21898_6_gram1_left := by decide +kernel

private def box21898_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_6_gram1_run0 0 0 1 2 (81301086813516) true).map Grid.toRows)
private def box21898_6_gram1_right : Option (Grid 12) := box21898_6_gram1_rightRows.map Grid.ofRows
private theorem box21898_6_gram1_right_eq : splitChild? row21898Orientation.signs box21898_6_gram1_run0 0 0 1 2 (81301086813516) true = box21898_6_gram1_right := by decide +kernel

private def box21898_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_6_gram1_left.bind (run row21898Orientation.signs 32 0x43624231321063b9b3a5b674215376a263a243a25321b4903210a7b8a3b8a2b5b4a5b3a5ba85b2832153b352b052a732b781857182714351b2515421532150213210a3b8a2b5b3a5b1a57385b17571a4b2832153b352a7327532a1328271b25132515321))).map Grid.toRows)
private def box21898_6_gram2_run0 : Option (Grid 12) := box21898_6_gram2_run0Rows.map Grid.ofRows
private theorem box21898_6_gram2_run0_eq : (box21898_6_gram1_left.bind (run row21898Orientation.signs 32 0x43624231321063b9b3a5b674215376a263a243a25321b4903210a7b8a3b8a2b5b4a5b3a5ba85b2832153b352b052a732b781857182714351b2515421532150213210a3b8a2b5b3a5b1a57385b17571a4b2832153b352a7327532a1328271b25132515321)) = box21898_6_gram2_run0 := by decide +kernel

private def box21898_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_6_gram2_run0.bind (run row21898Orientation.signs 18 0x43624231321063b9b3a5b674215376a263a243a25321b4903210a7b8a3b8a2b5b4a5b3a5))).map Grid.toRows)
private def box21898_6_gram2_run32 : Option (Grid 12) := box21898_6_gram2_run32Rows.map Grid.ofRows
private theorem box21898_6_gram2_run32_eq : (box21898_6_gram2_run0.bind (run row21898Orientation.signs 18 0x43624231321063b9b3a5b674215376a263a243a25321b4903210a7b8a3b8a2b5b4a5b3a5)) = box21898_6_gram2_run32 := by decide +kernel

private theorem box21898_6_gram2_run : box21898_6_gram1_left.bind (run row21898Orientation.signs 50 0x43624231321063b9b3a5b674215376a263a243a25321b4903210a7b8a3b8a2b5b4a5b3a5ba85b2832153b352b052a732b781857182714351b2515421532150213210a3b8a2b5b3a5b1a57385b17571a4b2832153b352a7327532a1328271b25132515321) = box21898_6_gram2_run32 :=
  run_from_eq row21898Orientation.signs 32 18 0x43624231321063b9b3a5b674215376a263a243a25321b4903210a7b8a3b8a2b5b4a5b3a5ba85b2832153b352b052a732b781857182714351b2515421532150213210a3b8a2b5b3a5b1a57385b17571a4b2832153b352a7327532a1328271b25132515321 box21898_6_gram2_run0_eq (box21898_6_gram2_run32_eq)

def box21898_6_gram2 : Tree 12 := .close 50 0x43624231321063b9b3a5b674215376a263a243a25321b4903210a7b8a3b8a2b5b4a5b3a5ba85b2832153b352b052a732b781857182714351b2515421532150213210a3b8a2b5b3a5b1a57385b17571a4b2832153b352a7327532a1328271b25132515321
private theorem box21898_6_gram2_checked : box21898_6_gram2.checkToFrom row21898Orientation.signs (fun _ => false) box21898_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box21898_6_gram2_run (by decide +kernel)

private def box21898_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_6_gram1_right.bind (run row21898Orientation.signs 32 0xa0b6b0a6b096b075b065b674a674706465a3b693b493a043657263726072a762b352b0527642a0427042a7327532b2517051534142314031542173214321502121303210))).map Grid.toRows)
private def box21898_6_gram3_run0 : Option (Grid 12) := box21898_6_gram3_run0Rows.map Grid.ofRows
private theorem box21898_6_gram3_run0_eq : (box21898_6_gram1_right.bind (run row21898Orientation.signs 32 0xa0b6b0a6b096b075b065b674a674706465a3b693b493a043657263726072a762b352b0527642a0427042a7327532b2517051534142314031542173214321502121303210)) = box21898_6_gram3_run0 := by decide +kernel

private def box21898_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_6_gram3_run0.bind (run row21898Orientation.signs 2 0xa0b6b0a6))).map Grid.toRows)
private def box21898_6_gram3_run32 : Option (Grid 12) := box21898_6_gram3_run32Rows.map Grid.ofRows
private theorem box21898_6_gram3_run32_eq : (box21898_6_gram3_run0.bind (run row21898Orientation.signs 2 0xa0b6b0a6)) = box21898_6_gram3_run32 := by decide +kernel

private theorem box21898_6_gram3_run : box21898_6_gram1_right.bind (run row21898Orientation.signs 34 0xa0b6b0a6b096b075b065b674a674706465a3b693b493a043657263726072a762b352b0527642a0427042a7327532b2517051534142314031542173214321502121303210) = box21898_6_gram3_run32 :=
  run_from_eq row21898Orientation.signs 32 2 0xa0b6b0a6b096b075b065b674a674706465a3b693b493a043657263726072a762b352b0527642a0427042a7327532b2517051534142314031542173214321502121303210 box21898_6_gram3_run0_eq (box21898_6_gram3_run32_eq)

def box21898_6_gram3 : Tree 12 := .close 34 0xa0b6b0a6b096b075b065b674a674706465a3b693b493a043657263726072a762b352b0527642a0427042a7327532b2517051534142314031542173214321502121303210
private theorem box21898_6_gram3_checked : box21898_6_gram3.checkToFrom row21898Orientation.signs (fun _ => false) box21898_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box21898_6_gram3_run (by decide +kernel)

def box21898_6_gram1 : Tree 12 := .split 26 0x21303210b4a52153543221303210b17542a32153b781435121303210b1752153543121303210215363a243a2b781213054203210 1 2 (81301086813516) box21898_6_gram2 box21898_6_gram3
private theorem box21898_6_gram1_checked : box21898_6_gram1.checkToFrom row21898Orientation.signs (fun _ => false) box21898_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box21898_6_gram1_run box21898_6_gram1_left_eq box21898_6_gram1_right_eq box21898_6_gram2_checked box21898_6_gram3_checked

private def box21898_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_6_gram0_right.bind (run row21898Orientation.signs 11 0x21303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21898_6_gram4_run0 : Option (Grid 12) := box21898_6_gram4_run0Rows.map Grid.ofRows
private theorem box21898_6_gram4_run0_eq : (box21898_6_gram0_right.bind (run row21898Orientation.signs 11 0x21303210215321303210215321303210215321303210)) = box21898_6_gram4_run0 := by decide +kernel

private theorem box21898_6_gram4_run : box21898_6_gram0_right.bind (run row21898Orientation.signs 11 0x21303210215321303210215321303210215321303210) = box21898_6_gram4_run0 :=
  box21898_6_gram4_run0_eq

private def box21898_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_6_gram4_run0 0 0 2 4 (-59695333100168) false).map Grid.toRows)
private def box21898_6_gram4_left : Option (Grid 12) := box21898_6_gram4_leftRows.map Grid.ofRows
private theorem box21898_6_gram4_left_eq : splitChild? row21898Orientation.signs box21898_6_gram4_run0 0 0 2 4 (-59695333100168) false = box21898_6_gram4_left := by decide +kernel

private def box21898_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_6_gram4_run0 0 0 2 4 (-59695333100168) true).map Grid.toRows)
private def box21898_6_gram4_right : Option (Grid 12) := box21898_6_gram4_rightRows.map Grid.ofRows
private theorem box21898_6_gram4_right_eq : splitChild? row21898Orientation.signs box21898_6_gram4_run0 0 0 2 4 (-59695333100168) true = box21898_6_gram4_right := by decide +kernel

private def box21898_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_6_gram4_left.bind (run row21898Orientation.signs 2 0x43a27642))).map Grid.toRows)
private def box21898_6_gram5_run0 : Option (Grid 12) := box21898_6_gram5_run0Rows.map Grid.ofRows
private theorem box21898_6_gram5_run0_eq : (box21898_6_gram4_left.bind (run row21898Orientation.signs 2 0x43a27642)) = box21898_6_gram5_run0 := by decide +kernel

private theorem box21898_6_gram5_run : box21898_6_gram4_left.bind (run row21898Orientation.signs 2 0x43a27642) = box21898_6_gram5_run0 :=
  box21898_6_gram5_run0_eq

private def box21898_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_6_gram5_run0 0 0 1 2 (81301086813516) false).map Grid.toRows)
private def box21898_6_gram5_left : Option (Grid 12) := box21898_6_gram5_leftRows.map Grid.ofRows
private theorem box21898_6_gram5_left_eq : splitChild? row21898Orientation.signs box21898_6_gram5_run0 0 0 1 2 (81301086813516) false = box21898_6_gram5_left := by decide +kernel

private def box21898_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_6_gram5_run0 0 0 1 2 (81301086813516) true).map Grid.toRows)
private def box21898_6_gram5_right : Option (Grid 12) := box21898_6_gram5_rightRows.map Grid.ofRows
private theorem box21898_6_gram5_right_eq : splitChild? row21898Orientation.signs box21898_6_gram5_run0 0 0 1 2 (81301086813516) true = box21898_6_gram5_right := by decide +kernel

private def box21898_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_6_gram5_left.bind (run row21898Orientation.signs 32 0x63b9b6a563a2b3526532b25163b9a3b8a2b5b1a5b674b283b352a142b251b49094603210a2b5b4a5b1a5b175b2832153b052a1427532a132b7818271b2514051543154215321432150213210a3b8a2b5b3a5b1a5b17565a3b28321536372b352a142a1328271b25132515321))).map Grid.toRows)
private def box21898_6_gram6_run0 : Option (Grid 12) := box21898_6_gram6_run0Rows.map Grid.ofRows
private theorem box21898_6_gram6_run0_eq : (box21898_6_gram5_left.bind (run row21898Orientation.signs 32 0x63b9b6a563a2b3526532b25163b9a3b8a2b5b1a5b674b283b352a142b251b49094603210a2b5b4a5b1a5b175b2832153b052a1427532a132b7818271b2514051543154215321432150213210a3b8a2b5b3a5b1a5b17565a3b28321536372b352a142a1328271b25132515321)) = box21898_6_gram6_run0 := by decide +kernel

private def box21898_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_6_gram6_run0.bind (run row21898Orientation.signs 22 0x63b9b6a563a2b3526532b25163b9a3b8a2b5b1a5b674b283b352a142b251b49094603210a2b5b4a5b1a5b175))).map Grid.toRows)
private def box21898_6_gram6_run32 : Option (Grid 12) := box21898_6_gram6_run32Rows.map Grid.ofRows
private theorem box21898_6_gram6_run32_eq : (box21898_6_gram6_run0.bind (run row21898Orientation.signs 22 0x63b9b6a563a2b3526532b25163b9a3b8a2b5b1a5b674b283b352a142b251b49094603210a2b5b4a5b1a5b175)) = box21898_6_gram6_run32 := by decide +kernel

private theorem box21898_6_gram6_run : box21898_6_gram5_left.bind (run row21898Orientation.signs 54 0x63b9b6a563a2b3526532b25163b9a3b8a2b5b1a5b674b283b352a142b251b49094603210a2b5b4a5b1a5b175b2832153b052a1427532a132b7818271b2514051543154215321432150213210a3b8a2b5b3a5b1a5b17565a3b28321536372b352a142a1328271b25132515321) = box21898_6_gram6_run32 :=
  run_from_eq row21898Orientation.signs 32 22 0x63b9b6a563a2b3526532b25163b9a3b8a2b5b1a5b674b283b352a142b251b49094603210a2b5b4a5b1a5b175b2832153b052a1427532a132b7818271b2514051543154215321432150213210a3b8a2b5b3a5b1a5b17565a3b28321536372b352a142a1328271b25132515321 box21898_6_gram6_run0_eq (box21898_6_gram6_run32_eq)

def box21898_6_gram6 : Tree 12 := .close 54 0x63b9b6a563a2b3526532b25163b9a3b8a2b5b1a5b674b283b352a142b251b49094603210a2b5b4a5b1a5b175b2832153b052a1427532a132b7818271b2514051543154215321432150213210a3b8a2b5b3a5b1a5b17565a3b28321536372b352a142a1328271b25132515321
private theorem box21898_6_gram6_checked : box21898_6_gram6.checkToFrom row21898Orientation.signs (fun _ => false) box21898_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box21898_6_gram6_run (by decide +kernel)

private def box21898_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_6_gram5_right.bind (run row21898Orientation.signs 32 0xa3b9a9b8a3b8b3a6b396b674a67498a36372a732b7817321b690b490a960946021303210a9b8a3b8b7a8b4a5b375b175a674b69363726072b352b052a7327532543281327032b7815371b251a051542173214321b021502121303210a3b8b7a8b1a5b375b17571a4b283b352b052a7327532a1328271b2517321502121303210))).map Grid.toRows)
private def box21898_6_gram7_run0 : Option (Grid 12) := box21898_6_gram7_run0Rows.map Grid.ofRows
private theorem box21898_6_gram7_run0_eq : (box21898_6_gram5_right.bind (run row21898Orientation.signs 32 0xa3b9a9b8a3b8b3a6b396b674a67498a36372a732b7817321b690b490a960946021303210a9b8a3b8b7a8b4a5b375b175a674b69363726072b352b052a7327532543281327032b7815371b251a051542173214321b021502121303210a3b8b7a8b1a5b375b17571a4b283b352b052a7327532a1328271b2517321502121303210)) = box21898_6_gram7_run0 := by decide +kernel

private def box21898_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_6_gram7_run0.bind (run row21898Orientation.signs 32 0xa3b9a9b8a3b8b3a6b396b674a67498a36372a732b7817321b690b490a960946021303210a9b8a3b8b7a8b4a5b375b175a674b69363726072b352b052a7327532))).map Grid.toRows)
private def box21898_6_gram7_run32 : Option (Grid 12) := box21898_6_gram7_run32Rows.map Grid.ofRows
private theorem box21898_6_gram7_run32_eq : (box21898_6_gram7_run0.bind (run row21898Orientation.signs 32 0xa3b9a9b8a3b8b3a6b396b674a67498a36372a732b7817321b690b490a960946021303210a9b8a3b8b7a8b4a5b375b175a674b69363726072b352b052a7327532)) = box21898_6_gram7_run32 := by decide +kernel

private theorem box21898_6_gram7_run : box21898_6_gram5_right.bind (run row21898Orientation.signs 64 0xa3b9a9b8a3b8b3a6b396b674a67498a36372a732b7817321b690b490a960946021303210a9b8a3b8b7a8b4a5b375b175a674b69363726072b352b052a7327532543281327032b7815371b251a051542173214321b021502121303210a3b8b7a8b1a5b375b17571a4b283b352b052a7327532a1328271b2517321502121303210) = box21898_6_gram7_run32 :=
  run_from_eq row21898Orientation.signs 32 32 0xa3b9a9b8a3b8b3a6b396b674a67498a36372a732b7817321b690b490a960946021303210a9b8a3b8b7a8b4a5b375b175a674b69363726072b352b052a7327532543281327032b7815371b251a051542173214321b021502121303210a3b8b7a8b1a5b375b17571a4b283b352b052a7327532a1328271b2517321502121303210 box21898_6_gram7_run0_eq (box21898_6_gram7_run32_eq)

def box21898_6_gram7 : Tree 12 := .close 64 0xa3b9a9b8a3b8b3a6b396b674a67498a36372a732b7817321b690b490a960946021303210a9b8a3b8b7a8b4a5b375b175a674b69363726072b352b052a7327532543281327032b7815371b251a051542173214321b021502121303210a3b8b7a8b1a5b375b17571a4b283b352b052a7327532a1328271b2517321502121303210
private theorem box21898_6_gram7_checked : box21898_6_gram7.checkToFrom row21898Orientation.signs (fun _ => false) box21898_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box21898_6_gram7_run (by decide +kernel)

def box21898_6_gram5 : Tree 12 := .split 2 0x43a27642 1 2 (81301086813516) box21898_6_gram6 box21898_6_gram7
private theorem box21898_6_gram5_checked : box21898_6_gram5.checkToFrom row21898Orientation.signs (fun _ => false) box21898_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box21898_6_gram5_run box21898_6_gram5_left_eq box21898_6_gram5_right_eq box21898_6_gram6_checked box21898_6_gram7_checked

private def box21898_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_6_gram4_right.bind (run row21898Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21898_6_gram8_run0 : Option (Grid 12) := box21898_6_gram8_run0Rows.map Grid.ofRows
private theorem box21898_6_gram8_run0_eq : (box21898_6_gram4_right.bind (run row21898Orientation.signs 1 0x7642)) = box21898_6_gram8_run0 := by decide +kernel

private theorem box21898_6_gram8_run : box21898_6_gram4_right.bind (run row21898Orientation.signs 1 0x7642) = box21898_6_gram8_run0 :=
  box21898_6_gram8_run0_eq

def box21898_6_gram8 : Tree 12 := .close 1 0x7642
private theorem box21898_6_gram8_checked : box21898_6_gram8.checkToFrom row21898Orientation.signs (fun _ => false) box21898_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box21898_6_gram8_run (by decide +kernel)

def box21898_6_gram4 : Tree 12 := .split 11 0x21303210215321303210215321303210215321303210 2 4 (-59695333100168) box21898_6_gram5 box21898_6_gram8
private theorem box21898_6_gram4_checked : box21898_6_gram4.checkToFrom row21898Orientation.signs (fun _ => false) box21898_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21898_6_gram4_run box21898_6_gram4_left_eq box21898_6_gram4_right_eq box21898_6_gram5_checked box21898_6_gram8_checked

def box21898_6_gram0 : Tree 12 := .split 7 0x5371b3a5ba857385857173519460 2 4 (-99326558114357) box21898_6_gram1 box21898_6_gram4
private theorem box21898_6_gram0_checked : box21898_6_gram0.checkToFrom row21898Orientation.signs (fun _ => false) box21898_6_start = true :=
  Tree.checkToFrom_split_eq box21898_6_gram0_run box21898_6_gram0_left_eq box21898_6_gram0_right_eq box21898_6_gram1_checked box21898_6_gram4_checked

def box21898_6 : CoherenceTree 12 := .box box21898_6_gram0

theorem box21898_6_checked : box21898_6.withAngles row21898Pattern row21898Orientation.signs row21898Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21898Pattern) (s := row21898Orientation.signs) (cuts := row21898Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box21898_6_gram0)
    box21898_6_start_eq box21898_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
