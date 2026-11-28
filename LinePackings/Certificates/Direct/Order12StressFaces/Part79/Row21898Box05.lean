module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21898 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21898_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21898Pattern row21898Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box21898_5_start : Option (Grid 12) := box21898_5_startRows.map Grid.ofRows
private theorem box21898_5_start_eq : (some (angleStart row21898Pattern row21898Cuts (205635062673177, 206004498580110))) = box21898_5_start := by decide +kernel

private def box21898_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_5_start.bind (run row21898Orientation.signs 7 0xb3a5b175ba85b781857153717351))).map Grid.toRows)
private def box21898_5_gram0_run0 : Option (Grid 12) := box21898_5_gram0_run0Rows.map Grid.ofRows
private theorem box21898_5_gram0_run0_eq : (box21898_5_start.bind (run row21898Orientation.signs 7 0xb3a5b175ba85b781857153717351)) = box21898_5_gram0_run0 := by decide +kernel

private theorem box21898_5_gram0_run : box21898_5_start.bind (run row21898Orientation.signs 7 0xb3a5b175ba85b781857153717351) = box21898_5_gram0_run0 :=
  box21898_5_gram0_run0_eq

private def box21898_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_5_gram0_run0 0 0 2 4 (-99730352248978) false).map Grid.toRows)
private def box21898_5_gram0_left : Option (Grid 12) := box21898_5_gram0_leftRows.map Grid.ofRows
private theorem box21898_5_gram0_left_eq : splitChild? row21898Orientation.signs box21898_5_gram0_run0 0 0 2 4 (-99730352248978) false = box21898_5_gram0_left := by decide +kernel

private def box21898_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_5_gram0_run0 0 0 2 4 (-99730352248978) true).map Grid.toRows)
private def box21898_5_gram0_right : Option (Grid 12) := box21898_5_gram0_rightRows.map Grid.ofRows
private theorem box21898_5_gram0_right_eq : splitChild? row21898Orientation.signs box21898_5_gram0_run0 0 0 2 4 (-99730352248978) true = box21898_5_gram0_right := by decide +kernel

private def box21898_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_5_gram0_left.bind (run row21898Orientation.signs 13 0xa14221533210215321303210215321303210215343a221303210))).map Grid.toRows)
private def box21898_5_gram1_run0 : Option (Grid 12) := box21898_5_gram1_run0Rows.map Grid.ofRows
private theorem box21898_5_gram1_run0_eq : (box21898_5_gram0_left.bind (run row21898Orientation.signs 13 0xa14221533210215321303210215321303210215343a221303210)) = box21898_5_gram1_run0 := by decide +kernel

private theorem box21898_5_gram1_run : box21898_5_gram0_left.bind (run row21898Orientation.signs 13 0xa14221533210215321303210215321303210215343a221303210) = box21898_5_gram1_run0 :=
  box21898_5_gram1_run0_eq

private def box21898_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_5_gram1_run0 0 0 1 2 (80498044321221) false).map Grid.toRows)
private def box21898_5_gram1_left : Option (Grid 12) := box21898_5_gram1_leftRows.map Grid.ofRows
private theorem box21898_5_gram1_left_eq : splitChild? row21898Orientation.signs box21898_5_gram1_run0 0 0 1 2 (80498044321221) false = box21898_5_gram1_left := by decide +kernel

private def box21898_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_5_gram1_run0 0 0 1 2 (80498044321221) true).map Grid.toRows)
private def box21898_5_gram1_right : Option (Grid 12) := box21898_5_gram1_rightRows.map Grid.ofRows
private theorem box21898_5_gram1_right_eq : splitChild? row21898Orientation.signs box21898_5_gram1_run0 0 0 1 2 (80498044321221) true = box21898_5_gram1_right := by decide +kernel

private def box21898_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_5_gram1_left.bind (run row21898Orientation.signs 32 0xa3b6b3a6b396b6a5ba65a67476536372a7627642a73265325321b690321063b9a3b84296a2b5b3a5ba85926465a392a3b283215363a2b352b05285718271b251532194b0b6a0b490a9403210a9b8a3b8a2b5b4a5b3a5b1a5ba85b17571a498a3b693b2832153b352b052a0427532a13285718271b251a051543142314031542153215021a96094603210a9b8a3b8a2b5b3a5b1a5ba85b17571a4b283215363a243a2b352a142a132b781857182714351b251a05140315421532150213210a3b8a2b5b3a5b1a5b17571a4b2832153b352a7327532a13282714351b251325154215321))).map Grid.toRows)
private def box21898_5_gram2_run0 : Option (Grid 12) := box21898_5_gram2_run0Rows.map Grid.ofRows
private theorem box21898_5_gram2_run0_eq : (box21898_5_gram1_left.bind (run row21898Orientation.signs 32 0xa3b6b3a6b396b6a5ba65a67476536372a7627642a73265325321b690321063b9a3b84296a2b5b3a5ba85926465a392a3b283215363a2b352b05285718271b251532194b0b6a0b490a9403210a9b8a3b8a2b5b4a5b3a5b1a5ba85b17571a498a3b693b2832153b352b052a0427532a13285718271b251a051543142314031542153215021a96094603210a9b8a3b8a2b5b3a5b1a5ba85b17571a4b283215363a243a2b352a142a132b781857182714351b251a05140315421532150213210a3b8a2b5b3a5b1a5b17571a4b2832153b352a7327532a13282714351b251325154215321)) = box21898_5_gram2_run0 := by decide +kernel

private def box21898_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_5_gram2_run0.bind (run row21898Orientation.signs 32 0xa3b6b3a6b396b6a5ba65a67476536372a7627642a73265325321b690321063b9a3b84296a2b5b3a5ba85926465a392a3b283215363a2b352b05285718271b251532194b0b6a0b490a9403210a9b8a3b8a2b5b4a5b3a5b1a5ba85b17571a498a3b693b2832153b352b052a0427532a13285718271b251a051543142314031542153215021a96094603210a9b8a3b8a2b5b3a5b1a5ba85b17571a4b283215363a243a2))).map Grid.toRows)
private def box21898_5_gram2_run32 : Option (Grid 12) := box21898_5_gram2_run32Rows.map Grid.ofRows
private theorem box21898_5_gram2_run32_eq : (box21898_5_gram2_run0.bind (run row21898Orientation.signs 32 0xa3b6b3a6b396b6a5ba65a67476536372a7627642a73265325321b690321063b9a3b84296a2b5b3a5ba85926465a392a3b283215363a2b352b05285718271b251532194b0b6a0b490a9403210a9b8a3b8a2b5b4a5b3a5b1a5ba85b17571a498a3b693b2832153b352b052a0427532a13285718271b251a051543142314031542153215021a96094603210a9b8a3b8a2b5b3a5b1a5ba85b17571a4b283215363a243a2)) = box21898_5_gram2_run32 := by decide +kernel

private def box21898_5_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_5_gram2_run32.bind (run row21898Orientation.signs 32 0xa3b6b3a6b396b6a5ba65a67476536372a7627642a73265325321b690321063b9a3b84296a2b5b3a5ba85926465a392a3b283215363a2b352b05285718271b251532194b0b6a0b490a9403210a9b8a3b8a2b5b4a5b3a5b1a5ba85b17571a498a3b693))).map Grid.toRows)
private def box21898_5_gram2_run64 : Option (Grid 12) := box21898_5_gram2_run64Rows.map Grid.ofRows
private theorem box21898_5_gram2_run64_eq : (box21898_5_gram2_run32.bind (run row21898Orientation.signs 32 0xa3b6b3a6b396b6a5ba65a67476536372a7627642a73265325321b690321063b9a3b84296a2b5b3a5ba85926465a392a3b283215363a2b352b05285718271b251532194b0b6a0b490a9403210a9b8a3b8a2b5b4a5b3a5b1a5ba85b17571a498a3b693)) = box21898_5_gram2_run64 := by decide +kernel

private def box21898_5_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_5_gram2_run64.bind (run row21898Orientation.signs 17 0xa3b6b3a6b396b6a5ba65a67476536372a7627642a73265325321b690321063b9a3b8))).map Grid.toRows)
private def box21898_5_gram2_run96 : Option (Grid 12) := box21898_5_gram2_run96Rows.map Grid.ofRows
private theorem box21898_5_gram2_run96_eq : (box21898_5_gram2_run64.bind (run row21898Orientation.signs 17 0xa3b6b3a6b396b6a5ba65a67476536372a7627642a73265325321b690321063b9a3b8)) = box21898_5_gram2_run96 := by decide +kernel

private theorem box21898_5_gram2_run : box21898_5_gram1_left.bind (run row21898Orientation.signs 113 0xa3b6b3a6b396b6a5ba65a67476536372a7627642a73265325321b690321063b9a3b84296a2b5b3a5ba85926465a392a3b283215363a2b352b05285718271b251532194b0b6a0b490a9403210a9b8a3b8a2b5b4a5b3a5b1a5ba85b17571a498a3b693b2832153b352b052a0427532a13285718271b251a051543142314031542153215021a96094603210a9b8a3b8a2b5b3a5b1a5ba85b17571a4b283215363a243a2b352a142a132b781857182714351b251a05140315421532150213210a3b8a2b5b3a5b1a5b17571a4b2832153b352a7327532a13282714351b251325154215321) = box21898_5_gram2_run96 :=
  run_from_eq row21898Orientation.signs 32 81 0xa3b6b3a6b396b6a5ba65a67476536372a7627642a73265325321b690321063b9a3b84296a2b5b3a5ba85926465a392a3b283215363a2b352b05285718271b251532194b0b6a0b490a9403210a9b8a3b8a2b5b4a5b3a5b1a5ba85b17571a498a3b693b2832153b352b052a0427532a13285718271b251a051543142314031542153215021a96094603210a9b8a3b8a2b5b3a5b1a5ba85b17571a4b283215363a243a2b352a142a132b781857182714351b251a05140315421532150213210a3b8a2b5b3a5b1a5b17571a4b2832153b352a7327532a13282714351b251325154215321 box21898_5_gram2_run0_eq (run_from_eq row21898Orientation.signs 32 49 0xa3b6b3a6b396b6a5ba65a67476536372a7627642a73265325321b690321063b9a3b84296a2b5b3a5ba85926465a392a3b283215363a2b352b05285718271b251532194b0b6a0b490a9403210a9b8a3b8a2b5b4a5b3a5b1a5ba85b17571a498a3b693b2832153b352b052a0427532a13285718271b251a051543142314031542153215021a96094603210a9b8a3b8a2b5b3a5b1a5ba85b17571a4b283215363a243a2 box21898_5_gram2_run32_eq (run_from_eq row21898Orientation.signs 32 17 0xa3b6b3a6b396b6a5ba65a67476536372a7627642a73265325321b690321063b9a3b84296a2b5b3a5ba85926465a392a3b283215363a2b352b05285718271b251532194b0b6a0b490a9403210a9b8a3b8a2b5b4a5b3a5b1a5ba85b17571a498a3b693 box21898_5_gram2_run64_eq (box21898_5_gram2_run96_eq)))

def box21898_5_gram2 : Tree 12 := .close 113 0xa3b6b3a6b396b6a5ba65a67476536372a7627642a73265325321b690321063b9a3b84296a2b5b3a5ba85926465a392a3b283215363a2b352b05285718271b251532194b0b6a0b490a9403210a9b8a3b8a2b5b4a5b3a5b1a5ba85b17571a498a3b693b2832153b352b052a0427532a13285718271b251a051543142314031542153215021a96094603210a9b8a3b8a2b5b3a5b1a5ba85b17571a4b283215363a243a2b352a142a132b781857182714351b251a05140315421532150213210a3b8a2b5b3a5b1a5b17571a4b2832153b352a7327532a13282714351b251325154215321
private theorem box21898_5_gram2_checked : box21898_5_gram2.checkToFrom row21898Orientation.signs (fun _ => false) box21898_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box21898_5_gram2_run (by decide +kernel)

private def box21898_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_5_gram1_right.bind (run row21898Orientation.signs 16 0x63b9b6a8a674867486a284a276426342a7328432827182314231432121303210))).map Grid.toRows)
private def box21898_5_gram3_run0 : Option (Grid 12) := box21898_5_gram3_run0Rows.map Grid.ofRows
private theorem box21898_5_gram3_run0_eq : (box21898_5_gram1_right.bind (run row21898Orientation.signs 16 0x63b9b6a8a674867486a284a276426342a7328432827182314231432121303210)) = box21898_5_gram3_run0 := by decide +kernel

private theorem box21898_5_gram3_run : box21898_5_gram1_right.bind (run row21898Orientation.signs 16 0x63b9b6a8a674867486a284a276426342a7328432827182314231432121303210) = box21898_5_gram3_run0 :=
  box21898_5_gram3_run0_eq

def box21898_5_gram3 : Tree 12 := .close 16 0x63b9b6a8a674867486a284a276426342a7328432827182314231432121303210
private theorem box21898_5_gram3_checked : box21898_5_gram3.checkToFrom row21898Orientation.signs (fun _ => false) box21898_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box21898_5_gram3_run (by decide +kernel)

def box21898_5_gram1 : Tree 12 := .split 13 0xa14221533210215321303210215321303210215343a221303210 1 2 (80498044321221) box21898_5_gram2 box21898_5_gram3
private theorem box21898_5_gram1_checked : box21898_5_gram1.checkToFrom row21898Orientation.signs (fun _ => false) box21898_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box21898_5_gram1_run box21898_5_gram1_left_eq box21898_5_gram1_right_eq box21898_5_gram2_checked box21898_5_gram3_checked

private def box21898_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_5_gram0_right.bind (run row21898Orientation.signs 11 0x21303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21898_5_gram4_run0 : Option (Grid 12) := box21898_5_gram4_run0Rows.map Grid.ofRows
private theorem box21898_5_gram4_run0_eq : (box21898_5_gram0_right.bind (run row21898Orientation.signs 11 0x21303210215321303210215321303210215321303210)) = box21898_5_gram4_run0 := by decide +kernel

private theorem box21898_5_gram4_run : box21898_5_gram0_right.bind (run row21898Orientation.signs 11 0x21303210215321303210215321303210215321303210) = box21898_5_gram4_run0 :=
  box21898_5_gram4_run0_eq

private def box21898_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_5_gram4_run0 0 0 2 4 (-59356953243332) false).map Grid.toRows)
private def box21898_5_gram4_left : Option (Grid 12) := box21898_5_gram4_leftRows.map Grid.ofRows
private theorem box21898_5_gram4_left_eq : splitChild? row21898Orientation.signs box21898_5_gram4_run0 0 0 2 4 (-59356953243332) false = box21898_5_gram4_left := by decide +kernel

private def box21898_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_5_gram4_run0 0 0 2 4 (-59356953243332) true).map Grid.toRows)
private def box21898_5_gram4_right : Option (Grid 12) := box21898_5_gram4_rightRows.map Grid.ofRows
private theorem box21898_5_gram4_right_eq : splitChild? row21898Orientation.signs box21898_5_gram4_run0 0 0 2 4 (-59356953243332) true = box21898_5_gram4_right := by decide +kernel

private def box21898_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_5_gram4_left.bind (run row21898Orientation.signs 2 0x43a27642))).map Grid.toRows)
private def box21898_5_gram5_run0 : Option (Grid 12) := box21898_5_gram5_run0Rows.map Grid.ofRows
private theorem box21898_5_gram5_run0_eq : (box21898_5_gram4_left.bind (run row21898Orientation.signs 2 0x43a27642)) = box21898_5_gram5_run0 := by decide +kernel

private theorem box21898_5_gram5_run : box21898_5_gram4_left.bind (run row21898Orientation.signs 2 0x43a27642) = box21898_5_gram5_run0 :=
  box21898_5_gram5_run0_eq

private def box21898_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_5_gram5_run0 0 0 1 2 (80498044321221) false).map Grid.toRows)
private def box21898_5_gram5_left : Option (Grid 12) := box21898_5_gram5_leftRows.map Grid.ofRows
private theorem box21898_5_gram5_left_eq : splitChild? row21898Orientation.signs box21898_5_gram5_run0 0 0 1 2 (80498044321221) false = box21898_5_gram5_left := by decide +kernel

private def box21898_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_5_gram5_run0 0 0 1 2 (80498044321221) true).map Grid.toRows)
private def box21898_5_gram5_right : Option (Grid 12) := box21898_5_gram5_rightRows.map Grid.ofRows
private theorem box21898_5_gram5_right_eq : splitChild? row21898Orientation.signs box21898_5_gram5_run0 0 0 1 2 (80498044321221) true = box21898_5_gram5_right := by decide +kernel

private def box21898_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_5_gram5_left.bind (run row21898Orientation.signs 32 0x63b9b6a563a2b3526532b251321063b9a3b8a2b5b1a5b67465a3b2832153b352a142a132b7818271b2515321b49094603210a2b5b4a5b1a554a3b2832153b052a142a132b2718271b2513251405154315421532143215021))).map Grid.toRows)
private def box21898_5_gram6_run0 : Option (Grid 12) := box21898_5_gram6_run0Rows.map Grid.ofRows
private theorem box21898_5_gram6_run0_eq : (box21898_5_gram5_left.bind (run row21898Orientation.signs 32 0x63b9b6a563a2b3526532b251321063b9a3b8a2b5b1a5b67465a3b2832153b352a142a132b7818271b2515321b49094603210a2b5b4a5b1a554a3b2832153b052a142a132b2718271b2513251405154315421532143215021)) = box21898_5_gram6_run0 := by decide +kernel

private def box21898_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_5_gram6_run0.bind (run row21898Orientation.signs 12 0x63b9b6a563a2b3526532b251321063b9a3b8a2b5b1a5b674))).map Grid.toRows)
private def box21898_5_gram6_run32 : Option (Grid 12) := box21898_5_gram6_run32Rows.map Grid.ofRows
private theorem box21898_5_gram6_run32_eq : (box21898_5_gram6_run0.bind (run row21898Orientation.signs 12 0x63b9b6a563a2b3526532b251321063b9a3b8a2b5b1a5b674)) = box21898_5_gram6_run32 := by decide +kernel

private theorem box21898_5_gram6_run : box21898_5_gram5_left.bind (run row21898Orientation.signs 44 0x63b9b6a563a2b3526532b251321063b9a3b8a2b5b1a5b67465a3b2832153b352a142a132b7818271b2515321b49094603210a2b5b4a5b1a554a3b2832153b052a142a132b2718271b2513251405154315421532143215021) = box21898_5_gram6_run32 :=
  run_from_eq row21898Orientation.signs 32 12 0x63b9b6a563a2b3526532b251321063b9a3b8a2b5b1a5b67465a3b2832153b352a142a132b7818271b2515321b49094603210a2b5b4a5b1a554a3b2832153b052a142a132b2718271b2513251405154315421532143215021 box21898_5_gram6_run0_eq (box21898_5_gram6_run32_eq)

def box21898_5_gram6 : Tree 12 := .close 44 0x63b9b6a563a2b3526532b251321063b9a3b8a2b5b1a5b67465a3b2832153b352a142a132b7818271b2515321b49094603210a2b5b4a5b1a554a3b2832153b052a142a132b2718271b2513251405154315421532143215021
private theorem box21898_5_gram6_checked : box21898_5_gram6.checkToFrom row21898Orientation.signs (fun _ => false) box21898_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box21898_5_gram6_run (by decide +kernel)

private def box21898_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_5_gram5_right.bind (run row21898Orientation.signs 32 0x63b9b3a6ba85b674a6746372a732b78185717321b690b490946021303210a3b8b7a8a2b5b4a57385b375b17571a46072b352b052a73275325432813270325371b251542173214321b02121303210b7a8b1a571a482a3b693b2836372b352b052a732a1328271b2517321502121303210))).map Grid.toRows)
private def box21898_5_gram7_run0 : Option (Grid 12) := box21898_5_gram7_run0Rows.map Grid.ofRows
private theorem box21898_5_gram7_run0_eq : (box21898_5_gram5_right.bind (run row21898Orientation.signs 32 0x63b9b3a6ba85b674a6746372a732b78185717321b690b490946021303210a3b8b7a8a2b5b4a57385b375b17571a46072b352b052a73275325432813270325371b251542173214321b02121303210b7a8b1a571a482a3b693b2836372b352b052a732a1328271b2517321502121303210)) = box21898_5_gram7_run0 := by decide +kernel

private def box21898_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_5_gram7_run0.bind (run row21898Orientation.signs 24 0x63b9b3a6ba85b674a6746372a732b78185717321b690b490946021303210a3b8b7a8a2b5b4a57385b375b17571a46072))).map Grid.toRows)
private def box21898_5_gram7_run32 : Option (Grid 12) := box21898_5_gram7_run32Rows.map Grid.ofRows
private theorem box21898_5_gram7_run32_eq : (box21898_5_gram7_run0.bind (run row21898Orientation.signs 24 0x63b9b3a6ba85b674a6746372a732b78185717321b690b490946021303210a3b8b7a8a2b5b4a57385b375b17571a46072)) = box21898_5_gram7_run32 := by decide +kernel

private theorem box21898_5_gram7_run : box21898_5_gram5_right.bind (run row21898Orientation.signs 56 0x63b9b3a6ba85b674a6746372a732b78185717321b690b490946021303210a3b8b7a8a2b5b4a57385b375b17571a46072b352b052a73275325432813270325371b251542173214321b02121303210b7a8b1a571a482a3b693b2836372b352b052a732a1328271b2517321502121303210) = box21898_5_gram7_run32 :=
  run_from_eq row21898Orientation.signs 32 24 0x63b9b3a6ba85b674a6746372a732b78185717321b690b490946021303210a3b8b7a8a2b5b4a57385b375b17571a46072b352b052a73275325432813270325371b251542173214321b02121303210b7a8b1a571a482a3b693b2836372b352b052a732a1328271b2517321502121303210 box21898_5_gram7_run0_eq (box21898_5_gram7_run32_eq)

def box21898_5_gram7 : Tree 12 := .close 56 0x63b9b3a6ba85b674a6746372a732b78185717321b690b490946021303210a3b8b7a8a2b5b4a57385b375b17571a46072b352b052a73275325432813270325371b251542173214321b02121303210b7a8b1a571a482a3b693b2836372b352b052a732a1328271b2517321502121303210
private theorem box21898_5_gram7_checked : box21898_5_gram7.checkToFrom row21898Orientation.signs (fun _ => false) box21898_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box21898_5_gram7_run (by decide +kernel)

def box21898_5_gram5 : Tree 12 := .split 2 0x43a27642 1 2 (80498044321221) box21898_5_gram6 box21898_5_gram7
private theorem box21898_5_gram5_checked : box21898_5_gram5.checkToFrom row21898Orientation.signs (fun _ => false) box21898_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box21898_5_gram5_run box21898_5_gram5_left_eq box21898_5_gram5_right_eq box21898_5_gram6_checked box21898_5_gram7_checked

private def box21898_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_5_gram4_right.bind (run row21898Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21898_5_gram8_run0 : Option (Grid 12) := box21898_5_gram8_run0Rows.map Grid.ofRows
private theorem box21898_5_gram8_run0_eq : (box21898_5_gram4_right.bind (run row21898Orientation.signs 1 0x7642)) = box21898_5_gram8_run0 := by decide +kernel

private theorem box21898_5_gram8_run : box21898_5_gram4_right.bind (run row21898Orientation.signs 1 0x7642) = box21898_5_gram8_run0 :=
  box21898_5_gram8_run0_eq

def box21898_5_gram8 : Tree 12 := .close 1 0x7642
private theorem box21898_5_gram8_checked : box21898_5_gram8.checkToFrom row21898Orientation.signs (fun _ => false) box21898_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box21898_5_gram8_run (by decide +kernel)

def box21898_5_gram4 : Tree 12 := .split 11 0x21303210215321303210215321303210215321303210 2 4 (-59356953243332) box21898_5_gram5 box21898_5_gram8
private theorem box21898_5_gram4_checked : box21898_5_gram4.checkToFrom row21898Orientation.signs (fun _ => false) box21898_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box21898_5_gram4_run box21898_5_gram4_left_eq box21898_5_gram4_right_eq box21898_5_gram5_checked box21898_5_gram8_checked

def box21898_5_gram0 : Tree 12 := .split 7 0xb3a5b175ba85b781857153717351 2 4 (-99730352248978) box21898_5_gram1 box21898_5_gram4
private theorem box21898_5_gram0_checked : box21898_5_gram0.checkToFrom row21898Orientation.signs (fun _ => false) box21898_5_start = true :=
  Tree.checkToFrom_split_eq box21898_5_gram0_run box21898_5_gram0_left_eq box21898_5_gram0_right_eq box21898_5_gram1_checked box21898_5_gram4_checked

def box21898_5 : CoherenceTree 12 := .box box21898_5_gram0

theorem box21898_5_checked : box21898_5.withAngles row21898Pattern row21898Orientation.signs row21898Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21898Pattern) (s := row21898Orientation.signs) (cuts := row21898Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box21898_5_gram0)
    box21898_5_start_eq box21898_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
