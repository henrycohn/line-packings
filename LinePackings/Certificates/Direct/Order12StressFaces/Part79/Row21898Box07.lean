module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21898 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21898_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21898Pattern row21898Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box21898_7_start : Option (Grid 12) := box21898_7_startRows.map Grid.ofRows
private theorem box21898_7_start_eq : (some (angleStart row21898Pattern row21898Cuts (206373934487043, 206743370393976))) = box21898_7_start := by decide +kernel

private def box21898_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_7_start.bind (run row21898Orientation.signs 5 0xb3a5ba85857153717351))).map Grid.toRows)
private def box21898_7_gram0_run0 : Option (Grid 12) := box21898_7_gram0_run0Rows.map Grid.ofRows
private theorem box21898_7_gram0_run0_eq : (box21898_7_start.bind (run row21898Orientation.signs 5 0xb3a5ba85857153717351)) = box21898_7_gram0_run0 := by decide +kernel

private theorem box21898_7_gram0_run : box21898_7_start.bind (run row21898Orientation.signs 5 0xb3a5ba85857153717351) = box21898_7_gram0_run0 :=
  box21898_7_gram0_run0_eq

private def box21898_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_7_gram0_run0 0 0 2 4 (-98893614848973) false).map Grid.toRows)
private def box21898_7_gram0_left : Option (Grid 12) := box21898_7_gram0_leftRows.map Grid.ofRows
private theorem box21898_7_gram0_left_eq : splitChild? row21898Orientation.signs box21898_7_gram0_run0 0 0 2 4 (-98893614848973) false = box21898_7_gram0_left := by decide +kernel

private def box21898_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_7_gram0_run0 0 0 2 4 (-98893614848973) true).map Grid.toRows)
private def box21898_7_gram0_right : Option (Grid 12) := box21898_7_gram0_rightRows.map Grid.ofRows
private theorem box21898_7_gram0_right_eq : splitChild? row21898Orientation.signs box21898_7_gram0_run0 0 0 2 4 (-98893614848973) true = box21898_7_gram0_right := by decide +kernel

private def box21898_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_7_gram0_left.bind (run row21898Orientation.signs 29 0xb4a5543243515432435121303210215363a2b48121303210b175215384a2b781827121303210215354312130321042a3215343a2213054203210))).map Grid.toRows)
private def box21898_7_gram1_run0 : Option (Grid 12) := box21898_7_gram1_run0Rows.map Grid.ofRows
private theorem box21898_7_gram1_run0_eq : (box21898_7_gram0_left.bind (run row21898Orientation.signs 29 0xb4a5543243515432435121303210215363a2b48121303210b175215384a2b781827121303210215354312130321042a3215343a2213054203210)) = box21898_7_gram1_run0 := by decide +kernel

private theorem box21898_7_gram1_run : box21898_7_gram0_left.bind (run row21898Orientation.signs 29 0xb4a5543243515432435121303210215363a2b48121303210b175215384a2b781827121303210215354312130321042a3215343a2213054203210) = box21898_7_gram1_run0 :=
  box21898_7_gram1_run0_eq

private def box21898_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_7_gram1_run0 0 0 1 2 (82115486150554) false).map Grid.toRows)
private def box21898_7_gram1_left : Option (Grid 12) := box21898_7_gram1_leftRows.map Grid.ofRows
private theorem box21898_7_gram1_left_eq : splitChild? row21898Orientation.signs box21898_7_gram1_run0 0 0 1 2 (82115486150554) false = box21898_7_gram1_left := by decide +kernel

private def box21898_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_7_gram1_run0 0 0 1 2 (82115486150554) true).map Grid.toRows)
private def box21898_7_gram1_right : Option (Grid 12) := box21898_7_gram1_rightRows.map Grid.ofRows
private theorem box21898_7_gram1_right_eq : splitChild? row21898Orientation.signs box21898_7_gram1_run0 0 0 1 2 (82115486150554) true = box21898_7_gram1_right := by decide +kernel

private def box21898_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_7_gram1_left.bind (run row21898Orientation.signs 32 0x4362321063b9b674215376a263a243a2b352b2514231b49094603210a7b8a3b8a2b5b4a5b3a5b1a5b175b2832153b352b052a7327532a132b78182714351b25140315421532150213210a2b5b1a5b2832153a1324351b251325154215321))).map Grid.toRows)
private def box21898_7_gram2_run0 : Option (Grid 12) := box21898_7_gram2_run0Rows.map Grid.ofRows
private theorem box21898_7_gram2_run0_eq : (box21898_7_gram1_left.bind (run row21898Orientation.signs 32 0x4362321063b9b674215376a263a243a2b352b2514231b49094603210a7b8a3b8a2b5b4a5b3a5b1a5b175b2832153b352b052a7327532a132b78182714351b25140315421532150213210a2b5b1a5b2832153a1324351b251325154215321)) = box21898_7_gram2_run0 := by decide +kernel

private def box21898_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_7_gram2_run0.bind (run row21898Orientation.signs 15 0x4362321063b9b674215376a263a243a2b352b2514231b49094603210a7b8))).map Grid.toRows)
private def box21898_7_gram2_run32 : Option (Grid 12) := box21898_7_gram2_run32Rows.map Grid.ofRows
private theorem box21898_7_gram2_run32_eq : (box21898_7_gram2_run0.bind (run row21898Orientation.signs 15 0x4362321063b9b674215376a263a243a2b352b2514231b49094603210a7b8)) = box21898_7_gram2_run32 := by decide +kernel

private theorem box21898_7_gram2_run : box21898_7_gram1_left.bind (run row21898Orientation.signs 47 0x4362321063b9b674215376a263a243a2b352b2514231b49094603210a7b8a3b8a2b5b4a5b3a5b1a5b175b2832153b352b052a7327532a132b78182714351b25140315421532150213210a2b5b1a5b2832153a1324351b251325154215321) = box21898_7_gram2_run32 :=
  run_from_eq row21898Orientation.signs 32 15 0x4362321063b9b674215376a263a243a2b352b2514231b49094603210a7b8a3b8a2b5b4a5b3a5b1a5b175b2832153b352b052a7327532a132b78182714351b25140315421532150213210a2b5b1a5b2832153a1324351b251325154215321 box21898_7_gram2_run0_eq (box21898_7_gram2_run32_eq)

def box21898_7_gram2 : Tree 12 := .close 47 0x4362321063b9b674215376a263a243a2b352b2514231b49094603210a7b8a3b8a2b5b4a5b3a5b1a5b175b2832153b352b052a7327532a132b78182714351b25140315421532150213210a2b5b1a5b2832153a1324351b251325154215321
private theorem box21898_7_gram2_checked : box21898_7_gram2.checkToFrom row21898Orientation.signs (fun _ => false) box21898_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box21898_7_gram2_run (by decide +kernel)

private def box21898_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_7_gram1_right.bind (run row21898Orientation.signs 32 0xa0b6b0a6b096b065b674a67465a3b693a043657263726072a762b352b0527642a0427042a73275327032b271b251534142314031542173214321502121303210))).map Grid.toRows)
private def box21898_7_gram3_run0 : Option (Grid 12) := box21898_7_gram3_run0Rows.map Grid.ofRows
private theorem box21898_7_gram3_run0_eq : (box21898_7_gram1_right.bind (run row21898Orientation.signs 32 0xa0b6b0a6b096b065b674a67465a3b693a043657263726072a762b352b0527642a0427042a73275327032b271b251534142314031542173214321502121303210)) = box21898_7_gram3_run0 := by decide +kernel

private theorem box21898_7_gram3_run : box21898_7_gram1_right.bind (run row21898Orientation.signs 32 0xa0b6b0a6b096b065b674a67465a3b693a043657263726072a762b352b0527642a0427042a73275327032b271b251534142314031542173214321502121303210) = box21898_7_gram3_run0 :=
  box21898_7_gram3_run0_eq

def box21898_7_gram3 : Tree 12 := .close 32 0xa0b6b0a6b096b065b674a67465a3b693a043657263726072a762b352b0527642a0427042a73275327032b271b251534142314031542173214321502121303210
private theorem box21898_7_gram3_checked : box21898_7_gram3.checkToFrom row21898Orientation.signs (fun _ => false) box21898_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box21898_7_gram3_run (by decide +kernel)

def box21898_7_gram1 : Tree 12 := .split 29 0xb4a5543243515432435121303210215363a2b48121303210b175215384a2b781827121303210215354312130321042a3215343a2213054203210 1 2 (82115486150554) box21898_7_gram2 box21898_7_gram3
private theorem box21898_7_gram1_checked : box21898_7_gram1.checkToFrom row21898Orientation.signs (fun _ => false) box21898_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box21898_7_gram1_run box21898_7_gram1_left_eq box21898_7_gram1_right_eq box21898_7_gram2_checked box21898_7_gram3_checked

private def box21898_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_7_gram0_right.bind (run row21898Orientation.signs 22 0x2130321021538271213032102153b78121303210a9b8b1752153b78121303210a1b8b1752153b78121303210))).map Grid.toRows)
private def box21898_7_gram4_run0 : Option (Grid 12) := box21898_7_gram4_run0Rows.map Grid.ofRows
private theorem box21898_7_gram4_run0_eq : (box21898_7_gram0_right.bind (run row21898Orientation.signs 22 0x2130321021538271213032102153b78121303210a9b8b1752153b78121303210a1b8b1752153b78121303210)) = box21898_7_gram4_run0 := by decide +kernel

private theorem box21898_7_gram4_run : box21898_7_gram0_right.bind (run row21898Orientation.signs 22 0x2130321021538271213032102153b78121303210a9b8b1752153b78121303210a1b8b1752153b78121303210) = box21898_7_gram4_run0 :=
  box21898_7_gram4_run0_eq

private def box21898_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_7_gram4_run0 0 0 2 4 (-60020108160877) false).map Grid.toRows)
private def box21898_7_gram4_left : Option (Grid 12) := box21898_7_gram4_leftRows.map Grid.ofRows
private theorem box21898_7_gram4_left_eq : splitChild? row21898Orientation.signs box21898_7_gram4_run0 0 0 2 4 (-60020108160877) false = box21898_7_gram4_left := by decide +kernel

private def box21898_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_7_gram4_run0 0 0 2 4 (-60020108160877) true).map Grid.toRows)
private def box21898_7_gram4_right : Option (Grid 12) := box21898_7_gram4_rightRows.map Grid.ofRows
private theorem box21898_7_gram4_right_eq : splitChild? row21898Orientation.signs box21898_7_gram4_run0 0 0 2 4 (-60020108160877) true = box21898_7_gram4_right := by decide +kernel

private def box21898_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_7_gram4_left.bind (run row21898Orientation.signs 2 0x43a27642))).map Grid.toRows)
private def box21898_7_gram5_run0 : Option (Grid 12) := box21898_7_gram5_run0Rows.map Grid.ofRows
private theorem box21898_7_gram5_run0_eq : (box21898_7_gram4_left.bind (run row21898Orientation.signs 2 0x43a27642)) = box21898_7_gram5_run0 := by decide +kernel

private theorem box21898_7_gram5_run : box21898_7_gram4_left.bind (run row21898Orientation.signs 2 0x43a27642) = box21898_7_gram5_run0 :=
  box21898_7_gram5_run0_eq

private def box21898_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_7_gram5_run0 0 0 1 2 (82115486150554) false).map Grid.toRows)
private def box21898_7_gram5_left : Option (Grid 12) := box21898_7_gram5_leftRows.map Grid.ofRows
private theorem box21898_7_gram5_left_eq : splitChild? row21898Orientation.signs box21898_7_gram5_run0 0 0 1 2 (82115486150554) false = box21898_7_gram5_left := by decide +kernel

private def box21898_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_7_gram5_run0 0 0 1 2 (82115486150554) true).map Grid.toRows)
private def box21898_7_gram5_right : Option (Grid 12) := box21898_7_gram5_rightRows.map Grid.ofRows
private theorem box21898_7_gram5_right_eq : splitChild? row21898Orientation.signs box21898_7_gram5_run0 0 0 1 2 (82115486150554) true = box21898_7_gram5_right := by decide +kernel

private def box21898_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_7_gram5_left.bind (run row21898Orientation.signs 32 0xa64363a243a2a3624362a63263b9a3b8b396a2b5b6a5a674b28363a2b352a73265328271b251321063b9a3b8a2b5b1a5b674b283215365b2b352a142b251b690b49094603210a2b5a1b5b4a5b1a5b693b28321536372b052a142a1328271b2514051543154215321432150213210a3b8a2b5b3a5b1a57385b175b2832153b3527532a132b25132515321))).map Grid.toRows)
private def box21898_7_gram6_run0 : Option (Grid 12) := box21898_7_gram6_run0Rows.map Grid.ofRows
private theorem box21898_7_gram6_run0_eq : (box21898_7_gram5_left.bind (run row21898Orientation.signs 32 0xa64363a243a2a3624362a63263b9a3b8b396a2b5b6a5a674b28363a2b352a73265328271b251321063b9a3b8a2b5b1a5b674b283215365b2b352a142b251b690b49094603210a2b5a1b5b4a5b1a5b693b28321536372b052a142a1328271b2514051543154215321432150213210a3b8a2b5b3a5b1a57385b175b2832153b3527532a132b25132515321)) = box21898_7_gram6_run0 := by decide +kernel

private def box21898_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_7_gram6_run0.bind (run row21898Orientation.signs 32 0xa64363a243a2a3624362a63263b9a3b8b396a2b5b6a5a674b28363a2b352a73265328271b251321063b9a3b8a2b5b1a5b674b283215365b2b352a142b251b690b49094603210a2b5a1b5))).map Grid.toRows)
private def box21898_7_gram6_run32 : Option (Grid 12) := box21898_7_gram6_run32Rows.map Grid.ofRows
private theorem box21898_7_gram6_run32_eq : (box21898_7_gram6_run0.bind (run row21898Orientation.signs 32 0xa64363a243a2a3624362a63263b9a3b8b396a2b5b6a5a674b28363a2b352a73265328271b251321063b9a3b8a2b5b1a5b674b283215365b2b352a142b251b690b49094603210a2b5a1b5)) = box21898_7_gram6_run32 := by decide +kernel

private def box21898_7_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_7_gram6_run32.bind (run row21898Orientation.signs 5 0xa64363a243a2a3624362))).map Grid.toRows)
private def box21898_7_gram6_run64 : Option (Grid 12) := box21898_7_gram6_run64Rows.map Grid.ofRows
private theorem box21898_7_gram6_run64_eq : (box21898_7_gram6_run32.bind (run row21898Orientation.signs 5 0xa64363a243a2a3624362)) = box21898_7_gram6_run64 := by decide +kernel

private theorem box21898_7_gram6_run : box21898_7_gram5_left.bind (run row21898Orientation.signs 69 0xa64363a243a2a3624362a63263b9a3b8b396a2b5b6a5a674b28363a2b352a73265328271b251321063b9a3b8a2b5b1a5b674b283215365b2b352a142b251b690b49094603210a2b5a1b5b4a5b1a5b693b28321536372b052a142a1328271b2514051543154215321432150213210a3b8a2b5b3a5b1a57385b175b2832153b3527532a132b25132515321) = box21898_7_gram6_run64 :=
  run_from_eq row21898Orientation.signs 32 37 0xa64363a243a2a3624362a63263b9a3b8b396a2b5b6a5a674b28363a2b352a73265328271b251321063b9a3b8a2b5b1a5b674b283215365b2b352a142b251b690b49094603210a2b5a1b5b4a5b1a5b693b28321536372b052a142a1328271b2514051543154215321432150213210a3b8a2b5b3a5b1a57385b175b2832153b3527532a132b25132515321 box21898_7_gram6_run0_eq (run_from_eq row21898Orientation.signs 32 5 0xa64363a243a2a3624362a63263b9a3b8b396a2b5b6a5a674b28363a2b352a73265328271b251321063b9a3b8a2b5b1a5b674b283215365b2b352a142b251b690b49094603210a2b5a1b5 box21898_7_gram6_run32_eq (box21898_7_gram6_run64_eq))

def box21898_7_gram6 : Tree 12 := .close 69 0xa64363a243a2a3624362a63263b9a3b8b396a2b5b6a5a674b28363a2b352a73265328271b251321063b9a3b8a2b5b1a5b674b283215365b2b352a142b251b690b49094603210a2b5a1b5b4a5b1a5b693b28321536372b052a142a1328271b2514051543154215321432150213210a3b8a2b5b3a5b1a57385b175b2832153b3527532a132b25132515321
private theorem box21898_7_gram6_checked : box21898_7_gram6.checkToFrom row21898Orientation.signs (fun _ => false) box21898_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box21898_7_gram6_run (by decide +kernel)

private def box21898_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_7_gram5_right.bind (run row21898Orientation.signs 32 0xb3a9a9b8a3b6b3a6b396a396ba85b674a67498a3a6936372a73285717321a9b0b690b490a96094602130321063b9a9b8a3b8b7a8b6a8b4a884a7b387a2b57385a67498a3b693867263726072b352b052a732813270325371b251a0517321b0215021a96021303210a7b8a3b8b7a8a1b5b1a5b375b17571a4a67482a3b28386a284a26072b352b052a7327532a13270328271b251a0517321502121303210))).map Grid.toRows)
private def box21898_7_gram7_run0 : Option (Grid 12) := box21898_7_gram7_run0Rows.map Grid.ofRows
private theorem box21898_7_gram7_run0_eq : (box21898_7_gram5_right.bind (run row21898Orientation.signs 32 0xb3a9a9b8a3b6b3a6b396a396ba85b674a67498a3a6936372a73285717321a9b0b690b490a96094602130321063b9a9b8a3b8b7a8b6a8b4a884a7b387a2b57385a67498a3b693867263726072b352b052a732813270325371b251a0517321b0215021a96021303210a7b8a3b8b7a8a1b5b1a5b375b17571a4a67482a3b28386a284a26072b352b052a7327532a13270328271b251a0517321502121303210)) = box21898_7_gram7_run0 := by decide +kernel

private def box21898_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_7_gram7_run0.bind (run row21898Orientation.signs 32 0xb3a9a9b8a3b6b3a6b396a396ba85b674a67498a3a6936372a73285717321a9b0b690b490a96094602130321063b9a9b8a3b8b7a8b6a8b4a884a7b387a2b57385a67498a3b693867263726072b352b052a732813270325371b251a0517321))).map Grid.toRows)
private def box21898_7_gram7_run32 : Option (Grid 12) := box21898_7_gram7_run32Rows.map Grid.ofRows
private theorem box21898_7_gram7_run32_eq : (box21898_7_gram7_run0.bind (run row21898Orientation.signs 32 0xb3a9a9b8a3b6b3a6b396a396ba85b674a67498a3a6936372a73285717321a9b0b690b490a96094602130321063b9a9b8a3b8b7a8b6a8b4a884a7b387a2b57385a67498a3b693867263726072b352b052a732813270325371b251a0517321)) = box21898_7_gram7_run32 := by decide +kernel

private def box21898_7_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_7_gram7_run32.bind (run row21898Orientation.signs 15 0xb3a9a9b8a3b6b3a6b396a396ba85b674a67498a3a6936372a73285717321))).map Grid.toRows)
private def box21898_7_gram7_run64 : Option (Grid 12) := box21898_7_gram7_run64Rows.map Grid.ofRows
private theorem box21898_7_gram7_run64_eq : (box21898_7_gram7_run32.bind (run row21898Orientation.signs 15 0xb3a9a9b8a3b6b3a6b396a396ba85b674a67498a3a6936372a73285717321)) = box21898_7_gram7_run64 := by decide +kernel

private theorem box21898_7_gram7_run : box21898_7_gram5_right.bind (run row21898Orientation.signs 79 0xb3a9a9b8a3b6b3a6b396a396ba85b674a67498a3a6936372a73285717321a9b0b690b490a96094602130321063b9a9b8a3b8b7a8b6a8b4a884a7b387a2b57385a67498a3b693867263726072b352b052a732813270325371b251a0517321b0215021a96021303210a7b8a3b8b7a8a1b5b1a5b375b17571a4a67482a3b28386a284a26072b352b052a7327532a13270328271b251a0517321502121303210) = box21898_7_gram7_run64 :=
  run_from_eq row21898Orientation.signs 32 47 0xb3a9a9b8a3b6b3a6b396a396ba85b674a67498a3a6936372a73285717321a9b0b690b490a96094602130321063b9a9b8a3b8b7a8b6a8b4a884a7b387a2b57385a67498a3b693867263726072b352b052a732813270325371b251a0517321b0215021a96021303210a7b8a3b8b7a8a1b5b1a5b375b17571a4a67482a3b28386a284a26072b352b052a7327532a13270328271b251a0517321502121303210 box21898_7_gram7_run0_eq (run_from_eq row21898Orientation.signs 32 15 0xb3a9a9b8a3b6b3a6b396a396ba85b674a67498a3a6936372a73285717321a9b0b690b490a96094602130321063b9a9b8a3b8b7a8b6a8b4a884a7b387a2b57385a67498a3b693867263726072b352b052a732813270325371b251a0517321 box21898_7_gram7_run32_eq (box21898_7_gram7_run64_eq))

def box21898_7_gram7 : Tree 12 := .close 79 0xb3a9a9b8a3b6b3a6b396a396ba85b674a67498a3a6936372a73285717321a9b0b690b490a96094602130321063b9a9b8a3b8b7a8b6a8b4a884a7b387a2b57385a67498a3b693867263726072b352b052a732813270325371b251a0517321b0215021a96021303210a7b8a3b8b7a8a1b5b1a5b375b17571a4a67482a3b28386a284a26072b352b052a7327532a13270328271b251a0517321502121303210
private theorem box21898_7_gram7_checked : box21898_7_gram7.checkToFrom row21898Orientation.signs (fun _ => false) box21898_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box21898_7_gram7_run (by decide +kernel)

def box21898_7_gram5 : Tree 12 := .split 2 0x43a27642 1 2 (82115486150554) box21898_7_gram6 box21898_7_gram7
private theorem box21898_7_gram5_checked : box21898_7_gram5.checkToFrom row21898Orientation.signs (fun _ => false) box21898_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box21898_7_gram5_run box21898_7_gram5_left_eq box21898_7_gram5_right_eq box21898_7_gram6_checked box21898_7_gram7_checked

private def box21898_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_7_gram4_right.bind (run row21898Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21898_7_gram8_run0 : Option (Grid 12) := box21898_7_gram8_run0Rows.map Grid.ofRows
private theorem box21898_7_gram8_run0_eq : (box21898_7_gram4_right.bind (run row21898Orientation.signs 1 0x7642)) = box21898_7_gram8_run0 := by decide +kernel

private theorem box21898_7_gram8_run : box21898_7_gram4_right.bind (run row21898Orientation.signs 1 0x7642) = box21898_7_gram8_run0 :=
  box21898_7_gram8_run0_eq

def box21898_7_gram8 : Tree 12 := .close 1 0x7642
private theorem box21898_7_gram8_checked : box21898_7_gram8.checkToFrom row21898Orientation.signs (fun _ => false) box21898_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box21898_7_gram8_run (by decide +kernel)

def box21898_7_gram4 : Tree 12 := .split 22 0x2130321021538271213032102153b78121303210a9b8b1752153b78121303210a1b8b1752153b78121303210 2 4 (-60020108160877) box21898_7_gram5 box21898_7_gram8
private theorem box21898_7_gram4_checked : box21898_7_gram4.checkToFrom row21898Orientation.signs (fun _ => false) box21898_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box21898_7_gram4_run box21898_7_gram4_left_eq box21898_7_gram4_right_eq box21898_7_gram5_checked box21898_7_gram8_checked

def box21898_7_gram0 : Tree 12 := .split 5 0xb3a5ba85857153717351 2 4 (-98893614848973) box21898_7_gram1 box21898_7_gram4
private theorem box21898_7_gram0_checked : box21898_7_gram0.checkToFrom row21898Orientation.signs (fun _ => false) box21898_7_start = true :=
  Tree.checkToFrom_split_eq box21898_7_gram0_run box21898_7_gram0_left_eq box21898_7_gram0_right_eq box21898_7_gram1_checked box21898_7_gram4_checked

def box21898_7 : CoherenceTree 12 := .box box21898_7_gram0

theorem box21898_7_checked : box21898_7.withAngles row21898Pattern row21898Orientation.signs row21898Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21898Pattern) (s := row21898Orientation.signs) (cuts := row21898Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box21898_7_gram0)
    box21898_7_start_eq box21898_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
