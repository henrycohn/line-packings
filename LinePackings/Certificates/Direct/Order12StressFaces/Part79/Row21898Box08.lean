module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21898 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21898_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21898Pattern row21898Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box21898_8_start : Option (Grid 12) := box21898_8_startRows.map Grid.ofRows
private theorem box21898_8_start_eq : (some (angleStart row21898Pattern row21898Cuts (206743370393976, 207112806300908))) = box21898_8_start := by decide +kernel

private def box21898_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_8_start.bind (run row21898Orientation.signs 18 0x21303210b3a5b1752153b78153713210215321303210ba85738585715371735121303210))).map Grid.toRows)
private def box21898_8_gram0_run0 : Option (Grid 12) := box21898_8_gram0_run0Rows.map Grid.ofRows
private theorem box21898_8_gram0_run0_eq : (box21898_8_start.bind (run row21898Orientation.signs 18 0x21303210b3a5b1752153b78153713210215321303210ba85738585715371735121303210)) = box21898_8_gram0_run0 := by decide +kernel

private theorem box21898_8_gram0_run : box21898_8_start.bind (run row21898Orientation.signs 18 0x21303210b3a5b1752153b78153713210215321303210ba85738585715371735121303210) = box21898_8_gram0_run0 :=
  box21898_8_gram0_run0_eq

private def box21898_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_8_gram0_run0 0 0 2 4 (-98430924156219) false).map Grid.toRows)
private def box21898_8_gram0_left : Option (Grid 12) := box21898_8_gram0_leftRows.map Grid.ofRows
private theorem box21898_8_gram0_left_eq : splitChild? row21898Orientation.signs box21898_8_gram0_run0 0 0 2 4 (-98430924156219) false = box21898_8_gram0_left := by decide +kernel

private def box21898_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_8_gram0_run0 0 0 2 4 (-98430924156219) true).map Grid.toRows)
private def box21898_8_gram0_right : Option (Grid 12) := box21898_8_gram0_rightRows.map Grid.ofRows
private theorem box21898_8_gram0_right_eq : splitChild? row21898Orientation.signs box21898_8_gram0_run0 0 0 2 4 (-98430924156219) true = box21898_8_gram0_right := by decide +kernel

private def box21898_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_8_gram0_left.bind (run row21898Orientation.signs 32 0x63b9b674b4a55432435142a3543243515432b481435154312130321042a3215376a284a243a254328271435121303210b175a27442a3215375325432b78121303210a7b8b17521537532b781a78121303210a1b5b175215343a2a1427532b78121303210))).map Grid.toRows)
private def box21898_8_gram1_run0 : Option (Grid 12) := box21898_8_gram1_run0Rows.map Grid.ofRows
private theorem box21898_8_gram1_run0_eq : (box21898_8_gram0_left.bind (run row21898Orientation.signs 32 0x63b9b674b4a55432435142a3543243515432b481435154312130321042a3215376a284a243a254328271435121303210b175a27442a3215375325432b78121303210a7b8b17521537532b781a78121303210a1b5b175215343a2a1427532b78121303210)) = box21898_8_gram1_run0 := by decide +kernel

private def box21898_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_8_gram1_run0.bind (run row21898Orientation.signs 18 0x63b9b674b4a55432435142a3543243515432b481435154312130321042a3215376a284a2))).map Grid.toRows)
private def box21898_8_gram1_run32 : Option (Grid 12) := box21898_8_gram1_run32Rows.map Grid.ofRows
private theorem box21898_8_gram1_run32_eq : (box21898_8_gram1_run0.bind (run row21898Orientation.signs 18 0x63b9b674b4a55432435142a3543243515432b481435154312130321042a3215376a284a2)) = box21898_8_gram1_run32 := by decide +kernel

private theorem box21898_8_gram1_run : box21898_8_gram0_left.bind (run row21898Orientation.signs 50 0x63b9b674b4a55432435142a3543243515432b481435154312130321042a3215376a284a243a254328271435121303210b175a27442a3215375325432b78121303210a7b8b17521537532b781a78121303210a1b5b175215343a2a1427532b78121303210) = box21898_8_gram1_run32 :=
  run_from_eq row21898Orientation.signs 32 18 0x63b9b674b4a55432435142a3543243515432b481435154312130321042a3215376a284a243a254328271435121303210b175a27442a3215375325432b78121303210a7b8b17521537532b781a78121303210a1b5b175215343a2a1427532b78121303210 box21898_8_gram1_run0_eq (box21898_8_gram1_run32_eq)

private def box21898_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_8_gram1_run32 0 0 1 2 (82943095589433) false).map Grid.toRows)
private def box21898_8_gram1_left : Option (Grid 12) := box21898_8_gram1_leftRows.map Grid.ofRows
private theorem box21898_8_gram1_left_eq : splitChild? row21898Orientation.signs box21898_8_gram1_run32 0 0 1 2 (82943095589433) false = box21898_8_gram1_left := by decide +kernel

private def box21898_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_8_gram1_run32 0 0 1 2 (82943095589433) true).map Grid.toRows)
private def box21898_8_gram1_right : Option (Grid 12) := box21898_8_gram1_rightRows.map Grid.ofRows
private theorem box21898_8_gram1_right_eq : splitChild? row21898Orientation.signs box21898_8_gram1_run32 0 0 1 2 (82943095589433) true = box21898_8_gram1_right := by decide +kernel

private def box21898_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_8_gram1_left.bind (run row21898Orientation.signs 32 0x4362321063b9b674215343a26372b49094603210b7a8a2b5b4a5b2832153b352b052a73282714351b251423140315421532150213210b1a5b2832153a13253213210))).map Grid.toRows)
private def box21898_8_gram2_run0 : Option (Grid 12) := box21898_8_gram2_run0Rows.map Grid.ofRows
private theorem box21898_8_gram2_run0_eq : (box21898_8_gram1_left.bind (run row21898Orientation.signs 32 0x4362321063b9b674215343a26372b49094603210b7a8a2b5b4a5b2832153b352b052a73282714351b251423140315421532150213210b1a5b2832153a13253213210)) = box21898_8_gram2_run0 := by decide +kernel

private def box21898_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_8_gram2_run0.bind (run row21898Orientation.signs 1 0x4362))).map Grid.toRows)
private def box21898_8_gram2_run32 : Option (Grid 12) := box21898_8_gram2_run32Rows.map Grid.ofRows
private theorem box21898_8_gram2_run32_eq : (box21898_8_gram2_run0.bind (run row21898Orientation.signs 1 0x4362)) = box21898_8_gram2_run32 := by decide +kernel

private theorem box21898_8_gram2_run : box21898_8_gram1_left.bind (run row21898Orientation.signs 33 0x4362321063b9b674215343a26372b49094603210b7a8a2b5b4a5b2832153b352b052a73282714351b251423140315421532150213210b1a5b2832153a13253213210) = box21898_8_gram2_run32 :=
  run_from_eq row21898Orientation.signs 32 1 0x4362321063b9b674215343a26372b49094603210b7a8a2b5b4a5b2832153b352b052a73282714351b251423140315421532150213210b1a5b2832153a13253213210 box21898_8_gram2_run0_eq (box21898_8_gram2_run32_eq)

def box21898_8_gram2 : Tree 12 := .close 33 0x4362321063b9b674215343a26372b49094603210b7a8a2b5b4a5b2832153b352b052a73282714351b251423140315421532150213210b1a5b2832153a13253213210
private theorem box21898_8_gram2_checked : box21898_8_gram2.checkToFrom row21898Orientation.signs (fun _ => false) box21898_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box21898_8_gram2_run (by decide +kernel)

private def box21898_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_8_gram1_right.bind (run row21898Orientation.signs 6 0x436263424231432121303210))).map Grid.toRows)
private def box21898_8_gram3_run0 : Option (Grid 12) := box21898_8_gram3_run0Rows.map Grid.ofRows
private theorem box21898_8_gram3_run0_eq : (box21898_8_gram1_right.bind (run row21898Orientation.signs 6 0x436263424231432121303210)) = box21898_8_gram3_run0 := by decide +kernel

private theorem box21898_8_gram3_run : box21898_8_gram1_right.bind (run row21898Orientation.signs 6 0x436263424231432121303210) = box21898_8_gram3_run0 :=
  box21898_8_gram3_run0_eq

def box21898_8_gram3 : Tree 12 := .close 6 0x436263424231432121303210
private theorem box21898_8_gram3_checked : box21898_8_gram3.checkToFrom row21898Orientation.signs (fun _ => false) box21898_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box21898_8_gram3_run (by decide +kernel)

def box21898_8_gram1 : Tree 12 := .split 50 0x63b9b674b4a55432435142a3543243515432b481435154312130321042a3215376a284a243a254328271435121303210b175a27442a3215375325432b78121303210a7b8b17521537532b781a78121303210a1b5b175215343a2a1427532b78121303210 1 2 (82943095589433) box21898_8_gram2 box21898_8_gram3
private theorem box21898_8_gram1_checked : box21898_8_gram1.checkToFrom row21898Orientation.signs (fun _ => false) box21898_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box21898_8_gram1_run box21898_8_gram1_left_eq box21898_8_gram1_right_eq box21898_8_gram2_checked box21898_8_gram3_checked

private def box21898_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_8_gram0_right.bind (run row21898Orientation.signs 5 0x21303210215382713210))).map Grid.toRows)
private def box21898_8_gram4_run0 : Option (Grid 12) := box21898_8_gram4_run0Rows.map Grid.ofRows
private theorem box21898_8_gram4_run0_eq : (box21898_8_gram0_right.bind (run row21898Orientation.signs 5 0x21303210215382713210)) = box21898_8_gram4_run0 := by decide +kernel

private theorem box21898_8_gram4_run : box21898_8_gram0_right.bind (run row21898Orientation.signs 5 0x21303210215382713210) = box21898_8_gram4_run0 :=
  box21898_8_gram4_run0_eq

private def box21898_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_8_gram4_run0 0 0 2 4 (-60330979277156) false).map Grid.toRows)
private def box21898_8_gram4_left : Option (Grid 12) := box21898_8_gram4_leftRows.map Grid.ofRows
private theorem box21898_8_gram4_left_eq : splitChild? row21898Orientation.signs box21898_8_gram4_run0 0 0 2 4 (-60330979277156) false = box21898_8_gram4_left := by decide +kernel

private def box21898_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_8_gram4_run0 0 0 2 4 (-60330979277156) true).map Grid.toRows)
private def box21898_8_gram4_right : Option (Grid 12) := box21898_8_gram4_rightRows.map Grid.ofRows
private theorem box21898_8_gram4_right_eq : splitChild? row21898Orientation.signs box21898_8_gram4_run0 0 0 2 4 (-60330979277156) true = box21898_8_gram4_right := by decide +kernel

private def box21898_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_8_gram4_left.bind (run row21898Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21898_8_gram5_run0 : Option (Grid 12) := box21898_8_gram5_run0Rows.map Grid.ofRows
private theorem box21898_8_gram5_run0_eq : (box21898_8_gram4_left.bind (run row21898Orientation.signs 1 0x7642)) = box21898_8_gram5_run0 := by decide +kernel

private theorem box21898_8_gram5_run : box21898_8_gram4_left.bind (run row21898Orientation.signs 1 0x7642) = box21898_8_gram5_run0 :=
  box21898_8_gram5_run0_eq

private def box21898_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_8_gram5_run0 0 0 1 2 (82943095589433) false).map Grid.toRows)
private def box21898_8_gram5_left : Option (Grid 12) := box21898_8_gram5_leftRows.map Grid.ofRows
private theorem box21898_8_gram5_left_eq : splitChild? row21898Orientation.signs box21898_8_gram5_run0 0 0 1 2 (82943095589433) false = box21898_8_gram5_left := by decide +kernel

private def box21898_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21898Orientation.signs box21898_8_gram5_run0 0 0 1 2 (82943095589433) true).map Grid.toRows)
private def box21898_8_gram5_right : Option (Grid 12) := box21898_8_gram5_rightRows.map Grid.ofRows
private theorem box21898_8_gram5_right_eq : splitChild? row21898Orientation.signs box21898_8_gram5_run0 0 0 1 2 (82943095589433) true = box21898_8_gram5_right := by decide +kernel

private def box21898_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_8_gram5_left.bind (run row21898Orientation.signs 32 0xb0a6b096a6b5b6a5ba65a674a06465a3b693a063904363a243a260724362b352b052a732a632653270b140b1b251b4a09460321063b9a3b8b7a8b396b096a2b5b1a5a674b283215343a263726072b352b052a142a73270b140b1b251b6a0b4a0b690b4909460321063b9a3b8b7a8a2b5b4a5b1a571a4a674b28321536072b352b052a142a73270b154a1b7818271b251b051a051705153215021b6a03210a3b8b7a8a2b5a1b5b3a5b1a5ba85b17571a4a67465a3b2832153b352b052a142a7327532b78185718271b251a051532150213210a3b8a2b5a1b5b3a5b1a5b17571a4b2832153b352a7327532a132b25132515321))).map Grid.toRows)
private def box21898_8_gram6_run0 : Option (Grid 12) := box21898_8_gram6_run0Rows.map Grid.ofRows
private theorem box21898_8_gram6_run0_eq : (box21898_8_gram5_left.bind (run row21898Orientation.signs 32 0xb0a6b096a6b5b6a5ba65a674a06465a3b693a063904363a243a260724362b352b052a732a632653270b140b1b251b4a09460321063b9a3b8b7a8b396b096a2b5b1a5a674b283215343a263726072b352b052a142a73270b140b1b251b6a0b4a0b690b4909460321063b9a3b8b7a8a2b5b4a5b1a571a4a674b28321536072b352b052a142a73270b154a1b7818271b251b051a051705153215021b6a03210a3b8b7a8a2b5a1b5b3a5b1a5ba85b17571a4a67465a3b2832153b352b052a142a7327532b78185718271b251a051532150213210a3b8a2b5a1b5b3a5b1a5b17571a4b2832153b352a7327532a132b25132515321)) = box21898_8_gram6_run0 := by decide +kernel

private def box21898_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_8_gram6_run0.bind (run row21898Orientation.signs 32 0xb0a6b096a6b5b6a5ba65a674a06465a3b693a063904363a243a260724362b352b052a732a632653270b140b1b251b4a09460321063b9a3b8b7a8b396b096a2b5b1a5a674b283215343a263726072b352b052a142a73270b140b1b251b6a0b4a0b690b4909460321063b9a3b8b7a8a2b5b4a5b1a571a4a674b28321536072b352b052a142a73270b154a1b7818271b251b051a051705153215021b6a03210a3b8b7a8a2b5a1b5b3a5b1a5ba85b17571a4a674))).map Grid.toRows)
private def box21898_8_gram6_run32 : Option (Grid 12) := box21898_8_gram6_run32Rows.map Grid.ofRows
private theorem box21898_8_gram6_run32_eq : (box21898_8_gram6_run0.bind (run row21898Orientation.signs 32 0xb0a6b096a6b5b6a5ba65a674a06465a3b693a063904363a243a260724362b352b052a732a632653270b140b1b251b4a09460321063b9a3b8b7a8b396b096a2b5b1a5a674b283215343a263726072b352b052a142a73270b140b1b251b6a0b4a0b690b4909460321063b9a3b8b7a8a2b5b4a5b1a571a4a674b28321536072b352b052a142a73270b154a1b7818271b251b051a051705153215021b6a03210a3b8b7a8a2b5a1b5b3a5b1a5ba85b17571a4a674)) = box21898_8_gram6_run32 := by decide +kernel

private def box21898_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_8_gram6_run32.bind (run row21898Orientation.signs 32 0xb0a6b096a6b5b6a5ba65a674a06465a3b693a063904363a243a260724362b352b052a732a632653270b140b1b251b4a09460321063b9a3b8b7a8b396b096a2b5b1a5a674b283215343a263726072b352b052a142a73270b140b1b251b6a0b4a0b690b4909460321063b9a3b8b7a8a2b5b4a5))).map Grid.toRows)
private def box21898_8_gram6_run64 : Option (Grid 12) := box21898_8_gram6_run64Rows.map Grid.ofRows
private theorem box21898_8_gram6_run64_eq : (box21898_8_gram6_run32.bind (run row21898Orientation.signs 32 0xb0a6b096a6b5b6a5ba65a674a06465a3b693a063904363a243a260724362b352b052a732a632653270b140b1b251b4a09460321063b9a3b8b7a8b396b096a2b5b1a5a674b283215343a263726072b352b052a142a73270b140b1b251b6a0b4a0b690b4909460321063b9a3b8b7a8a2b5b4a5)) = box21898_8_gram6_run64 := by decide +kernel

private def box21898_8_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_8_gram6_run64.bind (run row21898Orientation.signs 25 0xb0a6b096a6b5b6a5ba65a674a06465a3b693a063904363a243a260724362b352b052a732a632653270b140b1b251b4a09460))).map Grid.toRows)
private def box21898_8_gram6_run96 : Option (Grid 12) := box21898_8_gram6_run96Rows.map Grid.ofRows
private theorem box21898_8_gram6_run96_eq : (box21898_8_gram6_run64.bind (run row21898Orientation.signs 25 0xb0a6b096a6b5b6a5ba65a674a06465a3b693a063904363a243a260724362b352b052a732a632653270b140b1b251b4a09460)) = box21898_8_gram6_run96 := by decide +kernel

private theorem box21898_8_gram6_run : box21898_8_gram5_left.bind (run row21898Orientation.signs 121 0xb0a6b096a6b5b6a5ba65a674a06465a3b693a063904363a243a260724362b352b052a732a632653270b140b1b251b4a09460321063b9a3b8b7a8b396b096a2b5b1a5a674b283215343a263726072b352b052a142a73270b140b1b251b6a0b4a0b690b4909460321063b9a3b8b7a8a2b5b4a5b1a571a4a674b28321536072b352b052a142a73270b154a1b7818271b251b051a051705153215021b6a03210a3b8b7a8a2b5a1b5b3a5b1a5ba85b17571a4a67465a3b2832153b352b052a142a7327532b78185718271b251a051532150213210a3b8a2b5a1b5b3a5b1a5b17571a4b2832153b352a7327532a132b25132515321) = box21898_8_gram6_run96 :=
  run_from_eq row21898Orientation.signs 32 89 0xb0a6b096a6b5b6a5ba65a674a06465a3b693a063904363a243a260724362b352b052a732a632653270b140b1b251b4a09460321063b9a3b8b7a8b396b096a2b5b1a5a674b283215343a263726072b352b052a142a73270b140b1b251b6a0b4a0b690b4909460321063b9a3b8b7a8a2b5b4a5b1a571a4a674b28321536072b352b052a142a73270b154a1b7818271b251b051a051705153215021b6a03210a3b8b7a8a2b5a1b5b3a5b1a5ba85b17571a4a67465a3b2832153b352b052a142a7327532b78185718271b251a051532150213210a3b8a2b5a1b5b3a5b1a5b17571a4b2832153b352a7327532a132b25132515321 box21898_8_gram6_run0_eq (run_from_eq row21898Orientation.signs 32 57 0xb0a6b096a6b5b6a5ba65a674a06465a3b693a063904363a243a260724362b352b052a732a632653270b140b1b251b4a09460321063b9a3b8b7a8b396b096a2b5b1a5a674b283215343a263726072b352b052a142a73270b140b1b251b6a0b4a0b690b4909460321063b9a3b8b7a8a2b5b4a5b1a571a4a674b28321536072b352b052a142a73270b154a1b7818271b251b051a051705153215021b6a03210a3b8b7a8a2b5a1b5b3a5b1a5ba85b17571a4a674 box21898_8_gram6_run32_eq (run_from_eq row21898Orientation.signs 32 25 0xb0a6b096a6b5b6a5ba65a674a06465a3b693a063904363a243a260724362b352b052a732a632653270b140b1b251b4a09460321063b9a3b8b7a8b396b096a2b5b1a5a674b283215343a263726072b352b052a142a73270b140b1b251b6a0b4a0b690b4909460321063b9a3b8b7a8a2b5b4a5 box21898_8_gram6_run64_eq (box21898_8_gram6_run96_eq)))

def box21898_8_gram6 : Tree 12 := .close 121 0xb0a6b096a6b5b6a5ba65a674a06465a3b693a063904363a243a260724362b352b052a732a632653270b140b1b251b4a09460321063b9a3b8b7a8b396b096a2b5b1a5a674b283215343a263726072b352b052a142a73270b140b1b251b6a0b4a0b690b4909460321063b9a3b8b7a8a2b5b4a5b1a571a4a674b28321536072b352b052a142a73270b154a1b7818271b251b051a051705153215021b6a03210a3b8b7a8a2b5a1b5b3a5b1a5ba85b17571a4a67465a3b2832153b352b052a142a7327532b78185718271b251a051532150213210a3b8a2b5a1b5b3a5b1a5b17571a4b2832153b352a7327532a132b25132515321
private theorem box21898_8_gram6_checked : box21898_8_gram6.checkToFrom row21898Orientation.signs (fun _ => false) box21898_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box21898_8_gram6_run (by decide +kernel)

private def box21898_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_8_gram5_right.bind (run row21898Orientation.signs 32 0xa6b5b6a5a674b6936372b352a73265325371b25173212130321063b9a3b8b6a8b387a2b5b1a5738571a4a67465a3b28386726372b352a7325371b251732121303210a3b8b7a8a1b5b375b17571a4825386a2b352a7327532a132b2718271b251732121303210))).map Grid.toRows)
private def box21898_8_gram7_run0 : Option (Grid 12) := box21898_8_gram7_run0Rows.map Grid.ofRows
private theorem box21898_8_gram7_run0_eq : (box21898_8_gram5_right.bind (run row21898Orientation.signs 32 0xa6b5b6a5a674b6936372b352a73265325371b25173212130321063b9a3b8b6a8b387a2b5b1a5738571a4a67465a3b28386726372b352a7325371b251732121303210a3b8b7a8a1b5b375b17571a4825386a2b352a7327532a132b2718271b251732121303210)) = box21898_8_gram7_run0 := by decide +kernel

private def box21898_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_8_gram7_run0.bind (run row21898Orientation.signs 19 0xa6b5b6a5a674b6936372b352a73265325371b25173212130321063b9a3b8b6a8b387a2b5b1a5))).map Grid.toRows)
private def box21898_8_gram7_run32 : Option (Grid 12) := box21898_8_gram7_run32Rows.map Grid.ofRows
private theorem box21898_8_gram7_run32_eq : (box21898_8_gram7_run0.bind (run row21898Orientation.signs 19 0xa6b5b6a5a674b6936372b352a73265325371b25173212130321063b9a3b8b6a8b387a2b5b1a5)) = box21898_8_gram7_run32 := by decide +kernel

private theorem box21898_8_gram7_run : box21898_8_gram5_right.bind (run row21898Orientation.signs 51 0xa6b5b6a5a674b6936372b352a73265325371b25173212130321063b9a3b8b6a8b387a2b5b1a5738571a4a67465a3b28386726372b352a7325371b251732121303210a3b8b7a8a1b5b375b17571a4825386a2b352a7327532a132b2718271b251732121303210) = box21898_8_gram7_run32 :=
  run_from_eq row21898Orientation.signs 32 19 0xa6b5b6a5a674b6936372b352a73265325371b25173212130321063b9a3b8b6a8b387a2b5b1a5738571a4a67465a3b28386726372b352a7325371b251732121303210a3b8b7a8a1b5b375b17571a4825386a2b352a7327532a132b2718271b251732121303210 box21898_8_gram7_run0_eq (box21898_8_gram7_run32_eq)

def box21898_8_gram7 : Tree 12 := .close 51 0xa6b5b6a5a674b6936372b352a73265325371b25173212130321063b9a3b8b6a8b387a2b5b1a5738571a4a67465a3b28386726372b352a7325371b251732121303210a3b8b7a8a1b5b375b17571a4825386a2b352a7327532a132b2718271b251732121303210
private theorem box21898_8_gram7_checked : box21898_8_gram7.checkToFrom row21898Orientation.signs (fun _ => false) box21898_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box21898_8_gram7_run (by decide +kernel)

def box21898_8_gram5 : Tree 12 := .split 1 0x7642 1 2 (82943095589433) box21898_8_gram6 box21898_8_gram7
private theorem box21898_8_gram5_checked : box21898_8_gram5.checkToFrom row21898Orientation.signs (fun _ => false) box21898_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box21898_8_gram5_run box21898_8_gram5_left_eq box21898_8_gram5_right_eq box21898_8_gram6_checked box21898_8_gram7_checked

private def box21898_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21898_8_gram4_right.bind (run row21898Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21898_8_gram8_run0 : Option (Grid 12) := box21898_8_gram8_run0Rows.map Grid.ofRows
private theorem box21898_8_gram8_run0_eq : (box21898_8_gram4_right.bind (run row21898Orientation.signs 1 0x7642)) = box21898_8_gram8_run0 := by decide +kernel

private theorem box21898_8_gram8_run : box21898_8_gram4_right.bind (run row21898Orientation.signs 1 0x7642) = box21898_8_gram8_run0 :=
  box21898_8_gram8_run0_eq

def box21898_8_gram8 : Tree 12 := .close 1 0x7642
private theorem box21898_8_gram8_checked : box21898_8_gram8.checkToFrom row21898Orientation.signs (fun _ => false) box21898_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box21898_8_gram8_run (by decide +kernel)

def box21898_8_gram4 : Tree 12 := .split 5 0x21303210215382713210 2 4 (-60330979277156) box21898_8_gram5 box21898_8_gram8
private theorem box21898_8_gram4_checked : box21898_8_gram4.checkToFrom row21898Orientation.signs (fun _ => false) box21898_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21898_8_gram4_run box21898_8_gram4_left_eq box21898_8_gram4_right_eq box21898_8_gram5_checked box21898_8_gram8_checked

def box21898_8_gram0 : Tree 12 := .split 18 0x21303210b3a5b1752153b78153713210215321303210ba85738585715371735121303210 2 4 (-98430924156219) box21898_8_gram1 box21898_8_gram4
private theorem box21898_8_gram0_checked : box21898_8_gram0.checkToFrom row21898Orientation.signs (fun _ => false) box21898_8_start = true :=
  Tree.checkToFrom_split_eq box21898_8_gram0_run box21898_8_gram0_left_eq box21898_8_gram0_right_eq box21898_8_gram1_checked box21898_8_gram4_checked

def box21898_8 : CoherenceTree 12 := .box box21898_8_gram0

theorem box21898_8_checked : box21898_8.withAngles row21898Pattern row21898Orientation.signs row21898Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21898Pattern) (s := row21898Orientation.signs) (cuts := row21898Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21898_8_gram0)
    box21898_8_start_eq box21898_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
