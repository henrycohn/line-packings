module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.Bounds

/-! # Gram checks for row 23072 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram40_right.bind (run row23072Orientation.signs 5 0xa0646490712070322150))).map Grid.toRows)
private def box23072_15_gram46_run0 : Option (Grid 12) := box23072_15_gram46_run0Rows.map Grid.ofRows
private theorem box23072_15_gram46_run0_eq : (box23072_15_gram40_right.bind (run row23072Orientation.signs 5 0xa0646490712070322150)) = box23072_15_gram46_run0 := by decide +kernel

private theorem box23072_15_gram46_run : box23072_15_gram40_right.bind (run row23072Orientation.signs 5 0xa0646490712070322150) = box23072_15_gram46_run0 :=
  box23072_15_gram46_run0_eq

private def box23072_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram46_run0 0 0 1 11 (104660670382450) false).map Grid.toRows)
private def box23072_15_gram46_left : Option (Grid 12) := box23072_15_gram46_leftRows.map Grid.ofRows
private theorem box23072_15_gram46_left_eq : splitChild? row23072Orientation.signs box23072_15_gram46_run0 0 0 1 11 (104660670382450) false = box23072_15_gram46_left := by decide +kernel

private def box23072_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram46_run0 0 0 1 11 (104660670382450) true).map Grid.toRows)
private def box23072_15_gram46_right : Option (Grid 12) := box23072_15_gram46_rightRows.map Grid.ofRows
private theorem box23072_15_gram46_right_eq : splitChild? row23072Orientation.signs box23072_15_gram46_run0 0 0 1 11 (104660670382450) true = box23072_15_gram46_right := by decide +kernel

private def box23072_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram46_left.bind (run row23072Orientation.signs 4 0x867161b061b5b051))).map Grid.toRows)
private def box23072_15_gram47_run0 : Option (Grid 12) := box23072_15_gram47_run0Rows.map Grid.ofRows
private theorem box23072_15_gram47_run0_eq : (box23072_15_gram46_left.bind (run row23072Orientation.signs 4 0x867161b061b5b051)) = box23072_15_gram47_run0 := by decide +kernel

private theorem box23072_15_gram47_run : box23072_15_gram46_left.bind (run row23072Orientation.signs 4 0x867161b061b5b051) = box23072_15_gram47_run0 :=
  box23072_15_gram47_run0_eq

private def box23072_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram47_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
private def box23072_15_gram47_left : Option (Grid 12) := box23072_15_gram47_leftRows.map Grid.ofRows
private theorem box23072_15_gram47_left_eq : splitChild? row23072Orientation.signs box23072_15_gram47_run0 0 0 0 5 (182839308731581) false = box23072_15_gram47_left := by decide +kernel

private def box23072_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram47_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
private def box23072_15_gram47_right : Option (Grid 12) := box23072_15_gram47_rightRows.map Grid.ofRows
private theorem box23072_15_gram47_right_eq : splitChild? row23072Orientation.signs box23072_15_gram47_run0 0 0 0 5 (182839308731581) true = box23072_15_gram47_right := by decide +kernel

private def box23072_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram47_left.bind (run row23072Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a164b4906490b460a187a0877385705275327132a0b1a861406161b06490b9607385a16460527532703286b140617321b720712032107385805365b27032b251b051325021505310))).map Grid.toRows)
private def box23072_15_gram48_run0 : Option (Grid 12) := box23072_15_gram48_run0Rows.map Grid.ofRows
private theorem box23072_15_gram48_run0_eq : (box23072_15_gram47_left.bind (run row23072Orientation.signs 32 0xa164a0b1a6b0a164a0b1a6b0a164b4906490b460a187a0877385705275327132a0b1a861406161b06490b9607385a16460527532703286b140617321b720712032107385805365b27032b251b051325021505310)) = box23072_15_gram48_run0 := by decide +kernel

private def box23072_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram48_run0.bind (run row23072Orientation.signs 10 0xa164a0b1a6b0a164a0b1a6b0a164b4906490b460))).map Grid.toRows)
private def box23072_15_gram48_run32 : Option (Grid 12) := box23072_15_gram48_run32Rows.map Grid.ofRows
private theorem box23072_15_gram48_run32_eq : (box23072_15_gram48_run0.bind (run row23072Orientation.signs 10 0xa164a0b1a6b0a164a0b1a6b0a164b4906490b460)) = box23072_15_gram48_run32 := by decide +kernel

private theorem box23072_15_gram48_run : box23072_15_gram47_left.bind (run row23072Orientation.signs 42 0xa164a0b1a6b0a164a0b1a6b0a164b4906490b460a187a0877385705275327132a0b1a861406161b06490b9607385a16460527532703286b140617321b720712032107385805365b27032b251b051325021505310) = box23072_15_gram48_run32 :=
  run_from_eq row23072Orientation.signs 32 10 0xa164a0b1a6b0a164a0b1a6b0a164b4906490b460a187a0877385705275327132a0b1a861406161b06490b9607385a16460527532703286b140617321b720712032107385805365b27032b251b051325021505310 box23072_15_gram48_run0_eq (box23072_15_gram48_run32_eq)

private def box23072_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram48_run32 0 0 1 11 (99318934780389) false).map Grid.toRows)
private def box23072_15_gram48_left : Option (Grid 12) := box23072_15_gram48_leftRows.map Grid.ofRows
private theorem box23072_15_gram48_left_eq : splitChild? row23072Orientation.signs box23072_15_gram48_run32 0 0 1 11 (99318934780389) false = box23072_15_gram48_left := by decide +kernel

private def box23072_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram48_run32 0 0 1 11 (99318934780389) true).map Grid.toRows)
private def box23072_15_gram48_right : Option (Grid 12) := box23072_15_gram48_rightRows.map Grid.ofRows
private theorem box23072_15_gram48_right_eq : splitChild? row23072Orientation.signs box23072_15_gram48_run32 0 0 1 11 (99318934780389) true = box23072_15_gram48_right := by decide +kernel

private def box23072_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram48_left.bind (run row23072Orientation.signs 32 0xb940b41040baa072a2b1a271a2614051b49071baa18771a4a16454b1b4a174614051b7217621a6b061b0b490649074ba71baa187a08771a4a16480b36052b73265b154b1a0b1b781746140517621a6b061b0b4906490b960b460b31074baa1b8a08761b5a16480b36052b73265b154b1a0b1b351b251b051a6b0))).map Grid.toRows)
private def box23072_15_gram49_run0 : Option (Grid 12) := box23072_15_gram49_run0Rows.map Grid.ofRows
private theorem box23072_15_gram49_run0_eq : (box23072_15_gram48_left.bind (run row23072Orientation.signs 32 0xb940b41040baa072a2b1a271a2614051b49071baa18771a4a16454b1b4a174614051b7217621a6b061b0b490649074ba71baa187a08771a4a16480b36052b73265b154b1a0b1b781746140517621a6b061b0b4906490b960b460b31074baa1b8a08761b5a16480b36052b73265b154b1a0b1b351b251b051a6b0)) = box23072_15_gram49_run0 := by decide +kernel

private def box23072_15_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram49_run0.bind (run row23072Orientation.signs 29 0xb940b41040baa072a2b1a271a2614051b49071baa18771a4a16454b1b4a174614051b7217621a6b061b0b490649074ba71baa187a08771a4a164))).map Grid.toRows)
private def box23072_15_gram49_run32 : Option (Grid 12) := box23072_15_gram49_run32Rows.map Grid.ofRows
private theorem box23072_15_gram49_run32_eq : (box23072_15_gram49_run0.bind (run row23072Orientation.signs 29 0xb940b41040baa072a2b1a271a2614051b49071baa18771a4a16454b1b4a174614051b7217621a6b061b0b490649074ba71baa187a08771a4a164)) = box23072_15_gram49_run32 := by decide +kernel

private theorem box23072_15_gram49_run : box23072_15_gram48_left.bind (run row23072Orientation.signs 61 0xb940b41040baa072a2b1a271a2614051b49071baa18771a4a16454b1b4a174614051b7217621a6b061b0b490649074ba71baa187a08771a4a16480b36052b73265b154b1a0b1b781746140517621a6b061b0b4906490b960b460b31074baa1b8a08761b5a16480b36052b73265b154b1a0b1b351b251b051a6b0) = box23072_15_gram49_run32 :=
  run_from_eq row23072Orientation.signs 32 29 0xb940b41040baa072a2b1a271a2614051b49071baa18771a4a16454b1b4a174614051b7217621a6b061b0b490649074ba71baa187a08771a4a16480b36052b73265b154b1a0b1b781746140517621a6b061b0b4906490b960b460b31074baa1b8a08761b5a16480b36052b73265b154b1a0b1b351b251b051a6b0 box23072_15_gram49_run0_eq (box23072_15_gram49_run32_eq)

def box23072_15_gram49 : Tree 12 := .close 61 0xb940b41040baa072a2b1a271a2614051b49071baa18771a4a16454b1b4a174614051b7217621a6b061b0b490649074ba71baa187a08771a4a16480b36052b73265b154b1a0b1b781746140517621a6b061b0b4906490b960b460b31074baa1b8a08761b5a16480b36052b73265b154b1a0b1b351b251b051a6b0
private theorem box23072_15_gram49_checked : box23072_15_gram49.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram49_run (by decide +kernel)

private def box23072_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram48_right.bind (run row23072Orientation.signs 32 0xa174a16474b1b7a1b4716471b76174617641a6b061b0b4906490b96074ba71baa187a087b7a4a164716490b380b3605265b1a0b1746140617051b7217621a6b061b0b4906490b960b460b31074ba71baa08761b5a16480b36052b73265b1a0b1b7814061b351b251b051a6b061b0))).map Grid.toRows)
private def box23072_15_gram50_run0 : Option (Grid 12) := box23072_15_gram50_run0Rows.map Grid.ofRows
private theorem box23072_15_gram50_run0_eq : (box23072_15_gram48_right.bind (run row23072Orientation.signs 32 0xa174a16474b1b7a1b4716471b76174617641a6b061b0b4906490b96074ba71baa187a087b7a4a164716490b380b3605265b1a0b1746140617051b7217621a6b061b0b4906490b960b460b31074ba71baa08761b5a16480b36052b73265b1a0b1b7814061b351b251b051a6b061b0)) = box23072_15_gram50_run0 := by decide +kernel

private def box23072_15_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram50_run0.bind (run row23072Orientation.signs 23 0xa174a16474b1b7a1b4716471b76174617641a6b061b0b4906490b96074ba71baa187a087b7a4a164716490b380b3))).map Grid.toRows)
private def box23072_15_gram50_run32 : Option (Grid 12) := box23072_15_gram50_run32Rows.map Grid.ofRows
private theorem box23072_15_gram50_run32_eq : (box23072_15_gram50_run0.bind (run row23072Orientation.signs 23 0xa174a16474b1b7a1b4716471b76174617641a6b061b0b4906490b96074ba71baa187a087b7a4a164716490b380b3)) = box23072_15_gram50_run32 := by decide +kernel

private theorem box23072_15_gram50_run : box23072_15_gram48_right.bind (run row23072Orientation.signs 55 0xa174a16474b1b7a1b4716471b76174617641a6b061b0b4906490b96074ba71baa187a087b7a4a164716490b380b3605265b1a0b1746140617051b7217621a6b061b0b4906490b960b460b31074ba71baa08761b5a16480b36052b73265b1a0b1b7814061b351b251b051a6b061b0) = box23072_15_gram50_run32 :=
  run_from_eq row23072Orientation.signs 32 23 0xa174a16474b1b7a1b4716471b76174617641a6b061b0b4906490b96074ba71baa187a087b7a4a164716490b380b3605265b1a0b1746140617051b7217621a6b061b0b4906490b960b460b31074ba71baa08761b5a16480b36052b73265b1a0b1b7814061b351b251b051a6b061b0 box23072_15_gram50_run0_eq (box23072_15_gram50_run32_eq)

def box23072_15_gram50 : Tree 12 := .close 55 0xa174a16474b1b7a1b4716471b76174617641a6b061b0b4906490b96074ba71baa187a087b7a4a164716490b380b3605265b1a0b1746140617051b7217621a6b061b0b4906490b960b460b31074ba71baa08761b5a16480b36052b73265b1a0b1b7814061b351b251b051a6b061b0
private theorem box23072_15_gram50_checked : box23072_15_gram50.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram50_run (by decide +kernel)

def box23072_15_gram48 : Tree 12 := .split 42 0xa164a0b1a6b0a164a0b1a6b0a164b4906490b460a187a0877385705275327132a0b1a861406161b06490b9607385a16460527532703286b140617321b720712032107385805365b27032b251b051325021505310 1 11 (99318934780389) box23072_15_gram49 box23072_15_gram50
private theorem box23072_15_gram48_checked : box23072_15_gram48.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram48_run box23072_15_gram48_left_eq box23072_15_gram48_right_eq box23072_15_gram49_checked box23072_15_gram50_checked

private def box23072_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram47_right.bind (run row23072Orientation.signs 27 0xa164a6b0a187a08770527532a0b1a86164907385a1647532738575327132703286b1406171203210738580537032b051325021505310))).map Grid.toRows)
private def box23072_15_gram51_run0 : Option (Grid 12) := box23072_15_gram51_run0Rows.map Grid.ofRows
private theorem box23072_15_gram51_run0_eq : (box23072_15_gram47_right.bind (run row23072Orientation.signs 27 0xa164a6b0a187a08770527532a0b1a86164907385a1647532738575327132703286b1406171203210738580537032b051325021505310)) = box23072_15_gram51_run0 := by decide +kernel

private theorem box23072_15_gram51_run : box23072_15_gram47_right.bind (run row23072Orientation.signs 27 0xa164a6b0a187a08770527532a0b1a86164907385a1647532738575327132703286b1406171203210738580537032b051325021505310) = box23072_15_gram51_run0 :=
  box23072_15_gram51_run0_eq

private def box23072_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram51_run0 0 0 1 11 (99318934780389) false).map Grid.toRows)
private def box23072_15_gram51_left : Option (Grid 12) := box23072_15_gram51_leftRows.map Grid.ofRows
private theorem box23072_15_gram51_left_eq : splitChild? row23072Orientation.signs box23072_15_gram51_run0 0 0 1 11 (99318934780389) false = box23072_15_gram51_left := by decide +kernel

private def box23072_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram51_run0 0 0 1 11 (99318934780389) true).map Grid.toRows)
private def box23072_15_gram51_right : Option (Grid 12) := box23072_15_gram51_rightRows.map Grid.ofRows
private theorem box23072_15_gram51_right_eq : splitChild? row23072Orientation.signs box23072_15_gram51_run0 0 0 1 11 (99318934780389) true = box23072_15_gram51_right := by decide +kernel

private def box23072_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram51_left.bind (run row23072Orientation.signs 32 0xa16454b1a0b1a6b0b4a0b4906490a164a0b14051a6b06490a164605265b154b1a0b1a6b061b0b4a0b4906490a164605265b14051a6b061b0605265b154b1a0b1b4a0b49064904051a16454b161b0b4906490b960b460a1b8a8614061b251b051))).map Grid.toRows)
private def box23072_15_gram52_run0 : Option (Grid 12) := box23072_15_gram52_run0Rows.map Grid.ofRows
private theorem box23072_15_gram52_run0_eq : (box23072_15_gram51_left.bind (run row23072Orientation.signs 32 0xa16454b1a0b1a6b0b4a0b4906490a164a0b14051a6b06490a164605265b154b1a0b1a6b061b0b4a0b4906490a164605265b14051a6b061b0605265b154b1a0b1b4a0b49064904051a16454b161b0b4906490b960b460a1b8a8614061b251b051)) = box23072_15_gram52_run0 := by decide +kernel

private def box23072_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram52_run0.bind (run row23072Orientation.signs 16 0xa16454b1a0b1a6b0b4a0b4906490a164a0b14051a6b06490a164605265b154b1))).map Grid.toRows)
private def box23072_15_gram52_run32 : Option (Grid 12) := box23072_15_gram52_run32Rows.map Grid.ofRows
private theorem box23072_15_gram52_run32_eq : (box23072_15_gram52_run0.bind (run row23072Orientation.signs 16 0xa16454b1a0b1a6b0b4a0b4906490a164a0b14051a6b06490a164605265b154b1)) = box23072_15_gram52_run32 := by decide +kernel

private theorem box23072_15_gram52_run : box23072_15_gram51_left.bind (run row23072Orientation.signs 48 0xa16454b1a0b1a6b0b4a0b4906490a164a0b14051a6b06490a164605265b154b1a0b1a6b061b0b4a0b4906490a164605265b14051a6b061b0605265b154b1a0b1b4a0b49064904051a16454b161b0b4906490b960b460a1b8a8614061b251b051) = box23072_15_gram52_run32 :=
  run_from_eq row23072Orientation.signs 32 16 0xa16454b1a0b1a6b0b4a0b4906490a164a0b14051a6b06490a164605265b154b1a0b1a6b061b0b4a0b4906490a164605265b14051a6b061b0605265b154b1a0b1b4a0b49064904051a16454b161b0b4906490b960b460a1b8a8614061b251b051 box23072_15_gram52_run0_eq (box23072_15_gram52_run32_eq)

private def box23072_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram52_run32 0 0 0 5 (185525263623367) false).map Grid.toRows)
private def box23072_15_gram52_left : Option (Grid 12) := box23072_15_gram52_leftRows.map Grid.ofRows
private theorem box23072_15_gram52_left_eq : splitChild? row23072Orientation.signs box23072_15_gram52_run32 0 0 0 5 (185525263623367) false = box23072_15_gram52_left := by decide +kernel

private def box23072_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram52_run32 0 0 0 5 (185525263623367) true).map Grid.toRows)
private def box23072_15_gram52_right : Option (Grid 12) := box23072_15_gram52_rightRows.map Grid.ofRows
private theorem box23072_15_gram52_right_eq : splitChild? row23072Orientation.signs box23072_15_gram52_run32 0 0 0 5 (185525263623367) true = box23072_15_gram52_right := by decide +kernel

private def box23072_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram52_left.bind (run row23072Orientation.signs 26 0xb0a4a072a2b140b1a271a1b0b4a0b490b960712071baa164a0726052b732a2b1b351b251b0514051b7217321a6b0325021505310))).map Grid.toRows)
private def box23072_15_gram53_run0 : Option (Grid 12) := box23072_15_gram53_run0Rows.map Grid.ofRows
private theorem box23072_15_gram53_run0_eq : (box23072_15_gram52_left.bind (run row23072Orientation.signs 26 0xb0a4a072a2b140b1a271a1b0b4a0b490b960712071baa164a0726052b732a2b1b351b251b0514051b7217321a6b0325021505310)) = box23072_15_gram53_run0 := by decide +kernel

private theorem box23072_15_gram53_run : box23072_15_gram52_left.bind (run row23072Orientation.signs 26 0xb0a4a072a2b140b1a271a1b0b4a0b490b960712071baa164a0726052b732a2b1b351b251b0514051b7217321a6b0325021505310) = box23072_15_gram53_run0 :=
  box23072_15_gram53_run0_eq

def box23072_15_gram53 : Tree 12 := .close 26 0xb0a4a072a2b140b1a271a1b0b4a0b490b960712071baa164a0726052b732a2b1b351b251b0514051b7217321a6b0325021505310
private theorem box23072_15_gram53_checked : box23072_15_gram53.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram53_run (by decide +kernel)

private def box23072_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram52_right.bind (run row23072Orientation.signs 27 0x21a7a187a1b471a4a164a13274b1b7a1a27161b0b4a0b490b960712074ba71baa3b8a072b732a2b1b351b251b0517321325021505310))).map Grid.toRows)
private def box23072_15_gram54_run0 : Option (Grid 12) := box23072_15_gram54_run0Rows.map Grid.ofRows
private theorem box23072_15_gram54_run0_eq : (box23072_15_gram52_right.bind (run row23072Orientation.signs 27 0x21a7a187a1b471a4a164a13274b1b7a1a27161b0b4a0b490b960712074ba71baa3b8a072b732a2b1b351b251b0517321325021505310)) = box23072_15_gram54_run0 := by decide +kernel

private theorem box23072_15_gram54_run : box23072_15_gram52_right.bind (run row23072Orientation.signs 27 0x21a7a187a1b471a4a164a13274b1b7a1a27161b0b4a0b490b960712074ba71baa3b8a072b732a2b1b351b251b0517321325021505310) = box23072_15_gram54_run0 :=
  box23072_15_gram54_run0_eq

def box23072_15_gram54 : Tree 12 := .close 27 0x21a7a187a1b471a4a164a13274b1b7a1a27161b0b4a0b490b960712074ba71baa3b8a072b732a2b1b351b251b0517321325021505310
private theorem box23072_15_gram54_checked : box23072_15_gram54.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram54_run (by decide +kernel)

def box23072_15_gram52 : Tree 12 := .split 48 0xa16454b1a0b1a6b0b4a0b4906490a164a0b14051a6b06490a164605265b154b1a0b1a6b061b0b4a0b4906490a164605265b14051a6b061b0605265b154b1a0b1b4a0b49064904051a16454b161b0b4906490b960b460a1b8a8614061b251b051 0 5 (185525263623367) box23072_15_gram53 box23072_15_gram54
private theorem box23072_15_gram52_checked : box23072_15_gram52.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram51_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram52_run box23072_15_gram52_left_eq box23072_15_gram52_right_eq box23072_15_gram53_checked box23072_15_gram54_checked

private def box23072_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram51_right.bind (run row23072Orientation.signs 32 0xb7a1b741b4a0b49074ba71baa187b7a4a1647164a072a2b140b1b4a16471a2717461b7217621a6b0b490649074ba71baa187a087a164605265b1a2b1a0b170514051b721a6b061b071baa187b7a4a16454b1a0b1b721a6b0b4a0b490649071bab7a4a164605265b1a0b174614051b7217621a6b061b0649074ba71baa1b8a087a16480b36052a8b165b154b1a8614061a6b061b0b4906490b960b460b720b31061b5605286b165b1a0b1b7814061b351b251b05161b0))).map Grid.toRows)
private def box23072_15_gram55_run0 : Option (Grid 12) := box23072_15_gram55_run0Rows.map Grid.ofRows
private theorem box23072_15_gram55_run0_eq : (box23072_15_gram51_right.bind (run row23072Orientation.signs 32 0xb7a1b741b4a0b49074ba71baa187b7a4a1647164a072a2b140b1b4a16471a2717461b7217621a6b0b490649074ba71baa187a087a164605265b1a2b1a0b170514051b721a6b061b071baa187b7a4a16454b1a0b1b721a6b0b4a0b490649071bab7a4a164605265b1a0b174614051b7217621a6b061b0649074ba71baa1b8a087a16480b36052a8b165b154b1a8614061a6b061b0b4906490b960b460b720b31061b5605286b165b1a0b1b7814061b351b251b05161b0)) = box23072_15_gram55_run0 := by decide +kernel

private def box23072_15_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram55_run0.bind (run row23072Orientation.signs 32 0xb7a1b741b4a0b49074ba71baa187b7a4a1647164a072a2b140b1b4a16471a2717461b7217621a6b0b490649074ba71baa187a087a164605265b1a2b1a0b170514051b721a6b061b071baa187b7a4a16454b1a0b1b721a6b0b4a0b490649071bab7a4a164605265b1a0b174614051b7217621a6b061b0))).map Grid.toRows)
private def box23072_15_gram55_run32 : Option (Grid 12) := box23072_15_gram55_run32Rows.map Grid.ofRows
private theorem box23072_15_gram55_run32_eq : (box23072_15_gram55_run0.bind (run row23072Orientation.signs 32 0xb7a1b741b4a0b49074ba71baa187b7a4a1647164a072a2b140b1b4a16471a2717461b7217621a6b0b490649074ba71baa187a087a164605265b1a2b1a0b170514051b721a6b061b071baa187b7a4a16454b1a0b1b721a6b0b4a0b490649071bab7a4a164605265b1a0b174614051b7217621a6b061b0)) = box23072_15_gram55_run32 := by decide +kernel

private def box23072_15_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram55_run32.bind (run row23072Orientation.signs 27 0xb7a1b741b4a0b49074ba71baa187b7a4a1647164a072a2b140b1b4a16471a2717461b7217621a6b0b490649074ba71baa187a087a164))).map Grid.toRows)
private def box23072_15_gram55_run64 : Option (Grid 12) := box23072_15_gram55_run64Rows.map Grid.ofRows
private theorem box23072_15_gram55_run64_eq : (box23072_15_gram55_run32.bind (run row23072Orientation.signs 27 0xb7a1b741b4a0b49074ba71baa187b7a4a1647164a072a2b140b1b4a16471a2717461b7217621a6b0b490649074ba71baa187a087a164)) = box23072_15_gram55_run64 := by decide +kernel

private theorem box23072_15_gram55_run : box23072_15_gram51_right.bind (run row23072Orientation.signs 91 0xb7a1b741b4a0b49074ba71baa187b7a4a1647164a072a2b140b1b4a16471a2717461b7217621a6b0b490649074ba71baa187a087a164605265b1a2b1a0b170514051b721a6b061b071baa187b7a4a16454b1a0b1b721a6b0b4a0b490649071bab7a4a164605265b1a0b174614051b7217621a6b061b0649074ba71baa1b8a087a16480b36052a8b165b154b1a8614061a6b061b0b4906490b960b460b720b31061b5605286b165b1a0b1b7814061b351b251b05161b0) = box23072_15_gram55_run64 :=
  run_from_eq row23072Orientation.signs 32 59 0xb7a1b741b4a0b49074ba71baa187b7a4a1647164a072a2b140b1b4a16471a2717461b7217621a6b0b490649074ba71baa187a087a164605265b1a2b1a0b170514051b721a6b061b071baa187b7a4a16454b1a0b1b721a6b0b4a0b490649071bab7a4a164605265b1a0b174614051b7217621a6b061b0649074ba71baa1b8a087a16480b36052a8b165b154b1a8614061a6b061b0b4906490b960b460b720b31061b5605286b165b1a0b1b7814061b351b251b05161b0 box23072_15_gram55_run0_eq (run_from_eq row23072Orientation.signs 32 27 0xb7a1b741b4a0b49074ba71baa187b7a4a1647164a072a2b140b1b4a16471a2717461b7217621a6b0b490649074ba71baa187a087a164605265b1a2b1a0b170514051b721a6b061b071baa187b7a4a16454b1a0b1b721a6b0b4a0b490649071bab7a4a164605265b1a0b174614051b7217621a6b061b0 box23072_15_gram55_run32_eq (box23072_15_gram55_run64_eq))

def box23072_15_gram55 : Tree 12 := .close 91 0xb7a1b741b4a0b49074ba71baa187b7a4a1647164a072a2b140b1b4a16471a2717461b7217621a6b0b490649074ba71baa187a087a164605265b1a2b1a0b170514051b721a6b061b071baa187b7a4a16454b1a0b1b721a6b0b4a0b490649071bab7a4a164605265b1a0b174614051b7217621a6b061b0649074ba71baa1b8a087a16480b36052a8b165b154b1a8614061a6b061b0b4906490b960b460b720b31061b5605286b165b1a0b1b7814061b351b251b05161b0
private theorem box23072_15_gram55_checked : box23072_15_gram55.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram55_run (by decide +kernel)

def box23072_15_gram51 : Tree 12 := .split 27 0xa164a6b0a187a08770527532a0b1a86164907385a1647532738575327132703286b1406171203210738580537032b051325021505310 1 11 (99318934780389) box23072_15_gram52 box23072_15_gram55
private theorem box23072_15_gram51_checked : box23072_15_gram51.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram51_run box23072_15_gram51_left_eq box23072_15_gram51_right_eq box23072_15_gram52_checked box23072_15_gram55_checked

def box23072_15_gram47 : Tree 12 := .split 4 0x867161b061b5b051 0 5 (182839308731581) box23072_15_gram48 box23072_15_gram51
private theorem box23072_15_gram47_checked : box23072_15_gram47.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram47_run box23072_15_gram47_left_eq box23072_15_gram47_right_eq box23072_15_gram48_checked box23072_15_gram51_checked

private def box23072_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram46_right.bind (run row23072Orientation.signs 10 0xa16486b18671406161b0649061b54061b05161b0))).map Grid.toRows)
private def box23072_15_gram56_run0 : Option (Grid 12) := box23072_15_gram56_run0Rows.map Grid.ofRows
private theorem box23072_15_gram56_run0_eq : (box23072_15_gram46_right.bind (run row23072Orientation.signs 10 0xa16486b18671406161b0649061b54061b05161b0)) = box23072_15_gram56_run0 := by decide +kernel

private theorem box23072_15_gram56_run : box23072_15_gram46_right.bind (run row23072Orientation.signs 10 0xa16486b18671406161b0649061b54061b05161b0) = box23072_15_gram56_run0 :=
  box23072_15_gram56_run0_eq

private def box23072_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram56_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
private def box23072_15_gram56_left : Option (Grid 12) := box23072_15_gram56_leftRows.map Grid.ofRows
private theorem box23072_15_gram56_left_eq : splitChild? row23072Orientation.signs box23072_15_gram56_run0 0 0 0 5 (182839308731581) false = box23072_15_gram56_left := by decide +kernel

private def box23072_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram56_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
private def box23072_15_gram56_right : Option (Grid 12) := box23072_15_gram56_rightRows.map Grid.ofRows
private theorem box23072_15_gram56_right_eq : splitChild? row23072Orientation.signs box23072_15_gram56_run0 0 0 0 5 (182839308731581) true = box23072_15_gram56_right := by decide +kernel

private def box23072_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram56_left.bind (run row23072Orientation.signs 32 0x764174bab721b4906490b96071bab7a4a16490b374614061b7217621a6b061b06490b960b46074ba71baa187a087a16470526052b732753271327032a8614061732161b0b4906490b960b720712032107385805365b260527032a0b1b261b351b251b051325021505310))).map Grid.toRows)
private def box23072_15_gram57_run0 : Option (Grid 12) := box23072_15_gram57_run0Rows.map Grid.ofRows
private theorem box23072_15_gram57_run0_eq : (box23072_15_gram56_left.bind (run row23072Orientation.signs 32 0x764174bab721b4906490b96071bab7a4a16490b374614061b7217621a6b061b06490b960b46074ba71baa187a087a16470526052b732753271327032a8614061732161b0b4906490b960b720712032107385805365b260527032a0b1b261b351b251b051325021505310)) = box23072_15_gram57_run0 := by decide +kernel

private def box23072_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram57_run0.bind (run row23072Orientation.signs 21 0x764174bab721b4906490b96071bab7a4a16490b374614061b7217621a6b061b06490b960b46074ba71ba))).map Grid.toRows)
private def box23072_15_gram57_run32 : Option (Grid 12) := box23072_15_gram57_run32Rows.map Grid.ofRows
private theorem box23072_15_gram57_run32_eq : (box23072_15_gram57_run0.bind (run row23072Orientation.signs 21 0x764174bab721b4906490b96071bab7a4a16490b374614061b7217621a6b061b06490b960b46074ba71ba)) = box23072_15_gram57_run32 := by decide +kernel

private theorem box23072_15_gram57_run : box23072_15_gram56_left.bind (run row23072Orientation.signs 53 0x764174bab721b4906490b96071bab7a4a16490b374614061b7217621a6b061b06490b960b46074ba71baa187a087a16470526052b732753271327032a8614061732161b0b4906490b960b720712032107385805365b260527032a0b1b261b351b251b051325021505310) = box23072_15_gram57_run32 :=
  run_from_eq row23072Orientation.signs 32 21 0x764174bab721b4906490b96071bab7a4a16490b374614061b7217621a6b061b06490b960b46074ba71baa187a087a16470526052b732753271327032a8614061732161b0b4906490b960b720712032107385805365b260527032a0b1b261b351b251b051325021505310 box23072_15_gram57_run0_eq (box23072_15_gram57_run32_eq)

def box23072_15_gram57 : Tree 12 := .close 53 0x764174bab721b4906490b96071bab7a4a16490b374614061b7217621a6b061b06490b960b46074ba71baa187a087a16470526052b732753271327032a8614061732161b0b4906490b960b720712032107385805365b260527032a0b1b261b351b251b051325021505310
private theorem box23072_15_gram57_checked : box23072_15_gram57.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram56_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram57_run (by decide +kernel)

private def box23072_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram56_right.bind (run row23072Orientation.signs 32 0xa0b1a164716474617621a6b07164a0b17621b4906490b46074baa0877385a164716470527532746140617621a6b0b4906490a0877385716470527532a0b1a86174614061762161b06490b96074ba7385a1646052753271327032b78186717321b4906490b960712032107385805365b27032b261b251b051325021505310))).map Grid.toRows)
private def box23072_15_gram58_run0 : Option (Grid 12) := box23072_15_gram58_run0Rows.map Grid.ofRows
private theorem box23072_15_gram58_run0_eq : (box23072_15_gram56_right.bind (run row23072Orientation.signs 32 0xa0b1a164716474617621a6b07164a0b17621b4906490b46074baa0877385a164716470527532746140617621a6b0b4906490a0877385716470527532a0b1a86174614061762161b06490b96074ba7385a1646052753271327032b78186717321b4906490b960712032107385805365b27032b261b251b051325021505310)) = box23072_15_gram58_run0 := by decide +kernel

private def box23072_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram58_run0.bind (run row23072Orientation.signs 31 0xa0b1a164716474617621a6b07164a0b17621b4906490b46074baa0877385a164716470527532746140617621a6b0b4906490a0877385716470527532a0b1))).map Grid.toRows)
private def box23072_15_gram58_run32 : Option (Grid 12) := box23072_15_gram58_run32Rows.map Grid.ofRows
private theorem box23072_15_gram58_run32_eq : (box23072_15_gram58_run0.bind (run row23072Orientation.signs 31 0xa0b1a164716474617621a6b07164a0b17621b4906490b46074baa0877385a164716470527532746140617621a6b0b4906490a0877385716470527532a0b1)) = box23072_15_gram58_run32 := by decide +kernel

private theorem box23072_15_gram58_run : box23072_15_gram56_right.bind (run row23072Orientation.signs 63 0xa0b1a164716474617621a6b07164a0b17621b4906490b46074baa0877385a164716470527532746140617621a6b0b4906490a0877385716470527532a0b1a86174614061762161b06490b96074ba7385a1646052753271327032b78186717321b4906490b960712032107385805365b27032b261b251b051325021505310) = box23072_15_gram58_run32 :=
  run_from_eq row23072Orientation.signs 32 31 0xa0b1a164716474617621a6b07164a0b17621b4906490b46074baa0877385a164716470527532746140617621a6b0b4906490a0877385716470527532a0b1a86174614061762161b06490b96074ba7385a1646052753271327032b78186717321b4906490b960712032107385805365b27032b261b251b051325021505310 box23072_15_gram58_run0_eq (box23072_15_gram58_run32_eq)

private def box23072_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram58_run32 0 0 1 11 (110002405984511) false).map Grid.toRows)
private def box23072_15_gram58_left : Option (Grid 12) := box23072_15_gram58_leftRows.map Grid.ofRows
private theorem box23072_15_gram58_left_eq : splitChild? row23072Orientation.signs box23072_15_gram58_run32 0 0 1 11 (110002405984511) false = box23072_15_gram58_left := by decide +kernel

private def box23072_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram58_run32 0 0 1 11 (110002405984511) true).map Grid.toRows)
private def box23072_15_gram58_right : Option (Grid 12) := box23072_15_gram58_rightRows.map Grid.ofRows
private theorem box23072_15_gram58_right_eq : splitChild? row23072Orientation.signs box23072_15_gram58_run32 0 0 1 11 (110002405984511) true = box23072_15_gram58_right := by decide +kernel

private def box23072_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram58_left.bind (run row23072Orientation.signs 24 0x7641649074bab721b490b96071bab7a4a16474614061b7217621a6b061b0b49071baa18761b5b7a4b732b351b251b051))).map Grid.toRows)
private def box23072_15_gram59_run0 : Option (Grid 12) := box23072_15_gram59_run0Rows.map Grid.ofRows
private theorem box23072_15_gram59_run0_eq : (box23072_15_gram58_left.bind (run row23072Orientation.signs 24 0x7641649074bab721b490b96071bab7a4a16474614061b7217621a6b061b0b49071baa18761b5b7a4b732b351b251b051)) = box23072_15_gram59_run0 := by decide +kernel

private theorem box23072_15_gram59_run : box23072_15_gram58_left.bind (run row23072Orientation.signs 24 0x7641649074bab721b490b96071bab7a4a16474614061b7217621a6b061b0b49071baa18761b5b7a4b732b351b251b051) = box23072_15_gram59_run0 :=
  box23072_15_gram59_run0_eq

def box23072_15_gram59 : Tree 12 := .close 24 0x7641649074bab721b490b96071bab7a4a16474614061b7217621a6b061b0b49071baa18761b5b7a4b732b351b251b051
private theorem box23072_15_gram59_checked : box23072_15_gram59.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram59_run (by decide +kernel)

private def box23072_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram58_right.bind (run row23072Orientation.signs 28 0x764074ba4061b721762161b0b4906490b96071baa18761b5b7a4a164716490b36052b73265b17461b2614061b351b251b0517621a6b061b0))).map Grid.toRows)
private def box23072_15_gram60_run0 : Option (Grid 12) := box23072_15_gram60_run0Rows.map Grid.ofRows
private theorem box23072_15_gram60_run0_eq : (box23072_15_gram58_right.bind (run row23072Orientation.signs 28 0x764074ba4061b721762161b0b4906490b96071baa18761b5b7a4a164716490b36052b73265b17461b2614061b351b251b0517621a6b061b0)) = box23072_15_gram60_run0 := by decide +kernel

private theorem box23072_15_gram60_run : box23072_15_gram58_right.bind (run row23072Orientation.signs 28 0x764074ba4061b721762161b0b4906490b96071baa18761b5b7a4a164716490b36052b73265b17461b2614061b351b251b0517621a6b061b0) = box23072_15_gram60_run0 :=
  box23072_15_gram60_run0_eq

def box23072_15_gram60 : Tree 12 := .close 28 0x764074ba4061b721762161b0b4906490b96071baa18761b5b7a4a164716490b36052b73265b17461b2614061b351b251b0517621a6b061b0
private theorem box23072_15_gram60_checked : box23072_15_gram60.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram60_run (by decide +kernel)

def box23072_15_gram58 : Tree 12 := .split 63 0xa0b1a164716474617621a6b07164a0b17621b4906490b46074baa0877385a164716470527532746140617621a6b0b4906490a0877385716470527532a0b1a86174614061762161b06490b96074ba7385a1646052753271327032b78186717321b4906490b960712032107385805365b27032b261b251b051325021505310 1 11 (110002405984511) box23072_15_gram59 box23072_15_gram60
private theorem box23072_15_gram58_checked : box23072_15_gram58.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram58_run box23072_15_gram58_left_eq box23072_15_gram58_right_eq box23072_15_gram59_checked box23072_15_gram60_checked

def box23072_15_gram56 : Tree 12 := .split 10 0xa16486b18671406161b0649061b54061b05161b0 0 5 (182839308731581) box23072_15_gram57 box23072_15_gram58
private theorem box23072_15_gram56_checked : box23072_15_gram56.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram56_run box23072_15_gram56_left_eq box23072_15_gram56_right_eq box23072_15_gram57_checked box23072_15_gram58_checked

def box23072_15_gram46 : Tree 12 := .split 5 0xa0646490712070322150 1 11 (104660670382450) box23072_15_gram47 box23072_15_gram56
theorem box23072_15_gram46_checked : box23072_15_gram46.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram46_run box23072_15_gram46_left_eq box23072_15_gram46_right_eq box23072_15_gram47_checked box23072_15_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
