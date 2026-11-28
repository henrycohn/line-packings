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
private def box23072_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram25_right.bind (run row23072Orientation.signs 17 0x6052713271206510703261b02130321061b573856052b051b32165b0325021505310))).map Grid.toRows)
private def box23072_15_gram31_run0 : Option (Grid 12) := box23072_15_gram31_run0Rows.map Grid.ofRows
private theorem box23072_15_gram31_run0_eq : (box23072_15_gram25_right.bind (run row23072Orientation.signs 17 0x6052713271206510703261b02130321061b573856052b051b32165b0325021505310)) = box23072_15_gram31_run0 := by decide +kernel

private theorem box23072_15_gram31_run : box23072_15_gram25_right.bind (run row23072Orientation.signs 17 0x6052713271206510703261b02130321061b573856052b051b32165b0325021505310) = box23072_15_gram31_run0 :=
  box23072_15_gram31_run0_eq

private def box23072_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram31_run0 0 0 1 11 (83293727974208) false).map Grid.toRows)
private def box23072_15_gram31_left : Option (Grid 12) := box23072_15_gram31_leftRows.map Grid.ofRows
private theorem box23072_15_gram31_left_eq : splitChild? row23072Orientation.signs box23072_15_gram31_run0 0 0 1 11 (83293727974208) false = box23072_15_gram31_left := by decide +kernel

private def box23072_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram31_run0 0 0 1 11 (83293727974208) true).map Grid.toRows)
private def box23072_15_gram31_right : Option (Grid 12) := box23072_15_gram31_rightRows.map Grid.ofRows
private theorem box23072_15_gram31_right_eq : splitChild? row23072Orientation.signs box23072_15_gram31_run0 0 0 1 11 (83293727974208) true = box23072_15_gram31_right := by decide +kernel

private def box23072_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram31_left.bind (run row23072Orientation.signs 32 0x913090b4b0949184b06498b384b140b1b4816490b460b940984084ba81baa1b440b1b481b490649084baa8b184b140b1b4a18461b49084baa1b8a164a861405161b06490b960a164605254b1405165b061b0b490b960b460b310a1b4605286b154b1b351b05161b0b4906490b960b4606510))).map Grid.toRows)
private def box23072_15_gram32_run0 : Option (Grid 12) := box23072_15_gram32_run0Rows.map Grid.ofRows
private theorem box23072_15_gram32_run0_eq : (box23072_15_gram31_left.bind (run row23072Orientation.signs 32 0x913090b4b0949184b06498b384b140b1b4816490b460b940984084ba81baa1b440b1b481b490649084baa8b184b140b1b4a18461b49084baa1b8a164a861405161b06490b960a164605254b1405165b061b0b490b960b460b310a1b4605286b154b1b351b05161b0b4906490b960b4606510)) = box23072_15_gram32_run0 := by decide +kernel

private def box23072_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram32_run0.bind (run row23072Orientation.signs 25 0x913090b4b0949184b06498b384b140b1b4816490b460b940984084ba81baa1b440b1b481b490649084baa8b184b140b1b4a1))).map Grid.toRows)
private def box23072_15_gram32_run32 : Option (Grid 12) := box23072_15_gram32_run32Rows.map Grid.ofRows
private theorem box23072_15_gram32_run32_eq : (box23072_15_gram32_run0.bind (run row23072Orientation.signs 25 0x913090b4b0949184b06498b384b140b1b4816490b460b940984084ba81baa1b440b1b481b490649084baa8b184b140b1b4a1)) = box23072_15_gram32_run32 := by decide +kernel

private theorem box23072_15_gram32_run : box23072_15_gram31_left.bind (run row23072Orientation.signs 57 0x913090b4b0949184b06498b384b140b1b4816490b460b940984084ba81baa1b440b1b481b490649084baa8b184b140b1b4a18461b49084baa1b8a164a861405161b06490b960a164605254b1405165b061b0b490b960b460b310a1b4605286b154b1b351b05161b0b4906490b960b4606510) = box23072_15_gram32_run32 :=
  run_from_eq row23072Orientation.signs 32 25 0x913090b4b0949184b06498b384b140b1b4816490b460b940984084ba81baa1b440b1b481b490649084baa8b184b140b1b4a18461b49084baa1b8a164a861405161b06490b960a164605254b1405165b061b0b490b960b460b310a1b4605286b154b1b351b05161b0b4906490b960b4606510 box23072_15_gram32_run0_eq (box23072_15_gram32_run32_eq)

def box23072_15_gram32 : Tree 12 := .close 57 0x913090b4b0949184b06498b384b140b1b4816490b460b940984084ba81baa1b440b1b481b490649084baa8b184b140b1b4a18461b49084baa1b8a164a861405161b06490b960a164605254b1405165b061b0b490b960b460b310a1b4605286b154b1b351b05161b0b4906490b960b4606510
private theorem box23072_15_gram32_checked : box23072_15_gram32.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram32_run (by decide +kernel)

private def box23072_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram31_right.bind (run row23072Orientation.signs 22 0xa1b8a861a187a164a8616490a164605286b1406161b0649061b5a1b465b26052b251b051b490b960b4606510))).map Grid.toRows)
private def box23072_15_gram33_run0 : Option (Grid 12) := box23072_15_gram33_run0Rows.map Grid.ofRows
private theorem box23072_15_gram33_run0_eq : (box23072_15_gram31_right.bind (run row23072Orientation.signs 22 0xa1b8a861a187a164a8616490a164605286b1406161b0649061b5a1b465b26052b251b051b490b960b4606510)) = box23072_15_gram33_run0 := by decide +kernel

private theorem box23072_15_gram33_run : box23072_15_gram31_right.bind (run row23072Orientation.signs 22 0xa1b8a861a187a164a8616490a164605286b1406161b0649061b5a1b465b26052b251b051b490b960b4606510) = box23072_15_gram33_run0 :=
  box23072_15_gram33_run0_eq

private def box23072_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram33_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
private def box23072_15_gram33_left : Option (Grid 12) := box23072_15_gram33_leftRows.map Grid.ofRows
private theorem box23072_15_gram33_left_eq : splitChild? row23072Orientation.signs box23072_15_gram33_run0 0 0 0 5 (182839308731581) false = box23072_15_gram33_left := by decide +kernel

private def box23072_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram33_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
private def box23072_15_gram33_right : Option (Grid 12) := box23072_15_gram33_rightRows.map Grid.ofRows
private theorem box23072_15_gram33_right_eq : splitChild? row23072Orientation.signs box23072_15_gram33_run0 0 0 0 5 (182839308731581) true = box23072_15_gram33_right := by decide +kernel

private def box23072_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram33_left.bind (run row23072Orientation.signs 32 0x84baa164a06454b1b4a14051a6b0b4906490a164a06454b14051a6b0b4906490a064713254b1b4a14051a6b0a0877385a1647052753254b1a6b0b4906490a0877385a06470527532405161b06490b960b460712032107385805370536052753254b1b051b460325021505310))).map Grid.toRows)
private def box23072_15_gram34_run0 : Option (Grid 12) := box23072_15_gram34_run0Rows.map Grid.ofRows
private theorem box23072_15_gram34_run0_eq : (box23072_15_gram33_left.bind (run row23072Orientation.signs 32 0x84baa164a06454b1b4a14051a6b0b4906490a164a06454b14051a6b0b4906490a064713254b1b4a14051a6b0a0877385a1647052753254b1a6b0b4906490a0877385a06470527532405161b06490b960b460712032107385805370536052753254b1b051b460325021505310)) = box23072_15_gram34_run0 := by decide +kernel

private def box23072_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram34_run0.bind (run row23072Orientation.signs 22 0x84baa164a06454b1b4a14051a6b0b4906490a164a06454b14051a6b0b4906490a064713254b1b4a14051a6b0))).map Grid.toRows)
private def box23072_15_gram34_run32 : Option (Grid 12) := box23072_15_gram34_run32Rows.map Grid.ofRows
private theorem box23072_15_gram34_run32_eq : (box23072_15_gram34_run0.bind (run row23072Orientation.signs 22 0x84baa164a06454b1b4a14051a6b0b4906490a164a06454b14051a6b0b4906490a064713254b1b4a14051a6b0)) = box23072_15_gram34_run32 := by decide +kernel

private theorem box23072_15_gram34_run : box23072_15_gram33_left.bind (run row23072Orientation.signs 54 0x84baa164a06454b1b4a14051a6b0b4906490a164a06454b14051a6b0b4906490a064713254b1b4a14051a6b0a0877385a1647052753254b1a6b0b4906490a0877385a06470527532405161b06490b960b460712032107385805370536052753254b1b051b460325021505310) = box23072_15_gram34_run32 :=
  run_from_eq row23072Orientation.signs 32 22 0x84baa164a06454b1b4a14051a6b0b4906490a164a06454b14051a6b0b4906490a064713254b1b4a14051a6b0a0877385a1647052753254b1a6b0b4906490a0877385a06470527532405161b06490b960b460712032107385805370536052753254b1b051b460325021505310 box23072_15_gram34_run0_eq (box23072_15_gram34_run32_eq)

private def box23072_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram34_run32 0 0 1 11 (88635463576268) false).map Grid.toRows)
private def box23072_15_gram34_left : Option (Grid 12) := box23072_15_gram34_leftRows.map Grid.ofRows
private theorem box23072_15_gram34_left_eq : splitChild? row23072Orientation.signs box23072_15_gram34_run32 0 0 1 11 (88635463576268) false = box23072_15_gram34_left := by decide +kernel

private def box23072_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram34_run32 0 0 1 11 (88635463576268) true).map Grid.toRows)
private def box23072_15_gram34_right : Option (Grid 12) := box23072_15_gram34_rightRows.map Grid.ofRows
private theorem box23072_15_gram34_right_eq : splitChild? row23072Orientation.signs box23072_15_gram34_run32 0 0 1 11 (88635463576268) true = box23072_15_gram34_right := by decide +kernel

private def box23072_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram34_left.bind (run row23072Orientation.signs 32 0x21a7a287a18771a6a1b461b4a25382537642a8b1a5b185b164b142b1b481a321a6b0b490649084ba74ba81baa3b8a1b8a1b4a06440b1b4a1b781a06161b0b4906490b960b31081baa1b8a164a8b18461a261b251b0514051a6b061b0))).map Grid.toRows)
private def box23072_15_gram35_run0 : Option (Grid 12) := box23072_15_gram35_run0Rows.map Grid.ofRows
private theorem box23072_15_gram35_run0_eq : (box23072_15_gram34_left.bind (run row23072Orientation.signs 32 0x21a7a287a18771a6a1b461b4a25382537642a8b1a5b185b164b142b1b481a321a6b0b490649084ba74ba81baa3b8a1b8a1b4a06440b1b4a1b781a06161b0b4906490b960b31081baa1b8a164a8b18461a261b251b0514051a6b061b0)) = box23072_15_gram35_run0 := by decide +kernel

private def box23072_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram35_run0.bind (run row23072Orientation.signs 14 0x21a7a287a18771a6a1b461b4a25382537642a8b1a5b185b164b142b1))).map Grid.toRows)
private def box23072_15_gram35_run32 : Option (Grid 12) := box23072_15_gram35_run32Rows.map Grid.ofRows
private theorem box23072_15_gram35_run32_eq : (box23072_15_gram35_run0.bind (run row23072Orientation.signs 14 0x21a7a287a18771a6a1b461b4a25382537642a8b1a5b185b164b142b1)) = box23072_15_gram35_run32 := by decide +kernel

private theorem box23072_15_gram35_run : box23072_15_gram34_left.bind (run row23072Orientation.signs 46 0x21a7a287a18771a6a1b461b4a25382537642a8b1a5b185b164b142b1b481a321a6b0b490649084ba74ba81baa3b8a1b8a1b4a06440b1b4a1b781a06161b0b4906490b960b31081baa1b8a164a8b18461a261b251b0514051a6b061b0) = box23072_15_gram35_run32 :=
  run_from_eq row23072Orientation.signs 32 14 0x21a7a287a18771a6a1b461b4a25382537642a8b1a5b185b164b142b1b481a321a6b0b490649084ba74ba81baa3b8a1b8a1b4a06440b1b4a1b781a06161b0b4906490b960b31081baa1b8a164a8b18461a261b251b0514051a6b061b0 box23072_15_gram35_run0_eq (box23072_15_gram35_run32_eq)

def box23072_15_gram35 : Tree 12 := .close 46 0x21a7a287a18771a6a1b461b4a25382537642a8b1a5b185b164b142b1b481a321a6b0b490649084ba74ba81baa3b8a1b8a1b4a06440b1b4a1b781a06161b0b4906490b960b31081baa1b8a164a8b18461a261b251b0514051a6b061b0
private theorem box23072_15_gram35_checked : box23072_15_gram35.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram35_run (by decide +kernel)

private def box23072_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram34_right.bind (run row23072Orientation.signs 32 0xa072a2b1a0b1a27171baa18771a6a1b4b7a4b784764284b174b142b1b7a1b481b721a6b064b061b0b4a0b490649084ba74ba81baa1b8a1b471a4a164a0726052a8b165b1a2b1a0b1b4a1b781a271746140517621a6b061b0b490649074ba81baa08771a4a164a06480b36052a8b165b154b1a2b1b4a18461746140517621a6b061b0b4906490b960b31074baa1b8a087a16480b3605265b154b1a0b1b4a1b781b351b251b0514051a6b061b0b4906490))).map Grid.toRows)
private def box23072_15_gram36_run0 : Option (Grid 12) := box23072_15_gram36_run0Rows.map Grid.ofRows
private theorem box23072_15_gram36_run0_eq : (box23072_15_gram34_right.bind (run row23072Orientation.signs 32 0xa072a2b1a0b1a27171baa18771a6a1b4b7a4b784764284b174b142b1b7a1b481b721a6b064b061b0b4a0b490649084ba74ba81baa1b8a1b471a4a164a0726052a8b165b1a2b1a0b1b4a1b781a271746140517621a6b061b0b490649074ba81baa08771a4a164a06480b36052a8b165b154b1a2b1b4a18461746140517621a6b061b0b4906490b960b31074baa1b8a087a16480b3605265b154b1a0b1b4a1b781b351b251b0514051a6b061b0b4906490)) = box23072_15_gram36_run0 := by decide +kernel

private def box23072_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram36_run0.bind (run row23072Orientation.signs 32 0xa072a2b1a0b1a27171baa18771a6a1b4b7a4b784764284b174b142b1b7a1b481b721a6b064b061b0b4a0b490649084ba74ba81baa1b8a1b471a4a164a0726052a8b165b1a2b1a0b1b4a1b781a271746140517621a6b061b0b490649074ba81baa08771a4a164a06480b36052a8b165b1))).map Grid.toRows)
private def box23072_15_gram36_run32 : Option (Grid 12) := box23072_15_gram36_run32Rows.map Grid.ofRows
private theorem box23072_15_gram36_run32_eq : (box23072_15_gram36_run0.bind (run row23072Orientation.signs 32 0xa072a2b1a0b1a27171baa18771a6a1b4b7a4b784764284b174b142b1b7a1b481b721a6b064b061b0b4a0b490649084ba74ba81baa1b8a1b471a4a164a0726052a8b165b1a2b1a0b1b4a1b781a271746140517621a6b061b0b490649074ba81baa08771a4a164a06480b36052a8b165b1)) = box23072_15_gram36_run32 := by decide +kernel

private def box23072_15_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram36_run32.bind (run row23072Orientation.signs 24 0xa072a2b1a0b1a27171baa18771a6a1b4b7a4b784764284b174b142b1b7a1b481b721a6b064b061b0b4a0b490649084ba))).map Grid.toRows)
private def box23072_15_gram36_run64 : Option (Grid 12) := box23072_15_gram36_run64Rows.map Grid.ofRows
private theorem box23072_15_gram36_run64_eq : (box23072_15_gram36_run32.bind (run row23072Orientation.signs 24 0xa072a2b1a0b1a27171baa18771a6a1b4b7a4b784764284b174b142b1b7a1b481b721a6b064b061b0b4a0b490649084ba)) = box23072_15_gram36_run64 := by decide +kernel

private theorem box23072_15_gram36_run : box23072_15_gram34_right.bind (run row23072Orientation.signs 88 0xa072a2b1a0b1a27171baa18771a6a1b4b7a4b784764284b174b142b1b7a1b481b721a6b064b061b0b4a0b490649084ba74ba81baa1b8a1b471a4a164a0726052a8b165b1a2b1a0b1b4a1b781a271746140517621a6b061b0b490649074ba81baa08771a4a164a06480b36052a8b165b154b1a2b1b4a18461746140517621a6b061b0b4906490b960b31074baa1b8a087a16480b3605265b154b1a0b1b4a1b781b351b251b0514051a6b061b0b4906490) = box23072_15_gram36_run64 :=
  run_from_eq row23072Orientation.signs 32 56 0xa072a2b1a0b1a27171baa18771a6a1b4b7a4b784764284b174b142b1b7a1b481b721a6b064b061b0b4a0b490649084ba74ba81baa1b8a1b471a4a164a0726052a8b165b1a2b1a0b1b4a1b781a271746140517621a6b061b0b490649074ba81baa08771a4a164a06480b36052a8b165b154b1a2b1b4a18461746140517621a6b061b0b4906490b960b31074baa1b8a087a16480b3605265b154b1a0b1b4a1b781b351b251b0514051a6b061b0b4906490 box23072_15_gram36_run0_eq (run_from_eq row23072Orientation.signs 32 24 0xa072a2b1a0b1a27171baa18771a6a1b4b7a4b784764284b174b142b1b7a1b481b721a6b064b061b0b4a0b490649084ba74ba81baa1b8a1b471a4a164a0726052a8b165b1a2b1a0b1b4a1b781a271746140517621a6b061b0b490649074ba81baa08771a4a164a06480b36052a8b165b1 box23072_15_gram36_run32_eq (box23072_15_gram36_run64_eq))

def box23072_15_gram36 : Tree 12 := .close 88 0xa072a2b1a0b1a27171baa18771a6a1b4b7a4b784764284b174b142b1b7a1b481b721a6b064b061b0b4a0b490649084ba74ba81baa1b8a1b471a4a164a0726052a8b165b1a2b1a0b1b4a1b781a271746140517621a6b061b0b490649074ba81baa08771a4a164a06480b36052a8b165b154b1a2b1b4a18461746140517621a6b061b0b4906490b960b31074baa1b8a087a16480b3605265b154b1a0b1b4a1b781b351b251b0514051a6b061b0b4906490
private theorem box23072_15_gram36_checked : box23072_15_gram36.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram36_run (by decide +kernel)

def box23072_15_gram34 : Tree 12 := .split 54 0x84baa164a06454b1b4a14051a6b0b4906490a164a06454b14051a6b0b4906490a064713254b1b4a14051a6b0a0877385a1647052753254b1a6b0b4906490a0877385a06470527532405161b06490b960b460712032107385805370536052753254b1b051b460325021505310 1 11 (88635463576268) box23072_15_gram35 box23072_15_gram36
private theorem box23072_15_gram34_checked : box23072_15_gram34.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram34_run box23072_15_gram34_left_eq box23072_15_gram34_right_eq box23072_15_gram35_checked box23072_15_gram36_checked

private def box23072_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram33_right.bind (run row23072Orientation.signs 32 0xa164a0b14051a6b0a087a1647052753254b1a0b1b4a1a6b0b4906490a0877385a16470527532a0b14051a6b06490a0877385a16470527532713254b1a0b1405161b0b490b960b7207120321073858053753254b1b051b460325021505310))).map Grid.toRows)
private def box23072_15_gram37_run0 : Option (Grid 12) := box23072_15_gram37_run0Rows.map Grid.ofRows
private theorem box23072_15_gram37_run0_eq : (box23072_15_gram33_right.bind (run row23072Orientation.signs 32 0xa164a0b14051a6b0a087a1647052753254b1a0b1b4a1a6b0b4906490a0877385a16470527532a0b14051a6b06490a0877385a16470527532713254b1a0b1405161b0b490b960b7207120321073858053753254b1b051b460325021505310)) = box23072_15_gram37_run0 := by decide +kernel

private def box23072_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram37_run0.bind (run row23072Orientation.signs 15 0xa164a0b14051a6b0a087a1647052753254b1a0b1b4a1a6b0b4906490a087))).map Grid.toRows)
private def box23072_15_gram37_run32 : Option (Grid 12) := box23072_15_gram37_run32Rows.map Grid.ofRows
private theorem box23072_15_gram37_run32_eq : (box23072_15_gram37_run0.bind (run row23072Orientation.signs 15 0xa164a0b14051a6b0a087a1647052753254b1a0b1b4a1a6b0b4906490a087)) = box23072_15_gram37_run32 := by decide +kernel

private theorem box23072_15_gram37_run : box23072_15_gram33_right.bind (run row23072Orientation.signs 47 0xa164a0b14051a6b0a087a1647052753254b1a0b1b4a1a6b0b4906490a0877385a16470527532a0b14051a6b06490a0877385a16470527532713254b1a0b1405161b0b490b960b7207120321073858053753254b1b051b460325021505310) = box23072_15_gram37_run32 :=
  run_from_eq row23072Orientation.signs 32 15 0xa164a0b14051a6b0a087a1647052753254b1a0b1b4a1a6b0b4906490a0877385a16470527532a0b14051a6b06490a0877385a16470527532713254b1a0b1405161b0b490b960b7207120321073858053753254b1b051b460325021505310 box23072_15_gram37_run0_eq (box23072_15_gram37_run32_eq)

private def box23072_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram37_run32 0 0 1 11 (88635463576268) false).map Grid.toRows)
private def box23072_15_gram37_left : Option (Grid 12) := box23072_15_gram37_leftRows.map Grid.ofRows
private theorem box23072_15_gram37_left_eq : splitChild? row23072Orientation.signs box23072_15_gram37_run32 0 0 1 11 (88635463576268) false = box23072_15_gram37_left := by decide +kernel

private def box23072_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram37_run32 0 0 1 11 (88635463576268) true).map Grid.toRows)
private def box23072_15_gram37_right : Option (Grid 12) := box23072_15_gram37_rightRows.map Grid.ofRows
private theorem box23072_15_gram37_right_eq : splitChild? row23072Orientation.signs box23072_15_gram37_run32 0 0 1 11 (88635463576268) true = box23072_15_gram37_right := by decide +kernel

private def box23072_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram37_left.bind (run row23072Orientation.signs 32 0x8271823181ba71baa1b8a8b4a1b481b4b7a4b78484b174b1b7a1b781b481b49084ba74ba81baa1b471a4a164a8b174b140b1b7a1b4a18461a6b061b0b4906490b96084ba74baa1b8a164a0b140b1b4a1b781b051a6b061b0b4906490))).map Grid.toRows)
private def box23072_15_gram38_run0 : Option (Grid 12) := box23072_15_gram38_run0Rows.map Grid.ofRows
private theorem box23072_15_gram38_run0_eq : (box23072_15_gram37_left.bind (run row23072Orientation.signs 32 0x8271823181ba71baa1b8a8b4a1b481b4b7a4b78484b174b1b7a1b781b481b49084ba74ba81baa1b471a4a164a8b174b140b1b7a1b4a18461a6b061b0b4906490b96084ba74baa1b8a164a0b140b1b4a1b781b051a6b061b0b4906490)) = box23072_15_gram38_run0 := by decide +kernel

private def box23072_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram38_run0.bind (run row23072Orientation.signs 14 0x8271823181ba71baa1b8a8b4a1b481b4b7a4b78484b174b1b7a1b781))).map Grid.toRows)
private def box23072_15_gram38_run32 : Option (Grid 12) := box23072_15_gram38_run32Rows.map Grid.ofRows
private theorem box23072_15_gram38_run32_eq : (box23072_15_gram38_run0.bind (run row23072Orientation.signs 14 0x8271823181ba71baa1b8a8b4a1b481b4b7a4b78484b174b1b7a1b781)) = box23072_15_gram38_run32 := by decide +kernel

private theorem box23072_15_gram38_run : box23072_15_gram37_left.bind (run row23072Orientation.signs 46 0x8271823181ba71baa1b8a8b4a1b481b4b7a4b78484b174b1b7a1b781b481b49084ba74ba81baa1b471a4a164a8b174b140b1b7a1b4a18461a6b061b0b4906490b96084ba74baa1b8a164a0b140b1b4a1b781b051a6b061b0b4906490) = box23072_15_gram38_run32 :=
  run_from_eq row23072Orientation.signs 32 14 0x8271823181ba71baa1b8a8b4a1b481b4b7a4b78484b174b1b7a1b781b481b49084ba74ba81baa1b471a4a164a8b174b140b1b7a1b4a18461a6b061b0b4906490b96084ba74baa1b8a164a0b140b1b4a1b781b051a6b061b0b4906490 box23072_15_gram38_run0_eq (box23072_15_gram38_run32_eq)

def box23072_15_gram38 : Tree 12 := .close 46 0x8271823181ba71baa1b8a8b4a1b481b4b7a4b78484b174b1b7a1b781b481b49084ba74ba81baa1b471a4a164a8b174b140b1b7a1b4a18461a6b061b0b4906490b96084ba74baa1b8a164a0b140b1b4a1b781b051a6b061b0b4906490
private theorem box23072_15_gram38_checked : box23072_15_gram38.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram38_run (by decide +kernel)

private def box23072_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram37_right.bind (run row23072Orientation.signs 28 0xb0a4a07240b1b481a271a23184ba71baa1b4b781b481b49084ba84b1a2b140b1b4a18461a3b8a164a6b061b0b490b960b31084baa1b8b051))).map Grid.toRows)
private def box23072_15_gram39_run0 : Option (Grid 12) := box23072_15_gram39_run0Rows.map Grid.ofRows
private theorem box23072_15_gram39_run0_eq : (box23072_15_gram37_right.bind (run row23072Orientation.signs 28 0xb0a4a07240b1b481a271a23184ba71baa1b4b781b481b49084ba84b1a2b140b1b4a18461a3b8a164a6b061b0b490b960b31084baa1b8b051)) = box23072_15_gram39_run0 := by decide +kernel

private theorem box23072_15_gram39_run : box23072_15_gram37_right.bind (run row23072Orientation.signs 28 0xb0a4a07240b1b481a271a23184ba71baa1b4b781b481b49084ba84b1a2b140b1b4a18461a3b8a164a6b061b0b490b960b31084baa1b8b051) = box23072_15_gram39_run0 :=
  box23072_15_gram39_run0_eq

def box23072_15_gram39 : Tree 12 := .close 28 0xb0a4a07240b1b481a271a23184ba71baa1b4b781b481b49084ba84b1a2b140b1b4a18461a3b8a164a6b061b0b490b960b31084baa1b8b051
private theorem box23072_15_gram39_checked : box23072_15_gram39.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram39_run (by decide +kernel)

def box23072_15_gram37 : Tree 12 := .split 47 0xa164a0b14051a6b0a087a1647052753254b1a0b1b4a1a6b0b4906490a0877385a16470527532a0b14051a6b06490a0877385a16470527532713254b1a0b1405161b0b490b960b7207120321073858053753254b1b051b460325021505310 1 11 (88635463576268) box23072_15_gram38 box23072_15_gram39
private theorem box23072_15_gram37_checked : box23072_15_gram37.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram37_run box23072_15_gram37_left_eq box23072_15_gram37_right_eq box23072_15_gram38_checked box23072_15_gram39_checked

def box23072_15_gram33 : Tree 12 := .split 22 0xa1b8a861a187a164a8616490a164605286b1406161b0649061b5a1b465b26052b251b051b490b960b4606510 0 5 (182839308731581) box23072_15_gram34 box23072_15_gram37
private theorem box23072_15_gram33_checked : box23072_15_gram33.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram33_run box23072_15_gram33_left_eq box23072_15_gram33_right_eq box23072_15_gram34_checked box23072_15_gram37_checked

def box23072_15_gram31 : Tree 12 := .split 17 0x6052713271206510703261b02130321061b573856052b051b32165b0325021505310 1 11 (83293727974208) box23072_15_gram32 box23072_15_gram33
theorem box23072_15_gram31_checked : box23072_15_gram31.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram31_run box23072_15_gram31_left_eq box23072_15_gram31_right_eq box23072_15_gram32_checked box23072_15_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
