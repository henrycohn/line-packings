module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box12.Bounds

/-! # Gram checks for row 21995 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_12_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram317_right.bind (run row21995Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box21995_12_gram333_run0 : Option (Grid 12) := box21995_12_gram333_run0Rows.map Grid.ofRows
private theorem box21995_12_gram333_run0_eq : (box21995_12_gram317_right.bind (run row21995Orientation.signs 2 0x73855310)) = box21995_12_gram333_run0 := by decide +kernel

private theorem box21995_12_gram333_run : box21995_12_gram317_right.bind (run row21995Orientation.signs 2 0x73855310) = box21995_12_gram333_run0 :=
  box21995_12_gram333_run0_eq

private def box21995_12_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram333_run0 0 0 1 11 (120668369006939) false).map Grid.toRows)
private def box21995_12_gram333_left : Option (Grid 12) := box21995_12_gram333_leftRows.map Grid.ofRows
private theorem box21995_12_gram333_left_eq : splitChild? row21995Orientation.signs box21995_12_gram333_run0 0 0 1 11 (120668369006939) false = box21995_12_gram333_left := by decide +kernel

private def box21995_12_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram333_run0 0 0 1 11 (120668369006939) true).map Grid.toRows)
private def box21995_12_gram333_right : Option (Grid 12) := box21995_12_gram333_rightRows.map Grid.ofRows
private theorem box21995_12_gram333_right_eq : splitChild? row21995Orientation.signs box21995_12_gram333_run0 0 0 1 11 (120668369006939) true = box21995_12_gram333_right := by decide +kernel

private def box21995_12_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram333_left.bind (run row21995Orientation.signs 5 0xb690978398b3b351b051))).map Grid.toRows)
private def box21995_12_gram334_run0 : Option (Grid 12) := box21995_12_gram334_run0Rows.map Grid.ofRows
private theorem box21995_12_gram334_run0_eq : (box21995_12_gram333_left.bind (run row21995Orientation.signs 5 0xb690978398b3b351b051)) = box21995_12_gram334_run0 := by decide +kernel

private theorem box21995_12_gram334_run : box21995_12_gram333_left.bind (run row21995Orientation.signs 5 0xb690978398b3b351b051) = box21995_12_gram334_run0 :=
  box21995_12_gram334_run0_eq

private def box21995_12_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram334_run0 0 0 0 5 (203220157994468) false).map Grid.toRows)
private def box21995_12_gram334_left : Option (Grid 12) := box21995_12_gram334_leftRows.map Grid.ofRows
private theorem box21995_12_gram334_left_eq : splitChild? row21995Orientation.signs box21995_12_gram334_run0 0 0 0 5 (203220157994468) false = box21995_12_gram334_left := by decide +kernel

private def box21995_12_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram334_run0 0 0 0 5 (203220157994468) true).map Grid.toRows)
private def box21995_12_gram334_right : Option (Grid 12) := box21995_12_gram334_rightRows.map Grid.ofRows
private theorem box21995_12_gram334_right_eq : splitChild? row21995Orientation.signs box21995_12_gram334_run0 0 0 0 5 (203220157994468) true = box21995_12_gram334_right := by decide +kernel

private def box21995_12_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram334_left.bind (run row21995Orientation.signs 21 0x849375327132435154b1b690b460946060b2b690712032109083805360b27032b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram335_run0 : Option (Grid 12) := box21995_12_gram335_run0Rows.map Grid.ofRows
private theorem box21995_12_gram335_run0_eq : (box21995_12_gram334_left.bind (run row21995Orientation.signs 21 0x849375327132435154b1b690b460946060b2b690712032109083805360b27032b251b051325021505310)) = box21995_12_gram335_run0 := by decide +kernel

private theorem box21995_12_gram335_run : box21995_12_gram334_left.bind (run row21995Orientation.signs 21 0x849375327132435154b1b690b460946060b2b690712032109083805360b27032b251b051325021505310) = box21995_12_gram335_run0 :=
  box21995_12_gram335_run0_eq

private def box21995_12_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram335_run0 0 0 1 11 (117901304079807) false).map Grid.toRows)
private def box21995_12_gram335_left : Option (Grid 12) := box21995_12_gram335_leftRows.map Grid.ofRows
private theorem box21995_12_gram335_left_eq : splitChild? row21995Orientation.signs box21995_12_gram335_run0 0 0 1 11 (117901304079807) false = box21995_12_gram335_left := by decide +kernel

private def box21995_12_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram335_run0 0 0 1 11 (117901304079807) true).map Grid.toRows)
private def box21995_12_gram335_right : Option (Grid 12) := box21995_12_gram335_rightRows.map Grid.ofRows
private theorem box21995_12_gram335_right_eq : splitChild? row21995Orientation.signs box21995_12_gram335_run0 0 0 1 11 (117901304079807) true = box21995_12_gram335_right := by decide +kernel

private def box21995_12_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram335_left.bind (run row21995Orientation.signs 32 0xa751a53171baa3b8b7a8a587a187a875a5b375328132a5b1a8718271732171baa3b8a18771a4a194a893a132a2b174919781a3b0a1b0946074baa3b87194a094a854a5b3a2b3a5b154b140b18491a0919781b460946084ba74baa3b8a1977194a16440b1978161b0b690a690b46094607194a091978174baa1b4719460b240b19781b690b460946074ba40b1b4608153a8b260b2b73240b1b690b460738598b385b382b360b240b191b0b690b460b720b310a0b9a0b260b240b1b251b051b460))).map Grid.toRows)
private def box21995_12_gram336_run0 : Option (Grid 12) := box21995_12_gram336_run0Rows.map Grid.ofRows
private theorem box21995_12_gram336_run0_eq : (box21995_12_gram335_left.bind (run row21995Orientation.signs 32 0xa751a53171baa3b8b7a8a587a187a875a5b375328132a5b1a8718271732171baa3b8a18771a4a194a893a132a2b174919781a3b0a1b0946074baa3b87194a094a854a5b3a2b3a5b154b140b18491a0919781b460946084ba74baa3b8a1977194a16440b1978161b0b690a690b46094607194a091978174baa1b4719460b240b19781b690b460946074ba40b1b4608153a8b260b2b73240b1b690b460738598b385b382b360b240b191b0b690b460b720b310a0b9a0b260b240b1b251b051b460)) = box21995_12_gram336_run0 := by decide +kernel

private def box21995_12_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram336_run0.bind (run row21995Orientation.signs 32 0xa751a53171baa3b8b7a8a587a187a875a5b375328132a5b1a8718271732171baa3b8a18771a4a194a893a132a2b174919781a3b0a1b0946074baa3b87194a094a854a5b3a2b3a5b154b140b18491a0919781b460946084ba74baa3b8a1977194a16440b1978161b0b690a690b46094607194a091978174baa1b4719460b240b1))).map Grid.toRows)
private def box21995_12_gram336_run32 : Option (Grid 12) := box21995_12_gram336_run32Rows.map Grid.ofRows
private theorem box21995_12_gram336_run32_eq : (box21995_12_gram336_run0.bind (run row21995Orientation.signs 32 0xa751a53171baa3b8b7a8a587a187a875a5b375328132a5b1a8718271732171baa3b8a18771a4a194a893a132a2b174919781a3b0a1b0946074baa3b87194a094a854a5b3a2b3a5b154b140b18491a0919781b460946084ba74baa3b8a1977194a16440b1978161b0b690a690b46094607194a091978174baa1b4719460b240b1)) = box21995_12_gram336_run32 := by decide +kernel

private def box21995_12_gram336_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram336_run32.bind (run row21995Orientation.signs 32 0xa751a53171baa3b8b7a8a587a187a875a5b375328132a5b1a8718271732171baa3b8a18771a4a194a893a132a2b174919781a3b0a1b0946074baa3b87194a094))).map Grid.toRows)
private def box21995_12_gram336_run64 : Option (Grid 12) := box21995_12_gram336_run64Rows.map Grid.ofRows
private theorem box21995_12_gram336_run64_eq : (box21995_12_gram336_run32.bind (run row21995Orientation.signs 32 0xa751a53171baa3b8b7a8a587a187a875a5b375328132a5b1a8718271732171baa3b8a18771a4a194a893a132a2b174919781a3b0a1b0946074baa3b87194a094)) = box21995_12_gram336_run64 := by decide +kernel

private theorem box21995_12_gram336_run : box21995_12_gram335_left.bind (run row21995Orientation.signs 96 0xa751a53171baa3b8b7a8a587a187a875a5b375328132a5b1a8718271732171baa3b8a18771a4a194a893a132a2b174919781a3b0a1b0946074baa3b87194a094a854a5b3a2b3a5b154b140b18491a0919781b460946084ba74baa3b8a1977194a16440b1978161b0b690a690b46094607194a091978174baa1b4719460b240b19781b690b460946074ba40b1b4608153a8b260b2b73240b1b690b460738598b385b382b360b240b191b0b690b460b720b310a0b9a0b260b240b1b251b051b460) = box21995_12_gram336_run64 :=
  run_from_eq row21995Orientation.signs 32 64 0xa751a53171baa3b8b7a8a587a187a875a5b375328132a5b1a8718271732171baa3b8a18771a4a194a893a132a2b174919781a3b0a1b0946074baa3b87194a094a854a5b3a2b3a5b154b140b18491a0919781b460946084ba74baa3b8a1977194a16440b1978161b0b690a690b46094607194a091978174baa1b4719460b240b19781b690b460946074ba40b1b4608153a8b260b2b73240b1b690b460738598b385b382b360b240b191b0b690b460b720b310a0b9a0b260b240b1b251b051b460 box21995_12_gram336_run0_eq (run_from_eq row21995Orientation.signs 32 32 0xa751a53171baa3b8b7a8a587a187a875a5b375328132a5b1a8718271732171baa3b8a18771a4a194a893a132a2b174919781a3b0a1b0946074baa3b87194a094a854a5b3a2b3a5b154b140b18491a0919781b460946084ba74baa3b8a1977194a16440b1978161b0b690a690b46094607194a091978174baa1b4719460b240b1 box21995_12_gram336_run32_eq (box21995_12_gram336_run64_eq))

def box21995_12_gram336 : Tree 12 := .close 96 0xa751a53171baa3b8b7a8a587a187a875a5b375328132a5b1a8718271732171baa3b8a18771a4a194a893a132a2b174919781a3b0a1b0946074baa3b87194a094a854a5b3a2b3a5b154b140b18491a0919781b460946084ba74baa3b8a1977194a16440b1978161b0b690a690b46094607194a091978174baa1b4719460b240b19781b690b460946074ba40b1b4608153a8b260b2b73240b1b690b460738598b385b382b360b240b191b0b690b460b720b310a0b9a0b260b240b1b251b051b460
private theorem box21995_12_gram336_checked : box21995_12_gram336.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram335_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram336_run (by decide +kernel)

private def box21995_12_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram335_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa187a1947194a893a273a2b19781a3b0a1b094607194a09440b1a091946074baa3b8a1b49781b4608153a8b260b2b73240b1b690b460738598b385b360b240b191b0b690b460b720b310a0b260b240b1b251b051))).map Grid.toRows)
private def box21995_12_gram337_run0 : Option (Grid 12) := box21995_12_gram337_run0Rows.map Grid.ofRows
private theorem box21995_12_gram337_run0_eq : (box21995_12_gram335_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa187a1947194a893a273a2b19781a3b0a1b094607194a09440b1a091946074baa3b8a1b49781b4608153a8b260b2b73240b1b690b460738598b385b360b240b191b0b690b460b720b310a0b260b240b1b251b051)) = box21995_12_gram337_run0 := by decide +kernel

private def box21995_12_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram337_run0.bind (run row21995Orientation.signs 15 0xa072a2b1a0b1a27171baa187a1947194a893a273a2b19781a3b0a1b09460))).map Grid.toRows)
private def box21995_12_gram337_run32 : Option (Grid 12) := box21995_12_gram337_run32Rows.map Grid.ofRows
private theorem box21995_12_gram337_run32_eq : (box21995_12_gram337_run0.bind (run row21995Orientation.signs 15 0xa072a2b1a0b1a27171baa187a1947194a893a273a2b19781a3b0a1b09460)) = box21995_12_gram337_run32 := by decide +kernel

private theorem box21995_12_gram337_run : box21995_12_gram335_right.bind (run row21995Orientation.signs 47 0xa072a2b1a0b1a27171baa187a1947194a893a273a2b19781a3b0a1b094607194a09440b1a091946074baa3b8a1b49781b4608153a8b260b2b73240b1b690b460738598b385b360b240b191b0b690b460b720b310a0b260b240b1b251b051) = box21995_12_gram337_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0xa072a2b1a0b1a27171baa187a1947194a893a273a2b19781a3b0a1b094607194a09440b1a091946074baa3b8a1b49781b4608153a8b260b2b73240b1b690b460738598b385b360b240b191b0b690b460b720b310a0b260b240b1b251b051 box21995_12_gram337_run0_eq (box21995_12_gram337_run32_eq)

def box21995_12_gram337 : Tree 12 := .close 47 0xa072a2b1a0b1a27171baa187a1947194a893a273a2b19781a3b0a1b094607194a09440b1a091946074baa3b8a1b49781b4608153a8b260b2b73240b1b690b460738598b385b360b240b191b0b690b460b720b310a0b260b240b1b251b051
private theorem box21995_12_gram337_checked : box21995_12_gram337.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram335_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram337_run (by decide +kernel)

def box21995_12_gram335 : Tree 12 := .split 21 0x849375327132435154b1b690b460946060b2b690712032109083805360b27032b251b051325021505310 1 11 (117901304079807) box21995_12_gram336 box21995_12_gram337
private theorem box21995_12_gram335_checked : box21995_12_gram335.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram334_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram335_run box21995_12_gram335_left_eq box21995_12_gram335_right_eq box21995_12_gram336_checked box21995_12_gram337_checked

private def box21995_12_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram334_right.bind (run row21995Orientation.signs 27 0xa16440b161b0b690a690b46060b2b690a1b9a0b99083a0b260b291b0b690712080b39083b25380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram338_run0 : Option (Grid 12) := box21995_12_gram338_run0Rows.map Grid.ofRows
private theorem box21995_12_gram338_run0_eq : (box21995_12_gram334_right.bind (run row21995Orientation.signs 27 0xa16440b161b0b690a690b46060b2b690a1b9a0b99083a0b260b291b0b690712080b39083b25380537032b351b251b051325021505310)) = box21995_12_gram338_run0 := by decide +kernel

private theorem box21995_12_gram338_run : box21995_12_gram334_right.bind (run row21995Orientation.signs 27 0xa16440b161b0b690a690b46060b2b690a1b9a0b99083a0b260b291b0b690712080b39083b25380537032b351b251b051325021505310) = box21995_12_gram338_run0 :=
  box21995_12_gram338_run0_eq

private def box21995_12_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram338_run0 0 0 1 11 (117901304079807) false).map Grid.toRows)
private def box21995_12_gram338_left : Option (Grid 12) := box21995_12_gram338_leftRows.map Grid.ofRows
private theorem box21995_12_gram338_left_eq : splitChild? row21995Orientation.signs box21995_12_gram338_run0 0 0 1 11 (117901304079807) false = box21995_12_gram338_left := by decide +kernel

private def box21995_12_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram338_run0 0 0 1 11 (117901304079807) true).map Grid.toRows)
private def box21995_12_gram338_right : Option (Grid 12) := box21995_12_gram338_rightRows.map Grid.ofRows
private theorem box21995_12_gram338_right_eq : splitChild? row21995Orientation.signs box21995_12_gram338_run0 0 0 1 11 (117901304079807) true = box21995_12_gram338_right := by decide +kernel

private def box21995_12_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram338_left.bind (run row21995Orientation.signs 27 0xa072a2b1a0b1a27171baa194a164a2b3b732a09191b061b0a6909460b720a1b9a3b8738585b3a0b260b240b1b351b251b05191b0b460))).map Grid.toRows)
private def box21995_12_gram339_run0 : Option (Grid 12) := box21995_12_gram339_run0Rows.map Grid.ofRows
private theorem box21995_12_gram339_run0_eq : (box21995_12_gram338_left.bind (run row21995Orientation.signs 27 0xa072a2b1a0b1a27171baa194a164a2b3b732a09191b061b0a6909460b720a1b9a3b8738585b3a0b260b240b1b351b251b05191b0b460)) = box21995_12_gram339_run0 := by decide +kernel

private theorem box21995_12_gram339_run : box21995_12_gram338_left.bind (run row21995Orientation.signs 27 0xa072a2b1a0b1a27171baa194a164a2b3b732a09191b061b0a6909460b720a1b9a3b8738585b3a0b260b240b1b351b251b05191b0b460) = box21995_12_gram339_run0 :=
  box21995_12_gram339_run0_eq

def box21995_12_gram339 : Tree 12 := .close 27 0xa072a2b1a0b1a27171baa194a164a2b3b732a09191b061b0a6909460b720a1b9a3b8738585b3a0b260b240b1b351b251b05191b0b460
private theorem box21995_12_gram339_checked : box21995_12_gram339.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram338_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram339_run (by decide +kernel)

private def box21995_12_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram338_right.bind (run row21995Orientation.signs 24 0xa072a2b1a0b1a27171baa194a164a2b3b732a6909460b720a1b9a3b8738585b3b25360b240b1a091b351b05191b0b460))).map Grid.toRows)
private def box21995_12_gram340_run0 : Option (Grid 12) := box21995_12_gram340_run0Rows.map Grid.ofRows
private theorem box21995_12_gram340_run0_eq : (box21995_12_gram338_right.bind (run row21995Orientation.signs 24 0xa072a2b1a0b1a27171baa194a164a2b3b732a6909460b720a1b9a3b8738585b3b25360b240b1a091b351b05191b0b460)) = box21995_12_gram340_run0 := by decide +kernel

private theorem box21995_12_gram340_run : box21995_12_gram338_right.bind (run row21995Orientation.signs 24 0xa072a2b1a0b1a27171baa194a164a2b3b732a6909460b720a1b9a3b8738585b3b25360b240b1a091b351b05191b0b460) = box21995_12_gram340_run0 :=
  box21995_12_gram340_run0_eq

def box21995_12_gram340 : Tree 12 := .close 24 0xa072a2b1a0b1a27171baa194a164a2b3b732a6909460b720a1b9a3b8738585b3b25360b240b1a091b351b05191b0b460
private theorem box21995_12_gram340_checked : box21995_12_gram340.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram338_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram340_run (by decide +kernel)

def box21995_12_gram338 : Tree 12 := .split 27 0xa16440b161b0b690a690b46060b2b690a1b9a0b99083a0b260b291b0b690712080b39083b25380537032b351b251b051325021505310 1 11 (117901304079807) box21995_12_gram339 box21995_12_gram340
private theorem box21995_12_gram338_checked : box21995_12_gram338.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram334_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram338_run box21995_12_gram338_left_eq box21995_12_gram338_right_eq box21995_12_gram339_checked box21995_12_gram340_checked

def box21995_12_gram334 : Tree 12 := .split 5 0xb690978398b3b351b051 0 5 (203220157994468) box21995_12_gram335 box21995_12_gram338
private theorem box21995_12_gram334_checked : box21995_12_gram334.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram333_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram334_run box21995_12_gram334_left_eq box21995_12_gram334_right_eq box21995_12_gram335_checked box21995_12_gram338_checked

private def box21995_12_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram333_right.bind (run row21995Orientation.signs 5 0xa1b991b098b3b351b051))).map Grid.toRows)
private def box21995_12_gram341_run0 : Option (Grid 12) := box21995_12_gram341_run0Rows.map Grid.ofRows
private theorem box21995_12_gram341_run0_eq : (box21995_12_gram333_right.bind (run row21995Orientation.signs 5 0xa1b991b098b3b351b051)) = box21995_12_gram341_run0 := by decide +kernel

private theorem box21995_12_gram341_run : box21995_12_gram333_right.bind (run row21995Orientation.signs 5 0xa1b991b098b3b351b051) = box21995_12_gram341_run0 :=
  box21995_12_gram341_run0_eq

private def box21995_12_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram341_run0 0 0 0 5 (203220157994468) false).map Grid.toRows)
private def box21995_12_gram341_left : Option (Grid 12) := box21995_12_gram341_leftRows.map Grid.ofRows
private theorem box21995_12_gram341_left_eq : splitChild? row21995Orientation.signs box21995_12_gram341_run0 0 0 0 5 (203220157994468) false = box21995_12_gram341_left := by decide +kernel

private def box21995_12_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram341_run0 0 0 0 5 (203220157994468) true).map Grid.toRows)
private def box21995_12_gram341_right : Option (Grid 12) := box21995_12_gram341_rightRows.map Grid.ofRows
private theorem box21995_12_gram341_right_eq : splitChild? row21995Orientation.signs box21995_12_gram341_run0 0 0 0 5 (203220157994468) true = box21995_12_gram341_right := by decide +kernel

private def box21995_12_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram341_left.bind (run row21995Orientation.signs 32 0x4091946040919460409194604091b690946060b24091b690946060b2753271324091b6909460738560b275324091b69094607385815360b27532a09191b0b6907120321097b885b39083b7538053a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram342_run0 : Option (Grid 12) := box21995_12_gram342_run0Rows.map Grid.ofRows
private theorem box21995_12_gram342_run0_eq : (box21995_12_gram341_left.bind (run row21995Orientation.signs 32 0x4091946040919460409194604091b690946060b24091b690946060b2753271324091b6909460738560b275324091b69094607385815360b27532a09191b0b6907120321097b885b39083b7538053a0b27032b351b251b051325021505310)) = box21995_12_gram342_run0 := by decide +kernel

private def box21995_12_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram342_run0.bind (run row21995Orientation.signs 15 0x4091946040919460409194604091b690946060b24091b690946060b27532))).map Grid.toRows)
private def box21995_12_gram342_run32 : Option (Grid 12) := box21995_12_gram342_run32Rows.map Grid.ofRows
private theorem box21995_12_gram342_run32_eq : (box21995_12_gram342_run0.bind (run row21995Orientation.signs 15 0x4091946040919460409194604091b690946060b24091b690946060b27532)) = box21995_12_gram342_run32 := by decide +kernel

private theorem box21995_12_gram342_run : box21995_12_gram341_left.bind (run row21995Orientation.signs 47 0x4091946040919460409194604091b690946060b24091b690946060b2753271324091b6909460738560b275324091b69094607385815360b27532a09191b0b6907120321097b885b39083b7538053a0b27032b351b251b051325021505310) = box21995_12_gram342_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0x4091946040919460409194604091b690946060b24091b690946060b2753271324091b6909460738560b275324091b69094607385815360b27532a09191b0b6907120321097b885b39083b7538053a0b27032b351b251b051325021505310 box21995_12_gram342_run0_eq (box21995_12_gram342_run32_eq)

private def box21995_12_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram342_run32 0 0 1 11 (123435433934071) false).map Grid.toRows)
private def box21995_12_gram342_left : Option (Grid 12) := box21995_12_gram342_leftRows.map Grid.ofRows
private theorem box21995_12_gram342_left_eq : splitChild? row21995Orientation.signs box21995_12_gram342_run32 0 0 1 11 (123435433934071) false = box21995_12_gram342_left := by decide +kernel

private def box21995_12_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram342_run32 0 0 1 11 (123435433934071) true).map Grid.toRows)
private def box21995_12_gram342_right : Option (Grid 12) := box21995_12_gram342_rightRows.map Grid.ofRows
private theorem box21995_12_gram342_right_eq : splitChild? row21995Orientation.signs box21995_12_gram342_run32 0 0 1 11 (123435433934071) true = box21995_12_gram342_right := by decide +kernel

private def box21995_12_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram342_left.bind (run row21995Orientation.signs 32 0xa532a5b1a2b1a271a3b071baa3b8a187b7a471a4a194a09474919781a9b0a8b0946074baa1b47194a094815360b2b73240b1a091b690b460946074baa1b97385a16498b385b380b3b25360b2b73240b1978191b061b0b690a690b460b310a0b9738585b360b2a2b140b1b351b251b051b460))).map Grid.toRows)
private def box21995_12_gram343_run0 : Option (Grid 12) := box21995_12_gram343_run0Rows.map Grid.ofRows
private theorem box21995_12_gram343_run0_eq : (box21995_12_gram342_left.bind (run row21995Orientation.signs 32 0xa532a5b1a2b1a271a3b071baa3b8a187b7a471a4a194a09474919781a9b0a8b0946074baa1b47194a094815360b2b73240b1a091b690b460946074baa1b97385a16498b385b380b3b25360b2b73240b1978191b061b0b690a690b460b310a0b9738585b360b2a2b140b1b351b251b051b460)) = box21995_12_gram343_run0 := by decide +kernel

private def box21995_12_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram343_run0.bind (run row21995Orientation.signs 25 0xa532a5b1a2b1a271a3b071baa3b8a187b7a471a4a194a09474919781a9b0a8b0946074baa1b47194a094815360b2b73240b1))).map Grid.toRows)
private def box21995_12_gram343_run32 : Option (Grid 12) := box21995_12_gram343_run32Rows.map Grid.ofRows
private theorem box21995_12_gram343_run32_eq : (box21995_12_gram343_run0.bind (run row21995Orientation.signs 25 0xa532a5b1a2b1a271a3b071baa3b8a187b7a471a4a194a09474919781a9b0a8b0946074baa1b47194a094815360b2b73240b1)) = box21995_12_gram343_run32 := by decide +kernel

private theorem box21995_12_gram343_run : box21995_12_gram342_left.bind (run row21995Orientation.signs 57 0xa532a5b1a2b1a271a3b071baa3b8a187b7a471a4a194a09474919781a9b0a8b0946074baa1b47194a094815360b2b73240b1a091b690b460946074baa1b97385a16498b385b380b3b25360b2b73240b1978191b061b0b690a690b460b310a0b9738585b360b2a2b140b1b351b251b051b460) = box21995_12_gram343_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0xa532a5b1a2b1a271a3b071baa3b8a187b7a471a4a194a09474919781a9b0a8b0946074baa1b47194a094815360b2b73240b1a091b690b460946074baa1b97385a16498b385b380b3b25360b2b73240b1978191b061b0b690a690b460b310a0b9738585b360b2a2b140b1b351b251b051b460 box21995_12_gram343_run0_eq (box21995_12_gram343_run32_eq)

def box21995_12_gram343 : Tree 12 := .close 57 0xa532a5b1a2b1a271a3b071baa3b8a187b7a471a4a194a09474919781a9b0a8b0946074baa1b47194a094815360b2b73240b1a091b690b460946074baa1b97385a16498b385b380b3b25360b2b73240b1978191b061b0b690a690b460b310a0b9738585b360b2a2b140b1b351b251b051b460
private theorem box21995_12_gram343_checked : box21995_12_gram343.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram342_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram343_run (by decide +kernel)

private def box21995_12_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram342_right.bind (run row21995Orientation.signs 32 0xa971974194b0a1b097a0b4a09460a94074a971a970a991a7a09797a471a4a194a09460b240b1749197819741a9b0b690b460946074baa1b47194a09460b2b73240b1a0919781b690b460946074ba73857194a16498b385b3b753b253815360b24091978191b061b0b690a690b4609460b31074baa0b9738598b385b3b75360b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_12_gram344_run0 : Option (Grid 12) := box21995_12_gram344_run0Rows.map Grid.ofRows
private theorem box21995_12_gram344_run0_eq : (box21995_12_gram342_right.bind (run row21995Orientation.signs 32 0xa971974194b0a1b097a0b4a09460a94074a971a970a991a7a09797a471a4a194a09460b240b1749197819741a9b0b690b460946074baa1b47194a09460b2b73240b1a0919781b690b460946074ba73857194a16498b385b3b753b253815360b24091978191b061b0b690a690b4609460b31074baa0b9738598b385b3b75360b240b1b351b251b051b460)) = box21995_12_gram344_run0 := by decide +kernel

private def box21995_12_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram344_run0.bind (run row21995Orientation.signs 32 0xa971974194b0a1b097a0b4a09460a94074a971a970a991a7a09797a471a4a194a09460b240b1749197819741a9b0b690b460946074baa1b47194a09460b2b73240b1a0919781b690b460))).map Grid.toRows)
private def box21995_12_gram344_run32 : Option (Grid 12) := box21995_12_gram344_run32Rows.map Grid.ofRows
private theorem box21995_12_gram344_run32_eq : (box21995_12_gram344_run0.bind (run row21995Orientation.signs 32 0xa971974194b0a1b097a0b4a09460a94074a971a970a991a7a09797a471a4a194a09460b240b1749197819741a9b0b690b460946074baa1b47194a09460b2b73240b1a0919781b690b460)) = box21995_12_gram344_run32 := by decide +kernel

private def box21995_12_gram344_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram344_run32.bind (run row21995Orientation.signs 5 0xa971974194b0a1b097a0))).map Grid.toRows)
private def box21995_12_gram344_run64 : Option (Grid 12) := box21995_12_gram344_run64Rows.map Grid.ofRows
private theorem box21995_12_gram344_run64_eq : (box21995_12_gram344_run32.bind (run row21995Orientation.signs 5 0xa971974194b0a1b097a0)) = box21995_12_gram344_run64 := by decide +kernel

private theorem box21995_12_gram344_run : box21995_12_gram342_right.bind (run row21995Orientation.signs 69 0xa971974194b0a1b097a0b4a09460a94074a971a970a991a7a09797a471a4a194a09460b240b1749197819741a9b0b690b460946074baa1b47194a09460b2b73240b1a0919781b690b460946074ba73857194a16498b385b3b753b253815360b24091978191b061b0b690a690b4609460b31074baa0b9738598b385b3b75360b240b1b351b251b051b460) = box21995_12_gram344_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0xa971974194b0a1b097a0b4a09460a94074a971a970a991a7a09797a471a4a194a09460b240b1749197819741a9b0b690b460946074baa1b47194a09460b2b73240b1a0919781b690b460946074ba73857194a16498b385b3b753b253815360b24091978191b061b0b690a690b4609460b31074baa0b9738598b385b3b75360b240b1b351b251b051b460 box21995_12_gram344_run0_eq (run_from_eq row21995Orientation.signs 32 5 0xa971974194b0a1b097a0b4a09460a94074a971a970a991a7a09797a471a4a194a09460b240b1749197819741a9b0b690b460946074baa1b47194a09460b2b73240b1a0919781b690b460 box21995_12_gram344_run32_eq (box21995_12_gram344_run64_eq))

def box21995_12_gram344 : Tree 12 := .close 69 0xa971974194b0a1b097a0b4a09460a94074a971a970a991a7a09797a471a4a194a09460b240b1749197819741a9b0b690b460946074baa1b47194a09460b2b73240b1a0919781b690b460946074ba73857194a16498b385b3b753b253815360b24091978191b061b0b690a690b4609460b31074baa0b9738598b385b3b75360b240b1b351b251b051b460
private theorem box21995_12_gram344_checked : box21995_12_gram344.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram342_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram344_run (by decide +kernel)

def box21995_12_gram342 : Tree 12 := .split 47 0x4091946040919460409194604091b690946060b24091b690946060b2753271324091b6909460738560b275324091b69094607385815360b27532a09191b0b6907120321097b885b39083b7538053a0b27032b351b251b051325021505310 1 11 (123435433934071) box21995_12_gram343 box21995_12_gram344
private theorem box21995_12_gram342_checked : box21995_12_gram342.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram341_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram342_run box21995_12_gram342_left_eq box21995_12_gram342_right_eq box21995_12_gram343_checked box21995_12_gram344_checked

private def box21995_12_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram341_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa194a16461b0a6909460b72060b2a091409191b0b6909460a1b9a0b9a2b39083a0b260b291b0b6907120a3b980b39083b753b25380537032b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram345_run0 : Option (Grid 12) := box21995_12_gram345_run0Rows.map Grid.ofRows
private theorem box21995_12_gram345_run0_eq : (box21995_12_gram341_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa194a16461b0a6909460b72060b2a091409191b0b6909460a1b9a0b9a2b39083a0b260b291b0b6907120a3b980b39083b753b25380537032b351b251b051325021505310)) = box21995_12_gram345_run0 := by decide +kernel

private def box21995_12_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram345_run0.bind (run row21995Orientation.signs 7 0xa072a2b1a0b1a27171baa194a164))).map Grid.toRows)
private def box21995_12_gram345_run32 : Option (Grid 12) := box21995_12_gram345_run32Rows.map Grid.ofRows
private theorem box21995_12_gram345_run32_eq : (box21995_12_gram345_run0.bind (run row21995Orientation.signs 7 0xa072a2b1a0b1a27171baa194a164)) = box21995_12_gram345_run32 := by decide +kernel

private theorem box21995_12_gram345_run : box21995_12_gram341_right.bind (run row21995Orientation.signs 39 0xa072a2b1a0b1a27171baa194a16461b0a6909460b72060b2a091409191b0b6909460a1b9a0b9a2b39083a0b260b291b0b6907120a3b980b39083b753b25380537032b351b251b051325021505310) = box21995_12_gram345_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0xa072a2b1a0b1a27171baa194a16461b0a6909460b72060b2a091409191b0b6909460a1b9a0b9a2b39083a0b260b291b0b6907120a3b980b39083b753b25380537032b351b251b051325021505310 box21995_12_gram345_run0_eq (box21995_12_gram345_run32_eq)

def box21995_12_gram345 : Tree 12 := .close 39 0xa072a2b1a0b1a27171baa194a16461b0a6909460b72060b2a091409191b0b6909460a1b9a0b9a2b39083a0b260b291b0b6907120a3b980b39083b753b25380537032b351b251b051325021505310
private theorem box21995_12_gram345_checked : box21995_12_gram345.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram341_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram345_run (by decide +kernel)

def box21995_12_gram341 : Tree 12 := .split 5 0xa1b991b098b3b351b051 0 5 (203220157994468) box21995_12_gram342 box21995_12_gram345
private theorem box21995_12_gram341_checked : box21995_12_gram341.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram333_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram341_run box21995_12_gram341_left_eq box21995_12_gram341_right_eq box21995_12_gram342_checked box21995_12_gram345_checked

def box21995_12_gram333 : Tree 12 := .split 2 0x73855310 1 11 (120668369006939) box21995_12_gram334 box21995_12_gram341
theorem box21995_12_gram333_checked : box21995_12_gram333.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram317_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram333_run box21995_12_gram333_left_eq box21995_12_gram333_right_eq box21995_12_gram334_checked box21995_12_gram341_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
