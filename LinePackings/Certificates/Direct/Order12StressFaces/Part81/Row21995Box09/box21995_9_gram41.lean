module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

/-! # Gram checks for row 21995 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_9_gram41_run : box21995_9_gram31_right.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram31_right :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram31_right

private def box21995_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram31_right 0 0 0 5 (175242808594945) false).map Grid.toRows)
private def box21995_9_gram41_left : Option (Grid 12) := box21995_9_gram41_leftRows.map Grid.ofRows
private theorem box21995_9_gram41_left_eq : splitChild? row21995Orientation.signs box21995_9_gram31_right 0 0 0 5 (175242808594945) false = box21995_9_gram41_left := by decide +kernel

private def box21995_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram31_right 0 0 0 5 (175242808594945) true).map Grid.toRows)
private def box21995_9_gram41_right : Option (Grid 12) := box21995_9_gram41_rightRows.map Grid.ofRows
private theorem box21995_9_gram41_right_eq : splitChild? row21995Orientation.signs box21995_9_gram31_right 0 0 0 5 (175242808594945) true = box21995_9_gram41_right := by decide +kernel

private def box21995_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram41_left.bind (run row21995Orientation.signs 19 0xa8b77385b7812130712032107532713221303210738570532130b7203210b251b05121505310))).map Grid.toRows)
private def box21995_9_gram42_run0 : Option (Grid 12) := box21995_9_gram42_run0Rows.map Grid.ofRows
private theorem box21995_9_gram42_run0_eq : (box21995_9_gram41_left.bind (run row21995Orientation.signs 19 0xa8b77385b7812130712032107532713221303210738570532130b7203210b251b05121505310)) = box21995_9_gram42_run0 := by decide +kernel

private theorem box21995_9_gram42_run : box21995_9_gram41_left.bind (run row21995Orientation.signs 19 0xa8b77385b7812130712032107532713221303210738570532130b7203210b251b05121505310) = box21995_9_gram42_run0 :=
  box21995_9_gram42_run0_eq

private def box21995_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram42_run0 0 0 1 11 (86261435337565) false).map Grid.toRows)
private def box21995_9_gram42_left : Option (Grid 12) := box21995_9_gram42_leftRows.map Grid.ofRows
private theorem box21995_9_gram42_left_eq : splitChild? row21995Orientation.signs box21995_9_gram42_run0 0 0 1 11 (86261435337565) false = box21995_9_gram42_left := by decide +kernel

private def box21995_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram42_run0 0 0 1 11 (86261435337565) true).map Grid.toRows)
private def box21995_9_gram42_right : Option (Grid 12) := box21995_9_gram42_rightRows.map Grid.ofRows
private theorem box21995_9_gram42_right_eq : splitChild? row21995Orientation.signs box21995_9_gram42_run0 0 0 1 11 (86261435337565) true = box21995_9_gram42_right := by decide +kernel

private def box21995_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram42_left.bind (run row21995Orientation.signs 32 0xa872a8b1a2b182b18271b261b62181ba71baa28761a4a16461b2b7327132a8b1a6b0b690a1b8a0877385a164908382538153805370537532a8b185b1a0b1a6b0a1b8a0877385a16498b3815361b2753285b1a6b0b690b310a8b7a187a0877385815380537053a0b2753285b1b781b251b051))).map Grid.toRows)
private def box21995_9_gram43_run0 : Option (Grid 12) := box21995_9_gram43_run0Rows.map Grid.ofRows
private theorem box21995_9_gram43_run0_eq : (box21995_9_gram42_left.bind (run row21995Orientation.signs 32 0xa872a8b1a2b182b18271b261b62181ba71baa28761a4a16461b2b7327132a8b1a6b0b690a1b8a0877385a164908382538153805370537532a8b185b1a0b1a6b0a1b8a0877385a16498b3815361b2753285b1a6b0b690b310a8b7a187a0877385815380537053a0b2753285b1b781b251b051)) = box21995_9_gram43_run0 := by decide +kernel

private def box21995_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram43_run0.bind (run row21995Orientation.signs 25 0xa872a8b1a2b182b18271b261b62181ba71baa28761a4a16461b2b7327132a8b1a6b0b690a1b8a0877385a164908382538153))).map Grid.toRows)
private def box21995_9_gram43_run32 : Option (Grid 12) := box21995_9_gram43_run32Rows.map Grid.ofRows
private theorem box21995_9_gram43_run32_eq : (box21995_9_gram43_run0.bind (run row21995Orientation.signs 25 0xa872a8b1a2b182b18271b261b62181ba71baa28761a4a16461b2b7327132a8b1a6b0b690a1b8a0877385a164908382538153)) = box21995_9_gram43_run32 := by decide +kernel

private theorem box21995_9_gram43_run : box21995_9_gram42_left.bind (run row21995Orientation.signs 57 0xa872a8b1a2b182b18271b261b62181ba71baa28761a4a16461b2b7327132a8b1a6b0b690a1b8a0877385a164908382538153805370537532a8b185b1a0b1a6b0a1b8a0877385a16498b3815361b2753285b1a6b0b690b310a8b7a187a0877385815380537053a0b2753285b1b781b251b051) = box21995_9_gram43_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0xa872a8b1a2b182b18271b261b62181ba71baa28761a4a16461b2b7327132a8b1a6b0b690a1b8a0877385a164908382538153805370537532a8b185b1a0b1a6b0a1b8a0877385a16498b3815361b2753285b1a6b0b690b310a8b7a187a0877385815380537053a0b2753285b1b781b251b051 box21995_9_gram43_run0_eq (box21995_9_gram43_run32_eq)

def box21995_9_gram43 : Tree 12 := .close 57 0xa872a8b1a2b182b18271b261b62181ba71baa28761a4a16461b2b7327132a8b1a6b0b690a1b8a0877385a164908382538153805370537532a8b185b1a0b1a6b0a1b8a0877385a16498b3815361b2753285b1a6b0b690b310a8b7a187a0877385815380537053a0b2753285b1b781b251b051
private theorem box21995_9_gram43_checked : box21995_9_gram43.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram43_run (by decide +kernel)

private def box21995_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram42_right.bind (run row21995Orientation.signs 32 0xa18771b5a875a5327532a8b1a5b1a2b1b781a271a321732171baa3b8a1b8a8b77385a164a273b7327532713285b1b781a6b0a3b071baa3b8a0877385a164815380537053b7327532703285b1a0b1a091a6b0a1b0a8b7a287a187a0877385a1648253815380537053b732753285b1a091a6b0a8b7a0877385a16481538053705361b2b732753285b1a6b091b0b690b310a8b7a0877385815380537053a0b2b732753285b1b351b251b051))).map Grid.toRows)
private def box21995_9_gram44_run0 : Option (Grid 12) := box21995_9_gram44_run0Rows.map Grid.ofRows
private theorem box21995_9_gram44_run0_eq : (box21995_9_gram42_right.bind (run row21995Orientation.signs 32 0xa18771b5a875a5327532a8b1a5b1a2b1b781a271a321732171baa3b8a1b8a8b77385a164a273b7327532713285b1b781a6b0a3b071baa3b8a0877385a164815380537053b7327532703285b1a0b1a091a6b0a1b0a8b7a287a187a0877385a1648253815380537053b732753285b1a091a6b0a8b7a0877385a16481538053705361b2b732753285b1a6b091b0b690b310a8b7a0877385815380537053a0b2b732753285b1b351b251b051)) = box21995_9_gram44_run0 := by decide +kernel

private def box21995_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram44_run0.bind (run row21995Orientation.signs 32 0xa18771b5a875a5327532a8b1a5b1a2b1b781a271a321732171baa3b8a1b8a8b77385a164a273b7327532713285b1b781a6b0a3b071baa3b8a0877385a164815380537053b7327532703285b1a0b1a091a6b0a1b0a8b7a287a187a0877385a1648253815380537053b732))).map Grid.toRows)
private def box21995_9_gram44_run32 : Option (Grid 12) := box21995_9_gram44_run32Rows.map Grid.ofRows
private theorem box21995_9_gram44_run32_eq : (box21995_9_gram44_run0.bind (run row21995Orientation.signs 32 0xa18771b5a875a5327532a8b1a5b1a2b1b781a271a321732171baa3b8a1b8a8b77385a164a273b7327532713285b1b781a6b0a3b071baa3b8a0877385a164815380537053b7327532703285b1a0b1a091a6b0a1b0a8b7a287a187a0877385a1648253815380537053b732)) = box21995_9_gram44_run32 := by decide +kernel

private def box21995_9_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram44_run32.bind (run row21995Orientation.signs 21 0xa18771b5a875a5327532a8b1a5b1a2b1b781a271a321732171baa3b8a1b8a8b77385a164a273b7327532))).map Grid.toRows)
private def box21995_9_gram44_run64 : Option (Grid 12) := box21995_9_gram44_run64Rows.map Grid.ofRows
private theorem box21995_9_gram44_run64_eq : (box21995_9_gram44_run32.bind (run row21995Orientation.signs 21 0xa18771b5a875a5327532a8b1a5b1a2b1b781a271a321732171baa3b8a1b8a8b77385a164a273b7327532)) = box21995_9_gram44_run64 := by decide +kernel

private theorem box21995_9_gram44_run : box21995_9_gram42_right.bind (run row21995Orientation.signs 85 0xa18771b5a875a5327532a8b1a5b1a2b1b781a271a321732171baa3b8a1b8a8b77385a164a273b7327532713285b1b781a6b0a3b071baa3b8a0877385a164815380537053b7327532703285b1a0b1a091a6b0a1b0a8b7a287a187a0877385a1648253815380537053b732753285b1a091a6b0a8b7a0877385a16481538053705361b2b732753285b1a6b091b0b690b310a8b7a0877385815380537053a0b2b732753285b1b351b251b051) = box21995_9_gram44_run64 :=
  run_from_eq row21995Orientation.signs 32 53 0xa18771b5a875a5327532a8b1a5b1a2b1b781a271a321732171baa3b8a1b8a8b77385a164a273b7327532713285b1b781a6b0a3b071baa3b8a0877385a164815380537053b7327532703285b1a0b1a091a6b0a1b0a8b7a287a187a0877385a1648253815380537053b732753285b1a091a6b0a8b7a0877385a16481538053705361b2b732753285b1a6b091b0b690b310a8b7a0877385815380537053a0b2b732753285b1b351b251b051 box21995_9_gram44_run0_eq (run_from_eq row21995Orientation.signs 32 21 0xa18771b5a875a5327532a8b1a5b1a2b1b781a271a321732171baa3b8a1b8a8b77385a164a273b7327532713285b1b781a6b0a3b071baa3b8a0877385a164815380537053b7327532703285b1a0b1a091a6b0a1b0a8b7a287a187a0877385a1648253815380537053b732 box21995_9_gram44_run32_eq (box21995_9_gram44_run64_eq))

def box21995_9_gram44 : Tree 12 := .close 85 0xa18771b5a875a5327532a8b1a5b1a2b1b781a271a321732171baa3b8a1b8a8b77385a164a273b7327532713285b1b781a6b0a3b071baa3b8a0877385a164815380537053b7327532703285b1a0b1a091a6b0a1b0a8b7a287a187a0877385a1648253815380537053b732753285b1a091a6b0a8b7a0877385a16481538053705361b2b732753285b1a6b091b0b690b310a8b7a0877385815380537053a0b2b732753285b1b351b251b051
private theorem box21995_9_gram44_checked : box21995_9_gram44.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram44_run (by decide +kernel)

def box21995_9_gram42 : Tree 12 := .split 19 0xa8b77385b7812130712032107532713221303210738570532130b7203210b251b05121505310 1 11 (86261435337565) box21995_9_gram43 box21995_9_gram44
private theorem box21995_9_gram42_checked : box21995_9_gram42.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram42_run box21995_9_gram42_left_eq box21995_9_gram42_right_eq box21995_9_gram43_checked box21995_9_gram44_checked

private def box21995_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram41_right.bind (run row21995Orientation.signs 2 0x32505310))).map Grid.toRows)
private def box21995_9_gram45_run0 : Option (Grid 12) := box21995_9_gram45_run0Rows.map Grid.ofRows
private theorem box21995_9_gram45_run0_eq : (box21995_9_gram41_right.bind (run row21995Orientation.signs 2 0x32505310)) = box21995_9_gram45_run0 := by decide +kernel

private theorem box21995_9_gram45_run : box21995_9_gram41_right.bind (run row21995Orientation.signs 2 0x32505310) = box21995_9_gram45_run0 :=
  box21995_9_gram45_run0_eq

private def box21995_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram45_run0 0 0 1 11 (86261435337565) false).map Grid.toRows)
private def box21995_9_gram45_left : Option (Grid 12) := box21995_9_gram45_leftRows.map Grid.ofRows
private theorem box21995_9_gram45_left_eq : splitChild? row21995Orientation.signs box21995_9_gram45_run0 0 0 1 11 (86261435337565) false = box21995_9_gram45_left := by decide +kernel

private def box21995_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram45_run0 0 0 1 11 (86261435337565) true).map Grid.toRows)
private def box21995_9_gram45_right : Option (Grid 12) := box21995_9_gram45_rightRows.map Grid.ofRows
private theorem box21995_9_gram45_right_eq : splitChild? row21995Orientation.signs box21995_9_gram45_run0 0 0 1 11 (86261435337565) true = box21995_9_gram45_right := by decide +kernel

private def box21995_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram45_left.bind (run row21995Orientation.signs 18 0x7385753254b1b46073857532405154b1b460b6907385908398b3b3108253805385b1b051))).map Grid.toRows)
private def box21995_9_gram46_run0 : Option (Grid 12) := box21995_9_gram46_run0Rows.map Grid.ofRows
private theorem box21995_9_gram46_run0_eq : (box21995_9_gram45_left.bind (run row21995Orientation.signs 18 0x7385753254b1b46073857532405154b1b460b6907385908398b3b3108253805385b1b051)) = box21995_9_gram46_run0 := by decide +kernel

private theorem box21995_9_gram46_run : box21995_9_gram45_left.bind (run row21995Orientation.signs 18 0x7385753254b1b46073857532405154b1b460b6907385908398b3b3108253805385b1b051) = box21995_9_gram46_run0 :=
  box21995_9_gram46_run0_eq

private def box21995_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram46_run0 0 0 0 5 (180616047530427) false).map Grid.toRows)
private def box21995_9_gram46_left : Option (Grid 12) := box21995_9_gram46_leftRows.map Grid.ofRows
private theorem box21995_9_gram46_left_eq : splitChild? row21995Orientation.signs box21995_9_gram46_run0 0 0 0 5 (180616047530427) false = box21995_9_gram46_left := by decide +kernel

private def box21995_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram46_run0 0 0 0 5 (180616047530427) true).map Grid.toRows)
private def box21995_9_gram46_right : Option (Grid 12) := box21995_9_gram46_rightRows.map Grid.ofRows
private theorem box21995_9_gram46_right_eq : splitChild? row21995Orientation.signs box21995_9_gram46_run0 0 0 0 5 (180616047530427) true = box21995_9_gram46_right := by decide +kernel

private def box21995_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram46_left.bind (run row21995Orientation.signs 32 0xa175a5b471a4a16461b2a53275327132a6b154b1a2b1b481a321b690b46084ba74baa3b8a1b8a287738561a4a1649083825361b2b7327532a8b185b184b174b140b1b4a18491a6b091b0b690b4909460a1b8a8b7a187a0877385a16498b3908381538053705361b2b732753285b1b7818451a6b0b69071208410b3103210a087738598b3815380537053a8b2a0b27532713282b1b351b251b0514051325021505310))).map Grid.toRows)
private def box21995_9_gram47_run0 : Option (Grid 12) := box21995_9_gram47_run0Rows.map Grid.ofRows
private theorem box21995_9_gram47_run0_eq : (box21995_9_gram46_left.bind (run row21995Orientation.signs 32 0xa175a5b471a4a16461b2a53275327132a6b154b1a2b1b481a321b690b46084ba74baa3b8a1b8a287738561a4a1649083825361b2b7327532a8b185b184b174b140b1b4a18491a6b091b0b690b4909460a1b8a8b7a187a0877385a16498b3908381538053705361b2b732753285b1b7818451a6b0b69071208410b3103210a087738598b3815380537053a8b2a0b27532713282b1b351b251b0514051325021505310)) = box21995_9_gram47_run0 := by decide +kernel

private def box21995_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram47_run0.bind (run row21995Orientation.signs 32 0xa175a5b471a4a16461b2a53275327132a6b154b1a2b1b481a321b690b46084ba74baa3b8a1b8a287738561a4a1649083825361b2b7327532a8b185b184b174b140b1b4a18491a6b091b0b690b4909460a1b8a8b7a187a0877385a16498b390838153))).map Grid.toRows)
private def box21995_9_gram47_run32 : Option (Grid 12) := box21995_9_gram47_run32Rows.map Grid.ofRows
private theorem box21995_9_gram47_run32_eq : (box21995_9_gram47_run0.bind (run row21995Orientation.signs 32 0xa175a5b471a4a16461b2a53275327132a6b154b1a2b1b481a321b690b46084ba74baa3b8a1b8a287738561a4a1649083825361b2b7327532a8b185b184b174b140b1b4a18491a6b091b0b690b4909460a1b8a8b7a187a0877385a16498b390838153)) = box21995_9_gram47_run32 := by decide +kernel

private def box21995_9_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram47_run32.bind (run row21995Orientation.signs 17 0xa175a5b471a4a16461b2a53275327132a6b154b1a2b1b481a321b690b46084ba74ba))).map Grid.toRows)
private def box21995_9_gram47_run64 : Option (Grid 12) := box21995_9_gram47_run64Rows.map Grid.ofRows
private theorem box21995_9_gram47_run64_eq : (box21995_9_gram47_run32.bind (run row21995Orientation.signs 17 0xa175a5b471a4a16461b2a53275327132a6b154b1a2b1b481a321b690b46084ba74ba)) = box21995_9_gram47_run64 := by decide +kernel

private theorem box21995_9_gram47_run : box21995_9_gram46_left.bind (run row21995Orientation.signs 81 0xa175a5b471a4a16461b2a53275327132a6b154b1a2b1b481a321b690b46084ba74baa3b8a1b8a287738561a4a1649083825361b2b7327532a8b185b184b174b140b1b4a18491a6b091b0b690b4909460a1b8a8b7a187a0877385a16498b3908381538053705361b2b732753285b1b7818451a6b0b69071208410b3103210a087738598b3815380537053a8b2a0b27532713282b1b351b251b0514051325021505310) = box21995_9_gram47_run64 :=
  run_from_eq row21995Orientation.signs 32 49 0xa175a5b471a4a16461b2a53275327132a6b154b1a2b1b481a321b690b46084ba74baa3b8a1b8a287738561a4a1649083825361b2b7327532a8b185b184b174b140b1b4a18491a6b091b0b690b4909460a1b8a8b7a187a0877385a16498b3908381538053705361b2b732753285b1b7818451a6b0b69071208410b3103210a087738598b3815380537053a8b2a0b27532713282b1b351b251b0514051325021505310 box21995_9_gram47_run0_eq (run_from_eq row21995Orientation.signs 32 17 0xa175a5b471a4a16461b2a53275327132a6b154b1a2b1b481a321b690b46084ba74baa3b8a1b8a287738561a4a1649083825361b2b7327532a8b185b184b174b140b1b4a18491a6b091b0b690b4909460a1b8a8b7a187a0877385a16498b390838153 box21995_9_gram47_run32_eq (box21995_9_gram47_run64_eq))

def box21995_9_gram47 : Tree 12 := .close 81 0xa175a5b471a4a16461b2a53275327132a6b154b1a2b1b481a321b690b46084ba74baa3b8a1b8a287738561a4a1649083825361b2b7327532a8b185b184b174b140b1b4a18491a6b091b0b690b4909460a1b8a8b7a187a0877385a16498b3908381538053705361b2b732753285b1b7818451a6b0b69071208410b3103210a087738598b3815380537053a8b2a0b27532713282b1b351b251b0514051325021505310
private theorem box21995_9_gram47_checked : box21995_9_gram47.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram47_run (by decide +kernel)

private def box21995_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram46_right.bind (run row21995Orientation.signs 32 0x4062605265b142b160b140b1b481b261b621b460b64084ba61a4a8b184b140b1b4a1a6b0b690b460a1b8a8b7a164a0b3908365b2a0b1b78184514051a6b061b0b690a3b8a8b7a1878475a16498b3a0b39083b732713274b154b1b781a6b0b690b4607120b3103210a3b8a087738598b3908380537053a8b261b2a0b2b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram48_run0 : Option (Grid 12) := box21995_9_gram48_run0Rows.map Grid.ofRows
private theorem box21995_9_gram48_run0_eq : (box21995_9_gram46_right.bind (run row21995Orientation.signs 32 0x4062605265b142b160b140b1b481b261b621b460b64084ba61a4a8b184b140b1b4a1a6b0b690b460a1b8a8b7a164a0b3908365b2a0b1b78184514051a6b061b0b690a3b8a8b7a1878475a16498b3a0b39083b732713274b154b1b781a6b0b690b4607120b3103210a3b8a087738598b3908380537053a8b261b2a0b2b73275327132b351b251b051325021505310)) = box21995_9_gram48_run0 := by decide +kernel

private def box21995_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram48_run0.bind (run row21995Orientation.signs 32 0x4062605265b142b160b140b1b481b261b621b460b64084ba61a4a8b184b140b1b4a1a6b0b690b460a1b8a8b7a164a0b3908365b2a0b1b78184514051a6b061b0b690a3b8a8b7a1878475a16498b3))).map Grid.toRows)
private def box21995_9_gram48_run32 : Option (Grid 12) := box21995_9_gram48_run32Rows.map Grid.ofRows
private theorem box21995_9_gram48_run32_eq : (box21995_9_gram48_run0.bind (run row21995Orientation.signs 32 0x4062605265b142b160b140b1b481b261b621b460b64084ba61a4a8b184b140b1b4a1a6b0b690b460a1b8a8b7a164a0b3908365b2a0b1b78184514051a6b061b0b690a3b8a8b7a1878475a16498b3)) = box21995_9_gram48_run32 := by decide +kernel

private def box21995_9_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram48_run32.bind (run row21995Orientation.signs 7 0x4062605265b142b160b140b1b481))).map Grid.toRows)
private def box21995_9_gram48_run64 : Option (Grid 12) := box21995_9_gram48_run64Rows.map Grid.ofRows
private theorem box21995_9_gram48_run64_eq : (box21995_9_gram48_run32.bind (run row21995Orientation.signs 7 0x4062605265b142b160b140b1b481)) = box21995_9_gram48_run64 := by decide +kernel

private theorem box21995_9_gram48_run : box21995_9_gram46_right.bind (run row21995Orientation.signs 71 0x4062605265b142b160b140b1b481b261b621b460b64084ba61a4a8b184b140b1b4a1a6b0b690b460a1b8a8b7a164a0b3908365b2a0b1b78184514051a6b061b0b690a3b8a8b7a1878475a16498b3a0b39083b732713274b154b1b781a6b0b690b4607120b3103210a3b8a087738598b3908380537053a8b261b2a0b2b73275327132b351b251b051325021505310) = box21995_9_gram48_run64 :=
  run_from_eq row21995Orientation.signs 32 39 0x4062605265b142b160b140b1b481b261b621b460b64084ba61a4a8b184b140b1b4a1a6b0b690b460a1b8a8b7a164a0b3908365b2a0b1b78184514051a6b061b0b690a3b8a8b7a1878475a16498b3a0b39083b732713274b154b1b781a6b0b690b4607120b3103210a3b8a087738598b3908380537053a8b261b2a0b2b73275327132b351b251b051325021505310 box21995_9_gram48_run0_eq (run_from_eq row21995Orientation.signs 32 7 0x4062605265b142b160b140b1b481b261b621b460b64084ba61a4a8b184b140b1b4a1a6b0b690b460a1b8a8b7a164a0b3908365b2a0b1b78184514051a6b061b0b690a3b8a8b7a1878475a16498b3 box21995_9_gram48_run32_eq (box21995_9_gram48_run64_eq))

def box21995_9_gram48 : Tree 12 := .close 71 0x4062605265b142b160b140b1b481b261b621b460b64084ba61a4a8b184b140b1b4a1a6b0b690b460a1b8a8b7a164a0b3908365b2a0b1b78184514051a6b061b0b690a3b8a8b7a1878475a16498b3a0b39083b732713274b154b1b781a6b0b690b4607120b3103210a3b8a087738598b3908380537053a8b261b2a0b2b73275327132b351b251b051325021505310
private theorem box21995_9_gram48_checked : box21995_9_gram48.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram48_run (by decide +kernel)

def box21995_9_gram46 : Tree 12 := .split 18 0x7385753254b1b46073857532405154b1b460b6907385908398b3b3108253805385b1b051 0 5 (180616047530427) box21995_9_gram47 box21995_9_gram48
private theorem box21995_9_gram46_checked : box21995_9_gram46.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram46_run box21995_9_gram46_left_eq box21995_9_gram46_right_eq box21995_9_gram47_checked box21995_9_gram48_checked

private def box21995_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram45_right.bind (run row21995Orientation.signs 6 0x7385753273857532738585b1))).map Grid.toRows)
private def box21995_9_gram49_run0 : Option (Grid 12) := box21995_9_gram49_run0Rows.map Grid.ofRows
private theorem box21995_9_gram49_run0_eq : (box21995_9_gram45_right.bind (run row21995Orientation.signs 6 0x7385753273857532738585b1)) = box21995_9_gram49_run0 := by decide +kernel

private theorem box21995_9_gram49_run : box21995_9_gram45_right.bind (run row21995Orientation.signs 6 0x7385753273857532738585b1) = box21995_9_gram49_run0 :=
  box21995_9_gram49_run0_eq

private def box21995_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram49_run0 0 0 0 5 (180616047530427) false).map Grid.toRows)
private def box21995_9_gram49_left : Option (Grid 12) := box21995_9_gram49_leftRows.map Grid.ofRows
private theorem box21995_9_gram49_left_eq : splitChild? row21995Orientation.signs box21995_9_gram49_run0 0 0 0 5 (180616047530427) false = box21995_9_gram49_left := by decide +kernel

private def box21995_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram49_run0 0 0 0 5 (180616047530427) true).map Grid.toRows)
private def box21995_9_gram49_right : Option (Grid 12) := box21995_9_gram49_rightRows.map Grid.ofRows
private theorem box21995_9_gram49_right_eq : splitChild? row21995Orientation.signs box21995_9_gram49_run0 0 0 0 5 (180616047530427) true = box21995_9_gram49_right := by decide +kernel

private def box21995_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram49_left.bind (run row21995Orientation.signs 32 0x21a7a287a187219671b571a461a4a16492a39283a27382537532a8b185b174b1a2b1b7818271a6b0a3b0b69074ba71baa3b8a1b8a8b7a187a0877385a164908381538053705361b2b7327532713285b1a0b1a091b781a6b091b0b690b460a8b7a187a0877385a16498b39083815380537053a8b261b2b7327532713285b182b1b781a6b0b690b3103210a087738598b3815380537053a8b2a0b2b7327532713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram50_run0 : Option (Grid 12) := box21995_9_gram50_run0Rows.map Grid.ofRows
private theorem box21995_9_gram50_run0_eq : (box21995_9_gram49_left.bind (run row21995Orientation.signs 32 0x21a7a287a187219671b571a461a4a16492a39283a27382537532a8b185b174b1a2b1b7818271a6b0a3b0b69074ba71baa3b8a1b8a8b7a187a0877385a164908381538053705361b2b7327532713285b1a0b1a091b781a6b091b0b690b460a8b7a187a0877385a16498b39083815380537053a8b261b2b7327532713285b182b1b781a6b0b690b3103210a087738598b3815380537053a8b2a0b2b7327532713282b1b351b251b051325021505310)) = box21995_9_gram50_run0 := by decide +kernel

private def box21995_9_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram50_run0.bind (run row21995Orientation.signs 32 0x21a7a287a187219671b571a461a4a16492a39283a27382537532a8b185b174b1a2b1b7818271a6b0a3b0b69074ba71baa3b8a1b8a8b7a187a0877385a164908381538053705361b2b7327532713285b1a0b1a091b781a6b091b0b690b460a8b7a187a0877385a16498b390838153))).map Grid.toRows)
private def box21995_9_gram50_run32 : Option (Grid 12) := box21995_9_gram50_run32Rows.map Grid.ofRows
private theorem box21995_9_gram50_run32_eq : (box21995_9_gram50_run0.bind (run row21995Orientation.signs 32 0x21a7a287a187219671b571a461a4a16492a39283a27382537532a8b185b174b1a2b1b7818271a6b0a3b0b69074ba71baa3b8a1b8a8b7a187a0877385a164908381538053705361b2b7327532713285b1a0b1a091b781a6b091b0b690b460a8b7a187a0877385a16498b390838153)) = box21995_9_gram50_run32 := by decide +kernel

private def box21995_9_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram50_run32.bind (run row21995Orientation.signs 23 0x21a7a287a187219671b571a461a4a16492a39283a27382537532a8b185b174b1a2b1b7818271a6b0a3b0b69074ba))).map Grid.toRows)
private def box21995_9_gram50_run64 : Option (Grid 12) := box21995_9_gram50_run64Rows.map Grid.ofRows
private theorem box21995_9_gram50_run64_eq : (box21995_9_gram50_run32.bind (run row21995Orientation.signs 23 0x21a7a287a187219671b571a461a4a16492a39283a27382537532a8b185b174b1a2b1b7818271a6b0a3b0b69074ba)) = box21995_9_gram50_run64 := by decide +kernel

private theorem box21995_9_gram50_run : box21995_9_gram49_left.bind (run row21995Orientation.signs 87 0x21a7a287a187219671b571a461a4a16492a39283a27382537532a8b185b174b1a2b1b7818271a6b0a3b0b69074ba71baa3b8a1b8a8b7a187a0877385a164908381538053705361b2b7327532713285b1a0b1a091b781a6b091b0b690b460a8b7a187a0877385a16498b39083815380537053a8b261b2b7327532713285b182b1b781a6b0b690b3103210a087738598b3815380537053a8b2a0b2b7327532713282b1b351b251b051325021505310) = box21995_9_gram50_run64 :=
  run_from_eq row21995Orientation.signs 32 55 0x21a7a287a187219671b571a461a4a16492a39283a27382537532a8b185b174b1a2b1b7818271a6b0a3b0b69074ba71baa3b8a1b8a8b7a187a0877385a164908381538053705361b2b7327532713285b1a0b1a091b781a6b091b0b690b460a8b7a187a0877385a16498b39083815380537053a8b261b2b7327532713285b182b1b781a6b0b690b3103210a087738598b3815380537053a8b2a0b2b7327532713282b1b351b251b051325021505310 box21995_9_gram50_run0_eq (run_from_eq row21995Orientation.signs 32 23 0x21a7a287a187219671b571a461a4a16492a39283a27382537532a8b185b174b1a2b1b7818271a6b0a3b0b69074ba71baa3b8a1b8a8b7a187a0877385a164908381538053705361b2b7327532713285b1a0b1a091b781a6b091b0b690b460a8b7a187a0877385a16498b390838153 box21995_9_gram50_run32_eq (box21995_9_gram50_run64_eq))

def box21995_9_gram50 : Tree 12 := .close 87 0x21a7a287a187219671b571a461a4a16492a39283a27382537532a8b185b174b1a2b1b7818271a6b0a3b0b69074ba71baa3b8a1b8a8b7a187a0877385a164908381538053705361b2b7327532713285b1a0b1a091b781a6b091b0b690b460a8b7a187a0877385a16498b39083815380537053a8b261b2b7327532713285b182b1b781a6b0b690b3103210a087738598b3815380537053a8b2a0b2b7327532713282b1b351b251b051325021505310
private theorem box21995_9_gram50_checked : box21995_9_gram50.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram50_run (by decide +kernel)

private def box21995_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram49_right.bind (run row21995Orientation.signs 32 0xb7a1b75171baa18771a4a164b7327532a8b174b1b4a1b781a6b0b46074ba71baa1b8a187a0877385a164705361b2b732753285b1a0b1a891a0914051a6b091b0b690b460a187a0877385a164908381537053a8b261b27532713285b154b1a6b0b690b4909460a087738598b380b39083825381537053a8b2753285b1b4607120b3103210738598b38253815380537053a0b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram51_run0 : Option (Grid 12) := box21995_9_gram51_run0Rows.map Grid.ofRows
private theorem box21995_9_gram51_run0_eq : (box21995_9_gram49_right.bind (run row21995Orientation.signs 32 0xb7a1b75171baa18771a4a164b7327532a8b174b1b4a1b781a6b0b46074ba71baa1b8a187a0877385a164705361b2b732753285b1a0b1a891a0914051a6b091b0b690b460a187a0877385a164908381537053a8b261b27532713285b154b1a6b0b690b4909460a087738598b380b39083825381537053a8b2753285b1b4607120b3103210738598b38253815380537053a0b27532b351b251b051325021505310)) = box21995_9_gram51_run0 := by decide +kernel

private def box21995_9_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram51_run0.bind (run row21995Orientation.signs 32 0xb7a1b75171baa18771a4a164b7327532a8b174b1b4a1b781a6b0b46074ba71baa1b8a187a0877385a164705361b2b732753285b1a0b1a891a0914051a6b091b0b690b460a187a0877385a164908381537053a8b261b27532713285b154b1a6b0))).map Grid.toRows)
private def box21995_9_gram51_run32 : Option (Grid 12) := box21995_9_gram51_run32Rows.map Grid.ofRows
private theorem box21995_9_gram51_run32_eq : (box21995_9_gram51_run0.bind (run row21995Orientation.signs 32 0xb7a1b75171baa18771a4a164b7327532a8b174b1b4a1b781a6b0b46074ba71baa1b8a187a0877385a164705361b2b732753285b1a0b1a891a0914051a6b091b0b690b460a187a0877385a164908381537053a8b261b27532713285b154b1a6b0)) = box21995_9_gram51_run32 := by decide +kernel

private def box21995_9_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram51_run32.bind (run row21995Orientation.signs 16 0xb7a1b75171baa18771a4a164b7327532a8b174b1b4a1b781a6b0b46074ba71ba))).map Grid.toRows)
private def box21995_9_gram51_run64 : Option (Grid 12) := box21995_9_gram51_run64Rows.map Grid.ofRows
private theorem box21995_9_gram51_run64_eq : (box21995_9_gram51_run32.bind (run row21995Orientation.signs 16 0xb7a1b75171baa18771a4a164b7327532a8b174b1b4a1b781a6b0b46074ba71ba)) = box21995_9_gram51_run64 := by decide +kernel

private theorem box21995_9_gram51_run : box21995_9_gram49_right.bind (run row21995Orientation.signs 80 0xb7a1b75171baa18771a4a164b7327532a8b174b1b4a1b781a6b0b46074ba71baa1b8a187a0877385a164705361b2b732753285b1a0b1a891a0914051a6b091b0b690b460a187a0877385a164908381537053a8b261b27532713285b154b1a6b0b690b4909460a087738598b380b39083825381537053a8b2753285b1b4607120b3103210738598b38253815380537053a0b27532b351b251b051325021505310) = box21995_9_gram51_run64 :=
  run_from_eq row21995Orientation.signs 32 48 0xb7a1b75171baa18771a4a164b7327532a8b174b1b4a1b781a6b0b46074ba71baa1b8a187a0877385a164705361b2b732753285b1a0b1a891a0914051a6b091b0b690b460a187a0877385a164908381537053a8b261b27532713285b154b1a6b0b690b4909460a087738598b380b39083825381537053a8b2753285b1b4607120b3103210738598b38253815380537053a0b27532b351b251b051325021505310 box21995_9_gram51_run0_eq (run_from_eq row21995Orientation.signs 32 16 0xb7a1b75171baa18771a4a164b7327532a8b174b1b4a1b781a6b0b46074ba71baa1b8a187a0877385a164705361b2b732753285b1a0b1a891a0914051a6b091b0b690b460a187a0877385a164908381537053a8b261b27532713285b154b1a6b0 box21995_9_gram51_run32_eq (box21995_9_gram51_run64_eq))

def box21995_9_gram51 : Tree 12 := .close 80 0xb7a1b75171baa18771a4a164b7327532a8b174b1b4a1b781a6b0b46074ba71baa1b8a187a0877385a164705361b2b732753285b1a0b1a891a0914051a6b091b0b690b460a187a0877385a164908381537053a8b261b27532713285b154b1a6b0b690b4909460a087738598b380b39083825381537053a8b2753285b1b4607120b3103210738598b38253815380537053a0b27532b351b251b051325021505310
private theorem box21995_9_gram51_checked : box21995_9_gram51.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram51_run (by decide +kernel)

def box21995_9_gram49 : Tree 12 := .split 6 0x7385753273857532738585b1 0 5 (180616047530427) box21995_9_gram50 box21995_9_gram51
private theorem box21995_9_gram49_checked : box21995_9_gram49.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram49_run box21995_9_gram49_left_eq box21995_9_gram49_right_eq box21995_9_gram50_checked box21995_9_gram51_checked

def box21995_9_gram45 : Tree 12 := .split 2 0x32505310 1 11 (86261435337565) box21995_9_gram46 box21995_9_gram49
private theorem box21995_9_gram45_checked : box21995_9_gram45.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram41_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram45_run box21995_9_gram45_left_eq box21995_9_gram45_right_eq box21995_9_gram46_checked box21995_9_gram49_checked

def box21995_9_gram41 : Tree 12 := .split 0 0x0 0 5 (175242808594945) box21995_9_gram42 box21995_9_gram45
theorem box21995_9_gram41_checked : box21995_9_gram41.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram41_run box21995_9_gram41_left_eq box21995_9_gram41_right_eq box21995_9_gram42_checked box21995_9_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
