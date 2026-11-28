module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

/-! # Gram checks for row 21995 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_11_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram150_right.bind (run row21995Orientation.signs 1 0x5310))).map Grid.toRows)
private def box21995_11_gram166_run0 : Option (Grid 12) := box21995_11_gram166_run0Rows.map Grid.ofRows
private theorem box21995_11_gram166_run0_eq : (box21995_11_gram150_right.bind (run row21995Orientation.signs 1 0x5310)) = box21995_11_gram166_run0 := by decide +kernel

private theorem box21995_11_gram166_run : box21995_11_gram150_right.bind (run row21995Orientation.signs 1 0x5310) = box21995_11_gram166_run0 :=
  box21995_11_gram166_run0_eq

private def box21995_11_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram166_run0 0 0 1 11 (98260669822041) false).map Grid.toRows)
private def box21995_11_gram166_left : Option (Grid 12) := box21995_11_gram166_leftRows.map Grid.ofRows
private theorem box21995_11_gram166_left_eq : splitChild? row21995Orientation.signs box21995_11_gram166_run0 0 0 1 11 (98260669822041) false = box21995_11_gram166_left := by decide +kernel

private def box21995_11_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram166_run0 0 0 1 11 (98260669822041) true).map Grid.toRows)
private def box21995_11_gram166_right : Option (Grid 12) := box21995_11_gram166_rightRows.map Grid.ofRows
private theorem box21995_11_gram166_right_eq : splitChild? row21995Orientation.signs box21995_11_gram166_run0 0 0 1 11 (98260669822041) true = box21995_11_gram166_right := by decide +kernel

private def box21995_11_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram166_left.bind (run row21995Orientation.signs 6 0x54b1b460738598b3b351b051))).map Grid.toRows)
private def box21995_11_gram167_run0 : Option (Grid 12) := box21995_11_gram167_run0Rows.map Grid.ofRows
private theorem box21995_11_gram167_run0_eq : (box21995_11_gram166_left.bind (run row21995Orientation.signs 6 0x54b1b460738598b3b351b051)) = box21995_11_gram167_run0 := by decide +kernel

private theorem box21995_11_gram167_run : box21995_11_gram166_left.bind (run row21995Orientation.signs 6 0x54b1b460738598b3b351b051) = box21995_11_gram167_run0 :=
  box21995_11_gram167_run0_eq

private def box21995_11_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram167_run0 0 0 0 5 (202850237794067) false).map Grid.toRows)
private def box21995_11_gram167_left : Option (Grid 12) := box21995_11_gram167_leftRows.map Grid.ofRows
private theorem box21995_11_gram167_left_eq : splitChild? row21995Orientation.signs box21995_11_gram167_run0 0 0 0 5 (202850237794067) false = box21995_11_gram167_left := by decide +kernel

private def box21995_11_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram167_run0 0 0 0 5 (202850237794067) true).map Grid.toRows)
private def box21995_11_gram167_right : Option (Grid 12) := box21995_11_gram167_rightRows.map Grid.ofRows
private theorem box21995_11_gram167_right_eq : splitChild? row21995Orientation.signs box21995_11_gram167_run0 0 0 0 5 (202850237794067) true = box21995_11_gram167_right := by decide +kernel

private def box21995_11_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram167_left.bind (run row21995Orientation.signs 32 0x81537532713285b140b1b4607385815385b140b1b46084938153a13285b140b143b0b690b4609460908340b1b690b460a3b898b3a2b39083b6907120b3103210a3b898b390838053a8b2a3b27032b3514351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram168_run0 : Option (Grid 12) := box21995_11_gram168_run0Rows.map Grid.ofRows
private theorem box21995_11_gram168_run0_eq : (box21995_11_gram167_left.bind (run row21995Orientation.signs 32 0x81537532713285b140b1b4607385815385b140b1b46084938153a13285b140b143b0b690b4609460908340b1b690b460a3b898b3a2b39083b6907120b3103210a3b898b390838053a8b2a3b27032b3514351b251b051325021505310)) = box21995_11_gram168_run0 := by decide +kernel

private def box21995_11_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram168_run0.bind (run row21995Orientation.signs 14 0x81537532713285b140b1b4607385815385b140b1b46084938153a132))).map Grid.toRows)
private def box21995_11_gram168_run32 : Option (Grid 12) := box21995_11_gram168_run32Rows.map Grid.ofRows
private theorem box21995_11_gram168_run32_eq : (box21995_11_gram168_run0.bind (run row21995Orientation.signs 14 0x81537532713285b140b1b4607385815385b140b1b46084938153a132)) = box21995_11_gram168_run32 := by decide +kernel

private theorem box21995_11_gram168_run : box21995_11_gram167_left.bind (run row21995Orientation.signs 46 0x81537532713285b140b1b4607385815385b140b1b46084938153a13285b140b143b0b690b4609460908340b1b690b460a3b898b3a2b39083b6907120b3103210a3b898b390838053a8b2a3b27032b3514351b251b051325021505310) = box21995_11_gram168_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0x81537532713285b140b1b4607385815385b140b1b46084938153a13285b140b143b0b690b4609460908340b1b690b460a3b898b3a2b39083b6907120b3103210a3b898b390838053a8b2a3b27032b3514351b251b051325021505310 box21995_11_gram168_run0_eq (box21995_11_gram168_run32_eq)

private def box21995_11_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram168_run32 0 0 1 11 (95462027536774) false).map Grid.toRows)
private def box21995_11_gram168_left : Option (Grid 12) := box21995_11_gram168_leftRows.map Grid.ofRows
private theorem box21995_11_gram168_left_eq : splitChild? row21995Orientation.signs box21995_11_gram168_run32 0 0 1 11 (95462027536774) false = box21995_11_gram168_left := by decide +kernel

private def box21995_11_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram168_run32 0 0 1 11 (95462027536774) true).map Grid.toRows)
private def box21995_11_gram168_right : Option (Grid 12) := box21995_11_gram168_rightRows.map Grid.ofRows
private theorem box21995_11_gram168_right_eq : splitChild? row21995Orientation.signs box21995_11_gram168_run32 0 0 1 11 (95462027536774) true = box21995_11_gram168_right := by decide +kernel

private def box21995_11_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram168_left.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a194a164a84284b142b18491b781a6b094b091b061b0b4a0b490946084baa0b390838253815340b1b4a0b460b310a3b898b3a0b3a8b2a0b2b76285b140b1b351b251b051b460))).map Grid.toRows)
private def box21995_11_gram169_run0 : Option (Grid 12) := box21995_11_gram169_run0Rows.map Grid.ofRows
private theorem box21995_11_gram169_run0_eq : (box21995_11_gram168_left.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a194a164a84284b142b18491b781a6b094b091b061b0b4a0b490946084baa0b390838253815340b1b4a0b460b310a3b898b3a0b3a8b2a0b2b76285b140b1b351b251b051b460)) = box21995_11_gram169_run0 := by decide +kernel

private def box21995_11_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram169_run0.bind (run row21995Orientation.signs 10 0xa072a0b1a271a23171baa3b8a1b8a194a164a842))).map Grid.toRows)
private def box21995_11_gram169_run32 : Option (Grid 12) := box21995_11_gram169_run32Rows.map Grid.ofRows
private theorem box21995_11_gram169_run32_eq : (box21995_11_gram169_run0.bind (run row21995Orientation.signs 10 0xa072a0b1a271a23171baa3b8a1b8a194a164a842)) = box21995_11_gram169_run32 := by decide +kernel

private theorem box21995_11_gram169_run : box21995_11_gram168_left.bind (run row21995Orientation.signs 42 0xa072a0b1a271a23171baa3b8a1b8a194a164a84284b142b18491b781a6b094b091b061b0b4a0b490946084baa0b390838253815340b1b4a0b460b310a3b898b3a0b3a8b2a0b2b76285b140b1b351b251b051b460) = box21995_11_gram169_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0xa072a0b1a271a23171baa3b8a1b8a194a164a84284b142b18491b781a6b094b091b061b0b4a0b490946084baa0b390838253815340b1b4a0b460b310a3b898b3a0b3a8b2a0b2b76285b140b1b351b251b051b460 box21995_11_gram169_run0_eq (box21995_11_gram169_run32_eq)

def box21995_11_gram169 : Tree 12 := .close 42 0xa072a0b1a271a23171baa3b8a1b8a194a164a84284b142b18491b781a6b094b091b061b0b4a0b490946084baa0b390838253815340b1b4a0b460b310a3b898b3a0b3a8b2a0b2b76285b140b1b351b251b051b460
private theorem box21995_11_gram169_checked : box21995_11_gram169.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram168_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram169_run (by decide +kernel)

private def box21995_11_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram168_right.bind (run row21995Orientation.signs 32 0xb62161b0b640b21021a7219671a461a4a194a264a27374b142b1b48194b0a3b091b0b4a0b690a690b490946084ba74baa3b8a1b87385a1b4a094a854a0b3928390838153a5b185b184b154b1a0b140b18491b78194b0a1b091b0b4a0b490946084baa3b8a16498b3a0b390838153a8b2b762765285b140b1a6b0b4a0b690b460b310a3b898b3a0b382538153a8b265b2a0b285b140b1b351b251b05161b0b460))).map Grid.toRows)
private def box21995_11_gram170_run0 : Option (Grid 12) := box21995_11_gram170_run0Rows.map Grid.ofRows
private theorem box21995_11_gram170_run0_eq : (box21995_11_gram168_right.bind (run row21995Orientation.signs 32 0xb62161b0b640b21021a7219671a461a4a194a264a27374b142b1b48194b0a3b091b0b4a0b690a690b490946084ba74baa3b8a1b87385a1b4a094a854a0b3928390838153a5b185b184b154b1a0b140b18491b78194b0a1b091b0b4a0b490946084baa3b8a16498b3a0b390838153a8b2b762765285b140b1a6b0b4a0b690b460b310a3b898b3a0b382538153a8b265b2a0b285b140b1b351b251b05161b0b460)) = box21995_11_gram170_run0 := by decide +kernel

private def box21995_11_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram170_run0.bind (run row21995Orientation.signs 32 0xb62161b0b640b21021a7219671a461a4a194a264a27374b142b1b48194b0a3b091b0b4a0b690a690b490946084ba74baa3b8a1b87385a1b4a094a854a0b3928390838153a5b185b184b154b1a0b140b18491b78194b0a1b091b0b4a0b4909460))).map Grid.toRows)
private def box21995_11_gram170_run32 : Option (Grid 12) := box21995_11_gram170_run32Rows.map Grid.ofRows
private theorem box21995_11_gram170_run32_eq : (box21995_11_gram170_run0.bind (run row21995Orientation.signs 32 0xb62161b0b640b21021a7219671a461a4a194a264a27374b142b1b48194b0a3b091b0b4a0b690a690b490946084ba74baa3b8a1b87385a1b4a094a854a0b3928390838153a5b185b184b154b1a0b140b18491b78194b0a1b091b0b4a0b4909460)) = box21995_11_gram170_run32 := by decide +kernel

private def box21995_11_gram170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram170_run32.bind (run row21995Orientation.signs 16 0xb62161b0b640b21021a7219671a461a4a194a264a27374b142b1b48194b0a3b0))).map Grid.toRows)
private def box21995_11_gram170_run64 : Option (Grid 12) := box21995_11_gram170_run64Rows.map Grid.ofRows
private theorem box21995_11_gram170_run64_eq : (box21995_11_gram170_run32.bind (run row21995Orientation.signs 16 0xb62161b0b640b21021a7219671a461a4a194a264a27374b142b1b48194b0a3b0)) = box21995_11_gram170_run64 := by decide +kernel

private theorem box21995_11_gram170_run : box21995_11_gram168_right.bind (run row21995Orientation.signs 80 0xb62161b0b640b21021a7219671a461a4a194a264a27374b142b1b48194b0a3b091b0b4a0b690a690b490946084ba74baa3b8a1b87385a1b4a094a854a0b3928390838153a5b185b184b154b1a0b140b18491b78194b0a1b091b0b4a0b490946084baa3b8a16498b3a0b390838153a8b2b762765285b140b1a6b0b4a0b690b460b310a3b898b3a0b382538153a8b265b2a0b285b140b1b351b251b05161b0b460) = box21995_11_gram170_run64 :=
  run_from_eq row21995Orientation.signs 32 48 0xb62161b0b640b21021a7219671a461a4a194a264a27374b142b1b48194b0a3b091b0b4a0b690a690b490946084ba74baa3b8a1b87385a1b4a094a854a0b3928390838153a5b185b184b154b1a0b140b18491b78194b0a1b091b0b4a0b490946084baa3b8a16498b3a0b390838153a8b2b762765285b140b1a6b0b4a0b690b460b310a3b898b3a0b382538153a8b265b2a0b285b140b1b351b251b05161b0b460 box21995_11_gram170_run0_eq (run_from_eq row21995Orientation.signs 32 16 0xb62161b0b640b21021a7219671a461a4a194a264a27374b142b1b48194b0a3b091b0b4a0b690a690b490946084ba74baa3b8a1b87385a1b4a094a854a0b3928390838153a5b185b184b154b1a0b140b18491b78194b0a1b091b0b4a0b4909460 box21995_11_gram170_run32_eq (box21995_11_gram170_run64_eq))

def box21995_11_gram170 : Tree 12 := .close 80 0xb62161b0b640b21021a7219671a461a4a194a264a27374b142b1b48194b0a3b091b0b4a0b690a690b490946084ba74baa3b8a1b87385a1b4a094a854a0b3928390838153a5b185b184b154b1a0b140b18491b78194b0a1b091b0b4a0b490946084baa3b8a16498b3a0b390838153a8b2b762765285b140b1a6b0b4a0b690b460b310a3b898b3a0b382538153a8b265b2a0b285b140b1b351b251b05161b0b460
private theorem box21995_11_gram170_checked : box21995_11_gram170.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram168_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram170_run (by decide +kernel)

def box21995_11_gram168 : Tree 12 := .split 46 0x81537532713285b140b1b4607385815385b140b1b46084938153a13285b140b143b0b690b4609460908340b1b690b460a3b898b3a2b39083b6907120b3103210a3b898b390838053a8b2a3b27032b3514351b251b051325021505310 1 11 (95462027536774) box21995_11_gram169 box21995_11_gram170
private theorem box21995_11_gram168_checked : box21995_11_gram168.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram167_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram168_run box21995_11_gram168_left_eq box21995_11_gram168_right_eq box21995_11_gram169_checked box21995_11_gram170_checked

private def box21995_11_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram167_right.bind (run row21995Orientation.signs 32 0xa184a164a85484b154b1b481a690b490946084baa1b8a5b4a1b4a094a8548153a5b185b184b154b140b18491a09194b0b4a0b490946084baa164815385b140b191b061b0b4a0b690a690b4909460a5b3a0b38493908340b143b0b4909460a3b898b380b3908381538053a8b2a0b2b3514351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram171_run0 : Option (Grid 12) := box21995_11_gram171_run0Rows.map Grid.ofRows
private theorem box21995_11_gram171_run0_eq : (box21995_11_gram167_right.bind (run row21995Orientation.signs 32 0xa184a164a85484b154b1b481a690b490946084baa1b8a5b4a1b4a094a8548153a5b185b184b154b140b18491a09194b0b4a0b490946084baa164815385b140b191b061b0b4a0b690a690b4909460a5b3a0b38493908340b143b0b4909460a3b898b380b3908381538053a8b2a0b2b3514351b251b05121505310)) = box21995_11_gram171_run0 := by decide +kernel

private def box21995_11_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram171_run0.bind (run row21995Orientation.signs 29 0xa184a164a85484b154b1b481a690b490946084baa1b8a5b4a1b4a094a8548153a5b185b184b154b140b18491a09194b0b4a0b490946084baa164))).map Grid.toRows)
private def box21995_11_gram171_run32 : Option (Grid 12) := box21995_11_gram171_run32Rows.map Grid.ofRows
private theorem box21995_11_gram171_run32_eq : (box21995_11_gram171_run0.bind (run row21995Orientation.signs 29 0xa184a164a85484b154b1b481a690b490946084baa1b8a5b4a1b4a094a8548153a5b185b184b154b140b18491a09194b0b4a0b490946084baa164)) = box21995_11_gram171_run32 := by decide +kernel

private theorem box21995_11_gram171_run : box21995_11_gram167_right.bind (run row21995Orientation.signs 61 0xa184a164a85484b154b1b481a690b490946084baa1b8a5b4a1b4a094a8548153a5b185b184b154b140b18491a09194b0b4a0b490946084baa164815385b140b191b061b0b4a0b690a690b4909460a5b3a0b38493908340b143b0b4909460a3b898b380b3908381538053a8b2a0b2b3514351b251b05121505310) = box21995_11_gram171_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0xa184a164a85484b154b1b481a690b490946084baa1b8a5b4a1b4a094a8548153a5b185b184b154b140b18491a09194b0b4a0b490946084baa164815385b140b191b061b0b4a0b690a690b4909460a5b3a0b38493908340b143b0b4909460a3b898b380b3908381538053a8b2a0b2b3514351b251b05121505310 box21995_11_gram171_run0_eq (box21995_11_gram171_run32_eq)

def box21995_11_gram171 : Tree 12 := .close 61 0xa184a164a85484b154b1b481a690b490946084baa1b8a5b4a1b4a094a8548153a5b185b184b154b140b18491a09194b0b4a0b490946084baa164815385b140b191b061b0b4a0b690a690b4909460a5b3a0b38493908340b143b0b4909460a3b898b380b3908381538053a8b2a0b2b3514351b251b05121505310
private theorem box21995_11_gram171_checked : box21995_11_gram171.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram167_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram171_run (by decide +kernel)

def box21995_11_gram167 : Tree 12 := .split 6 0x54b1b460738598b3b351b051 0 5 (202850237794067) box21995_11_gram168 box21995_11_gram171
private theorem box21995_11_gram167_checked : box21995_11_gram167.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram166_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram167_run box21995_11_gram167_left_eq box21995_11_gram167_right_eq box21995_11_gram168_checked box21995_11_gram171_checked

private def box21995_11_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram166_right.bind (run row21995Orientation.signs 4 0x738598b385b1b351))).map Grid.toRows)
private def box21995_11_gram172_run0 : Option (Grid 12) := box21995_11_gram172_run0Rows.map Grid.ofRows
private theorem box21995_11_gram172_run0_eq : (box21995_11_gram166_right.bind (run row21995Orientation.signs 4 0x738598b385b1b351)) = box21995_11_gram172_run0 := by decide +kernel

private theorem box21995_11_gram172_run : box21995_11_gram166_right.bind (run row21995Orientation.signs 4 0x738598b385b1b351) = box21995_11_gram172_run0 :=
  box21995_11_gram172_run0_eq

private def box21995_11_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram172_run0 0 0 0 5 (202850237794067) false).map Grid.toRows)
private def box21995_11_gram172_left : Option (Grid 12) := box21995_11_gram172_leftRows.map Grid.ofRows
private theorem box21995_11_gram172_left_eq : splitChild? row21995Orientation.signs box21995_11_gram172_run0 0 0 0 5 (202850237794067) false = box21995_11_gram172_left := by decide +kernel

private def box21995_11_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram172_run0 0 0 0 5 (202850237794067) true).map Grid.toRows)
private def box21995_11_gram172_right : Option (Grid 12) := box21995_11_gram172_rightRows.map Grid.ofRows
private theorem box21995_11_gram172_right_eq : splitChild? row21995Orientation.signs box21995_11_gram172_run0 0 0 0 5 (202850237794067) true = box21995_11_gram172_right := by decide +kernel

private def box21995_11_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram172_left.bind (run row21995Orientation.signs 19 0x8493435143b0b46054b140b1b460b69094607120b3103210908380537032b051325021505310))).map Grid.toRows)
private def box21995_11_gram173_run0 : Option (Grid 12) := box21995_11_gram173_run0Rows.map Grid.ofRows
private theorem box21995_11_gram173_run0_eq : (box21995_11_gram172_left.bind (run row21995Orientation.signs 19 0x8493435143b0b46054b140b1b460b69094607120b3103210908380537032b051325021505310)) = box21995_11_gram173_run0 := by decide +kernel

private theorem box21995_11_gram173_run : box21995_11_gram172_left.bind (run row21995Orientation.signs 19 0x8493435143b0b46054b140b1b460b69094607120b3103210908380537032b051325021505310) = box21995_11_gram173_run0 :=
  box21995_11_gram173_run0_eq

private def box21995_11_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram173_run0 0 0 1 11 (101059312107308) false).map Grid.toRows)
private def box21995_11_gram173_left : Option (Grid 12) := box21995_11_gram173_leftRows.map Grid.ofRows
private theorem box21995_11_gram173_left_eq : splitChild? row21995Orientation.signs box21995_11_gram173_run0 0 0 1 11 (101059312107308) false = box21995_11_gram173_left := by decide +kernel

private def box21995_11_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram173_run0 0 0 1 11 (101059312107308) true).map Grid.toRows)
private def box21995_11_gram173_right : Option (Grid 12) := box21995_11_gram173_rightRows.map Grid.ofRows
private theorem box21995_11_gram173_right_eq : splitChild? row21995Orientation.signs box21995_11_gram173_run0 0 0 1 11 (101059312107308) true = box21995_11_gram173_right := by decide +kernel

private def box21995_11_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram173_left.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa1b8a19494a09460a3b8a1b4a094a854a5b184b154b1a0b140b18491a1b091b0b4a0b490946084baa164a2b3a0b39083a8b261b2b762765240b1b781a6b0b4a0b690b460a3b8a1b598b3a5b382b3a0b390838153b690b310a3b898b3a8b265b2a0b285b140b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram174_run0 : Option (Grid 12) := box21995_11_gram174_run0Rows.map Grid.ofRows
private theorem box21995_11_gram174_run0_eq : (box21995_11_gram173_left.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa1b8a19494a09460a3b8a1b4a094a854a5b184b154b1a0b140b18491a1b091b0b4a0b490946084baa164a2b3a0b39083a8b261b2b762765240b1b781a6b0b4a0b690b460a3b8a1b598b3a5b382b3a0b390838153b690b310a3b898b3a8b265b2a0b285b140b1b351b251b051)) = box21995_11_gram174_run0 := by decide +kernel

private def box21995_11_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram174_run0.bind (run row21995Orientation.signs 27 0xa072a0b1a271a23171baa1b8a19494a09460a3b8a1b4a094a854a5b184b154b1a0b140b18491a1b091b0b4a0b490946084baa164a2b3))).map Grid.toRows)
private def box21995_11_gram174_run32 : Option (Grid 12) := box21995_11_gram174_run32Rows.map Grid.ofRows
private theorem box21995_11_gram174_run32_eq : (box21995_11_gram174_run0.bind (run row21995Orientation.signs 27 0xa072a0b1a271a23171baa1b8a19494a09460a3b8a1b4a094a854a5b184b154b1a0b140b18491a1b091b0b4a0b490946084baa164a2b3)) = box21995_11_gram174_run32 := by decide +kernel

private theorem box21995_11_gram174_run : box21995_11_gram173_left.bind (run row21995Orientation.signs 59 0xa072a0b1a271a23171baa1b8a19494a09460a3b8a1b4a094a854a5b184b154b1a0b140b18491a1b091b0b4a0b490946084baa164a2b3a0b39083a8b261b2b762765240b1b781a6b0b4a0b690b460a3b8a1b598b3a5b382b3a0b390838153b690b310a3b898b3a8b265b2a0b285b140b1b351b251b051) = box21995_11_gram174_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0xa072a0b1a271a23171baa1b8a19494a09460a3b8a1b4a094a854a5b184b154b1a0b140b18491a1b091b0b4a0b490946084baa164a2b3a0b39083a8b261b2b762765240b1b781a6b0b4a0b690b460a3b8a1b598b3a5b382b3a0b390838153b690b310a3b898b3a8b265b2a0b285b140b1b351b251b051 box21995_11_gram174_run0_eq (box21995_11_gram174_run32_eq)

def box21995_11_gram174 : Tree 12 := .close 59 0xa072a0b1a271a23171baa1b8a19494a09460a3b8a1b4a094a854a5b184b154b1a0b140b18491a1b091b0b4a0b490946084baa164a2b3a0b39083a8b261b2b762765240b1b781a6b0b4a0b690b460a3b8a1b598b3a5b382b3a0b390838153b690b310a3b898b3a8b265b2a0b285b140b1b351b251b051
private theorem box21995_11_gram174_checked : box21995_11_gram174.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram173_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram174_run (by decide +kernel)

private def box21995_11_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram173_right.bind (run row21995Orientation.signs 32 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a8938153b73285b140b18491a3b0b4a094a0a690b46094607385a094a0b38153b762765285b1a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a2b3a0b390838153a8b265b240b1a6b0b4a0b690b460a3b898b382b3a0b39083a8b261b260b240b1b690b460b310a3b898b382b3a8b2a0b260b240b1b351b251b051))).map Grid.toRows)
private def box21995_11_gram175_run0 : Option (Grid 12) := box21995_11_gram175_run0Rows.map Grid.ofRows
private theorem box21995_11_gram175_run0_eq : (box21995_11_gram173_right.bind (run row21995Orientation.signs 32 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a8938153b73285b140b18491a3b0b4a094a0a690b46094607385a094a0b38153b762765285b1a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a2b3a0b390838153a8b265b240b1a6b0b4a0b690b460a3b898b382b3a0b39083a8b261b260b240b1b690b460b310a3b898b382b3a8b2a0b260b240b1b351b251b051)) = box21995_11_gram175_run0 := by decide +kernel

private def box21995_11_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram175_run0.bind (run row21995Orientation.signs 32 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a8938153b73285b140b18491a3b0b4a094a0a690b46094607385a094a0b38153b762765285b1a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a2b3))).map Grid.toRows)
private def box21995_11_gram175_run32 : Option (Grid 12) := box21995_11_gram175_run32Rows.map Grid.ofRows
private theorem box21995_11_gram175_run32_eq : (box21995_11_gram175_run0.bind (run row21995Orientation.signs 32 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a8938153b73285b140b18491a3b0b4a094a0a690b46094607385a094a0b38153b762765285b1a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a2b3)) = box21995_11_gram175_run32 := by decide +kernel

private def box21995_11_gram175_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram175_run32.bind (run row21995Orientation.signs 15 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164))).map Grid.toRows)
private def box21995_11_gram175_run64 : Option (Grid 12) := box21995_11_gram175_run64Rows.map Grid.ofRows
private theorem box21995_11_gram175_run64_eq : (box21995_11_gram175_run32.bind (run row21995Orientation.signs 15 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164)) = box21995_11_gram175_run64 := by decide +kernel

private theorem box21995_11_gram175_run : box21995_11_gram173_right.bind (run row21995Orientation.signs 79 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a8938153b73285b140b18491a3b0b4a094a0a690b46094607385a094a0b38153b762765285b1a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a2b3a0b390838153a8b265b240b1a6b0b4a0b690b460a3b898b382b3a0b39083a8b261b260b240b1b690b460b310a3b898b382b3a8b2a0b260b240b1b351b251b051) = box21995_11_gram175_run64 :=
  run_from_eq row21995Orientation.signs 32 47 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a8938153b73285b140b18491a3b0b4a094a0a690b46094607385a094a0b38153b762765285b1a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a2b3a0b390838153a8b265b240b1a6b0b4a0b690b460a3b898b382b3a0b39083a8b261b260b240b1b690b460b310a3b898b382b3a8b2a0b260b240b1b351b251b051 box21995_11_gram175_run0_eq (run_from_eq row21995Orientation.signs 32 15 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a8938153b73285b140b18491a3b0b4a094a0a690b46094607385a094a0b38153b762765285b1a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a2b3 box21995_11_gram175_run32_eq (box21995_11_gram175_run64_eq))

def box21995_11_gram175 : Tree 12 := .close 79 0x90a4a07240b1b481a271a231b4a0b460946084ba71baa3b8a1b8a194a164a8938153b73285b140b18491a3b0b4a094a0a690b46094607385a094a0b38153b762765285b1a0b140b1a09191b0b4a0b690b4609460a3b8a1b5a164a5b3a2b3a0b390838153a8b265b240b1a6b0b4a0b690b460a3b898b382b3a0b39083a8b261b260b240b1b690b460b310a3b898b382b3a8b2a0b260b240b1b351b251b051
private theorem box21995_11_gram175_checked : box21995_11_gram175.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram173_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram175_run (by decide +kernel)

def box21995_11_gram173 : Tree 12 := .split 19 0x8493435143b0b46054b140b1b460b69094607120b3103210908380537032b051325021505310 1 11 (101059312107308) box21995_11_gram174 box21995_11_gram175
private theorem box21995_11_gram173_checked : box21995_11_gram173.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram172_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram173_run box21995_11_gram173_left_eq box21995_11_gram173_right_eq box21995_11_gram174_checked box21995_11_gram175_checked

private def box21995_11_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram172_right.bind (run row21995Orientation.signs 32 0x906494a390a360a2a372a072a0b140b143a1b481a271a3514351a531a23194a0a690a940a640a53084ba71baa3b8a1b8a1877385a194a094a854a5b3a0b3a5b185b154b140b1a091b781b48194b0b4a0b490946084baa3b8a1b48153a84285b184b142b140b1b4a0b490946084ba8253815340b18491b4a0b4909460849385b140b1435143b091b0b4a0b4909460b720a2b3a0b3908354b140b1b490946071203210a3b898b380b3908381538053a8b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram176_run0 : Option (Grid 12) := box21995_11_gram176_run0Rows.map Grid.ofRows
private theorem box21995_11_gram176_run0_eq : (box21995_11_gram172_right.bind (run row21995Orientation.signs 32 0x906494a390a360a2a372a072a0b140b143a1b481a271a3514351a531a23194a0a690a940a640a53084ba71baa3b8a1b8a1877385a194a094a854a5b3a0b3a5b185b154b140b1a091b781b48194b0b4a0b490946084baa3b8a1b48153a84285b184b142b140b1b4a0b490946084ba8253815340b18491b4a0b4909460849385b140b1435143b091b0b4a0b4909460b720a2b3a0b3908354b140b1b490946071203210a3b898b380b3908381538053a8b2a0b27032b351b251b051325021505310)) = box21995_11_gram176_run0 := by decide +kernel

private def box21995_11_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram176_run0.bind (run row21995Orientation.signs 32 0x906494a390a360a2a372a072a0b140b143a1b481a271a3514351a531a23194a0a690a940a640a53084ba71baa3b8a1b8a1877385a194a094a854a5b3a0b3a5b185b154b140b1a091b781b48194b0b4a0b490946084baa3b8a1b48153a84285b184b142b140b1b4a0b490946084ba8253815340b18491b4a0b4909460849385b1))).map Grid.toRows)
private def box21995_11_gram176_run32 : Option (Grid 12) := box21995_11_gram176_run32Rows.map Grid.ofRows
private theorem box21995_11_gram176_run32_eq : (box21995_11_gram176_run0.bind (run row21995Orientation.signs 32 0x906494a390a360a2a372a072a0b140b143a1b481a271a3514351a531a23194a0a690a940a640a53084ba71baa3b8a1b8a1877385a194a094a854a5b3a0b3a5b185b154b140b1a091b781b48194b0b4a0b490946084baa3b8a1b48153a84285b184b142b140b1b4a0b490946084ba8253815340b18491b4a0b4909460849385b1)) = box21995_11_gram176_run32 := by decide +kernel

private def box21995_11_gram176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram176_run32.bind (run row21995Orientation.signs 32 0x906494a390a360a2a372a072a0b140b143a1b481a271a3514351a531a23194a0a690a940a640a53084ba71baa3b8a1b8a1877385a194a094a854a5b3a0b3a5b1))).map Grid.toRows)
private def box21995_11_gram176_run64 : Option (Grid 12) := box21995_11_gram176_run64Rows.map Grid.ofRows
private theorem box21995_11_gram176_run64_eq : (box21995_11_gram176_run32.bind (run row21995Orientation.signs 32 0x906494a390a360a2a372a072a0b140b143a1b481a271a3514351a531a23194a0a690a940a640a53084ba71baa3b8a1b8a1877385a194a094a854a5b3a0b3a5b1)) = box21995_11_gram176_run64 := by decide +kernel

private theorem box21995_11_gram176_run : box21995_11_gram172_right.bind (run row21995Orientation.signs 96 0x906494a390a360a2a372a072a0b140b143a1b481a271a3514351a531a23194a0a690a940a640a53084ba71baa3b8a1b8a1877385a194a094a854a5b3a0b3a5b185b154b140b1a091b781b48194b0b4a0b490946084baa3b8a1b48153a84285b184b142b140b1b4a0b490946084ba8253815340b18491b4a0b4909460849385b140b1435143b091b0b4a0b4909460b720a2b3a0b3908354b140b1b490946071203210a3b898b380b3908381538053a8b2a0b27032b351b251b051325021505310) = box21995_11_gram176_run64 :=
  run_from_eq row21995Orientation.signs 32 64 0x906494a390a360a2a372a072a0b140b143a1b481a271a3514351a531a23194a0a690a940a640a53084ba71baa3b8a1b8a1877385a194a094a854a5b3a0b3a5b185b154b140b1a091b781b48194b0b4a0b490946084baa3b8a1b48153a84285b184b142b140b1b4a0b490946084ba8253815340b18491b4a0b4909460849385b140b1435143b091b0b4a0b4909460b720a2b3a0b3908354b140b1b490946071203210a3b898b380b3908381538053a8b2a0b27032b351b251b051325021505310 box21995_11_gram176_run0_eq (run_from_eq row21995Orientation.signs 32 32 0x906494a390a360a2a372a072a0b140b143a1b481a271a3514351a531a23194a0a690a940a640a53084ba71baa3b8a1b8a1877385a194a094a854a5b3a0b3a5b185b154b140b1a091b781b48194b0b4a0b490946084baa3b8a1b48153a84285b184b142b140b1b4a0b490946084ba8253815340b18491b4a0b4909460849385b1 box21995_11_gram176_run32_eq (box21995_11_gram176_run64_eq))

def box21995_11_gram176 : Tree 12 := .close 96 0x906494a390a360a2a372a072a0b140b143a1b481a271a3514351a531a23194a0a690a940a640a53084ba71baa3b8a1b8a1877385a194a094a854a5b3a0b3a5b185b154b140b1a091b781b48194b0b4a0b490946084baa3b8a1b48153a84285b184b142b140b1b4a0b490946084ba8253815340b18491b4a0b4909460849385b140b1435143b091b0b4a0b4909460b720a2b3a0b3908354b140b1b490946071203210a3b898b380b3908381538053a8b2a0b27032b351b251b051325021505310
private theorem box21995_11_gram176_checked : box21995_11_gram176.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram172_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram176_run (by decide +kernel)

def box21995_11_gram172 : Tree 12 := .split 4 0x738598b385b1b351 0 5 (202850237794067) box21995_11_gram173 box21995_11_gram176
private theorem box21995_11_gram172_checked : box21995_11_gram172.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram166_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram172_run box21995_11_gram172_left_eq box21995_11_gram172_right_eq box21995_11_gram173_checked box21995_11_gram176_checked

def box21995_11_gram166 : Tree 12 := .split 1 0x5310 1 11 (98260669822041) box21995_11_gram167 box21995_11_gram172
theorem box21995_11_gram166_checked : box21995_11_gram166.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram150_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram166_run box21995_11_gram166_left_eq box21995_11_gram166_right_eq box21995_11_gram167_checked box21995_11_gram172_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
