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
private theorem box21995_12_gram83_run : box21995_12_gram82_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram82_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram82_left

private def box21995_12_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram82_left 0 0 0 5 (197849766060296) false).map Grid.toRows)
private def box21995_12_gram83_left : Option (Grid 12) := box21995_12_gram83_leftRows.map Grid.ofRows
private theorem box21995_12_gram83_left_eq : splitChild? row21995Orientation.signs box21995_12_gram82_left 0 0 0 5 (197849766060296) false = box21995_12_gram83_left := by decide +kernel

private def box21995_12_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram82_left 0 0 0 5 (197849766060296) true).map Grid.toRows)
private def box21995_12_gram83_right : Option (Grid 12) := box21995_12_gram83_rightRows.map Grid.ofRows
private theorem box21995_12_gram83_right_eq : splitChild? row21995Orientation.signs box21995_12_gram82_left 0 0 0 5 (197849766060296) true = box21995_12_gram83_right := by decide +kernel

private def box21995_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram83_left.bind (run row21995Orientation.signs 4 0x3210805321505310))).map Grid.toRows)
private def box21995_12_gram84_run0 : Option (Grid 12) := box21995_12_gram84_run0Rows.map Grid.ofRows
private theorem box21995_12_gram84_run0_eq : (box21995_12_gram83_left.bind (run row21995Orientation.signs 4 0x3210805321505310)) = box21995_12_gram84_run0 := by decide +kernel

private theorem box21995_12_gram84_run : box21995_12_gram83_left.bind (run row21995Orientation.signs 4 0x3210805321505310) = box21995_12_gram84_run0 :=
  box21995_12_gram84_run0_eq

private def box21995_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram84_run0 0 0 1 11 (76395330172830) false).map Grid.toRows)
private def box21995_12_gram84_left : Option (Grid 12) := box21995_12_gram84_leftRows.map Grid.ofRows
private theorem box21995_12_gram84_left_eq : splitChild? row21995Orientation.signs box21995_12_gram84_run0 0 0 1 11 (76395330172830) false = box21995_12_gram84_left := by decide +kernel

private def box21995_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram84_run0 0 0 1 11 (76395330172830) true).map Grid.toRows)
private def box21995_12_gram84_right : Option (Grid 12) := box21995_12_gram84_rightRows.map Grid.ofRows
private theorem box21995_12_gram84_right_eq : splitChild? row21995Orientation.signs box21995_12_gram84_run0 0 0 1 11 (76395330172830) true = box21995_12_gram84_right := by decide +kernel

private def box21995_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram84_left.bind (run row21995Orientation.signs 32 0x40b1b4a0b460845340b14351b4a0b46054b140b1b4a0b460849340b1435143b0b4a0b460946054b140b1b4a0b46040b1b4a0b6909083a0b1b460a1b898b3a132a2b1b690b310a3b8a8b2a3b2a0b2b351b251b051))).map Grid.toRows)
private def box21995_12_gram85_run0 : Option (Grid 12) := box21995_12_gram85_run0Rows.map Grid.ofRows
private theorem box21995_12_gram85_run0_eq : (box21995_12_gram84_left.bind (run row21995Orientation.signs 32 0x40b1b4a0b460845340b14351b4a0b46054b140b1b4a0b460849340b1435143b0b4a0b460946054b140b1b4a0b46040b1b4a0b6909083a0b1b460a1b898b3a132a2b1b690b310a3b8a8b2a3b2a0b2b351b251b051)) = box21995_12_gram85_run0 := by decide +kernel

private def box21995_12_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram85_run0.bind (run row21995Orientation.signs 10 0x40b1b4a0b460845340b14351b4a0b46054b140b1))).map Grid.toRows)
private def box21995_12_gram85_run32 : Option (Grid 12) := box21995_12_gram85_run32Rows.map Grid.ofRows
private theorem box21995_12_gram85_run32_eq : (box21995_12_gram85_run0.bind (run row21995Orientation.signs 10 0x40b1b4a0b460845340b14351b4a0b46054b140b1)) = box21995_12_gram85_run32 := by decide +kernel

private theorem box21995_12_gram85_run : box21995_12_gram84_left.bind (run row21995Orientation.signs 42 0x40b1b4a0b460845340b14351b4a0b46054b140b1b4a0b460849340b1435143b0b4a0b460946054b140b1b4a0b46040b1b4a0b6909083a0b1b460a1b898b3a132a2b1b690b310a3b8a8b2a3b2a0b2b351b251b051) = box21995_12_gram85_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0x40b1b4a0b460845340b14351b4a0b46054b140b1b4a0b460849340b1435143b0b4a0b460946054b140b1b4a0b46040b1b4a0b6909083a0b1b460a1b898b3a132a2b1b690b310a3b8a8b2a3b2a0b2b351b251b051 box21995_12_gram85_run0_eq (box21995_12_gram85_run32_eq)

private def box21995_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram85_run32 0 0 0 5 (192479374126124) false).map Grid.toRows)
private def box21995_12_gram85_left : Option (Grid 12) := box21995_12_gram85_leftRows.map Grid.ofRows
private theorem box21995_12_gram85_left_eq : splitChild? row21995Orientation.signs box21995_12_gram85_run32 0 0 0 5 (192479374126124) false = box21995_12_gram85_left := by decide +kernel

private def box21995_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram85_run32 0 0 0 5 (192479374126124) true).map Grid.toRows)
private def box21995_12_gram85_right : Option (Grid 12) := box21995_12_gram85_rightRows.map Grid.ofRows
private theorem box21995_12_gram85_right_eq : splitChild? row21995Orientation.signs box21995_12_gram85_run32 0 0 0 5 (192479374126124) true = box21995_12_gram85_right := by decide +kernel

private def box21995_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram85_left.bind (run row21995Orientation.signs 31 0x41baa1b8a1b481b484b1b481b490946084ba9083a8b140b1b48194b0b4a0b490946084baa1b498b390838053a8b284b1b351b251b051b4a0b46021505310))).map Grid.toRows)
private def box21995_12_gram86_run0 : Option (Grid 12) := box21995_12_gram86_run0Rows.map Grid.ofRows
private theorem box21995_12_gram86_run0_eq : (box21995_12_gram85_left.bind (run row21995Orientation.signs 31 0x41baa1b8a1b481b484b1b481b490946084ba9083a8b140b1b48194b0b4a0b490946084baa1b498b390838053a8b284b1b351b251b051b4a0b46021505310)) = box21995_12_gram86_run0 := by decide +kernel

private theorem box21995_12_gram86_run : box21995_12_gram85_left.bind (run row21995Orientation.signs 31 0x41baa1b8a1b481b484b1b481b490946084ba9083a8b140b1b48194b0b4a0b490946084baa1b498b390838053a8b284b1b351b251b051b4a0b46021505310) = box21995_12_gram86_run0 :=
  box21995_12_gram86_run0_eq

def box21995_12_gram86 : Tree 12 := .close 31 0x41baa1b8a1b481b484b1b481b490946084ba9083a8b140b1b48194b0b4a0b490946084baa1b498b390838053a8b284b1b351b251b051b4a0b46021505310
private theorem box21995_12_gram86_checked : box21995_12_gram86.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram85_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram86_run (by decide +kernel)

private def box21995_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram85_right.bind (run row21995Orientation.signs 32 0xa194a1849184a85484b154b1b48194b091b0b4a0b490946084ba81baa1b4a0b3908340b1b481b4a0b490946084baa3b8a1b898b390838053a8b2a532a5b184b140b1b351b251b051b4a0b46021505310))).map Grid.toRows)
private def box21995_12_gram87_run0 : Option (Grid 12) := box21995_12_gram87_run0Rows.map Grid.ofRows
private theorem box21995_12_gram87_run0_eq : (box21995_12_gram85_right.bind (run row21995Orientation.signs 32 0xa194a1849184a85484b154b1b48194b091b0b4a0b490946084ba81baa1b4a0b3908340b1b481b4a0b490946084baa3b8a1b898b390838053a8b2a532a5b184b140b1b351b251b051b4a0b46021505310)) = box21995_12_gram87_run0 := by decide +kernel

private def box21995_12_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram87_run0.bind (run row21995Orientation.signs 8 0xa194a1849184a85484b154b1b48194b0))).map Grid.toRows)
private def box21995_12_gram87_run32 : Option (Grid 12) := box21995_12_gram87_run32Rows.map Grid.ofRows
private theorem box21995_12_gram87_run32_eq : (box21995_12_gram87_run0.bind (run row21995Orientation.signs 8 0xa194a1849184a85484b154b1b48194b0)) = box21995_12_gram87_run32 := by decide +kernel

private theorem box21995_12_gram87_run : box21995_12_gram85_right.bind (run row21995Orientation.signs 40 0xa194a1849184a85484b154b1b48194b091b0b4a0b490946084ba81baa1b4a0b3908340b1b481b4a0b490946084baa3b8a1b898b390838053a8b2a532a5b184b140b1b351b251b051b4a0b46021505310) = box21995_12_gram87_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0xa194a1849184a85484b154b1b48194b091b0b4a0b490946084ba81baa1b4a0b3908340b1b481b4a0b490946084baa3b8a1b898b390838053a8b2a532a5b184b140b1b351b251b051b4a0b46021505310 box21995_12_gram87_run0_eq (box21995_12_gram87_run32_eq)

def box21995_12_gram87 : Tree 12 := .close 40 0xa194a1849184a85484b154b1b48194b091b0b4a0b490946084ba81baa1b4a0b3908340b1b481b4a0b490946084baa3b8a1b898b390838053a8b2a532a5b184b140b1b351b251b051b4a0b46021505310
private theorem box21995_12_gram87_checked : box21995_12_gram87.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram85_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram87_run (by decide +kernel)

def box21995_12_gram85 : Tree 12 := .split 42 0x40b1b4a0b460845340b14351b4a0b46054b140b1b4a0b460849340b1435143b0b4a0b460946054b140b1b4a0b46040b1b4a0b6909083a0b1b460a1b898b3a132a2b1b690b310a3b8a8b2a3b2a0b2b351b251b051 0 5 (192479374126124) box21995_12_gram86 box21995_12_gram87
private theorem box21995_12_gram85_checked : box21995_12_gram85.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram84_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram85_run box21995_12_gram85_left_eq box21995_12_gram85_right_eq box21995_12_gram86_checked box21995_12_gram87_checked

private def box21995_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram84_right.bind (run row21995Orientation.signs 8 0xa3b898b3b310a8b2a3b2b351b251b051))).map Grid.toRows)
private def box21995_12_gram88_run0 : Option (Grid 12) := box21995_12_gram88_run0Rows.map Grid.ofRows
private theorem box21995_12_gram88_run0_eq : (box21995_12_gram84_right.bind (run row21995Orientation.signs 8 0xa3b898b3b310a8b2a3b2b351b251b051)) = box21995_12_gram88_run0 := by decide +kernel

private theorem box21995_12_gram88_run : box21995_12_gram84_right.bind (run row21995Orientation.signs 8 0xa3b898b3b310a8b2a3b2b351b251b051) = box21995_12_gram88_run0 :=
  box21995_12_gram88_run0_eq

private def box21995_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram88_run0 0 0 0 5 (192479374126124) false).map Grid.toRows)
private def box21995_12_gram88_left : Option (Grid 12) := box21995_12_gram88_leftRows.map Grid.ofRows
private theorem box21995_12_gram88_left_eq : splitChild? row21995Orientation.signs box21995_12_gram88_run0 0 0 0 5 (192479374126124) false = box21995_12_gram88_left := by decide +kernel

private def box21995_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram88_run0 0 0 0 5 (192479374126124) true).map Grid.toRows)
private def box21995_12_gram88_right : Option (Grid 12) := box21995_12_gram88_rightRows.map Grid.ofRows
private theorem box21995_12_gram88_right_eq : splitChild? row21995Orientation.signs box21995_12_gram88_run0 0 0 0 5 (192479374126124) true = box21995_12_gram88_right := by decide +kernel

private def box21995_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram88_left.bind (run row21995Orientation.signs 32 0xa872a8b1a271a231823181baa1b8a1b481b4b481b490946084baa3b8a8b184b140b1b4a18491b460a1b8a16484939083a8327132a2b140b14391a6b091b061b0b4a0b690b49094607385a16498b390838253a3b2a0b1a6b061b0b6907120b3103210a1b898b3a0b390838053a8b2a0b2a1327032a2b1b351b251b05121505310))).map Grid.toRows)
private def box21995_12_gram89_run0 : Option (Grid 12) := box21995_12_gram89_run0Rows.map Grid.ofRows
private theorem box21995_12_gram89_run0_eq : (box21995_12_gram88_left.bind (run row21995Orientation.signs 32 0xa872a8b1a271a231823181baa1b8a1b481b4b481b490946084baa3b8a8b184b140b1b4a18491b460a1b8a16484939083a8327132a2b140b14391a6b091b061b0b4a0b690b49094607385a16498b390838253a3b2a0b1a6b061b0b6907120b3103210a1b898b3a0b390838053a8b2a0b2a1327032a2b1b351b251b05121505310)) = box21995_12_gram89_run0 := by decide +kernel

private def box21995_12_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram89_run0.bind (run row21995Orientation.signs 32 0xa872a8b1a271a231823181baa1b8a1b481b4b481b490946084baa3b8a8b184b140b1b4a18491b460a1b8a16484939083a8327132a2b140b14391a6b091b061b0))).map Grid.toRows)
private def box21995_12_gram89_run32 : Option (Grid 12) := box21995_12_gram89_run32Rows.map Grid.ofRows
private theorem box21995_12_gram89_run32_eq : (box21995_12_gram89_run0.bind (run row21995Orientation.signs 32 0xa872a8b1a271a231823181baa1b8a1b481b4b481b490946084baa3b8a8b184b140b1b4a18491b460a1b8a16484939083a8327132a2b140b14391a6b091b061b0)) = box21995_12_gram89_run32 := by decide +kernel

private theorem box21995_12_gram89_run : box21995_12_gram88_left.bind (run row21995Orientation.signs 64 0xa872a8b1a271a231823181baa1b8a1b481b4b481b490946084baa3b8a8b184b140b1b4a18491b460a1b8a16484939083a8327132a2b140b14391a6b091b061b0b4a0b690b49094607385a16498b390838253a3b2a0b1a6b061b0b6907120b3103210a1b898b3a0b390838053a8b2a0b2a1327032a2b1b351b251b05121505310) = box21995_12_gram89_run32 :=
  run_from_eq row21995Orientation.signs 32 32 0xa872a8b1a271a231823181baa1b8a1b481b4b481b490946084baa3b8a8b184b140b1b4a18491b460a1b8a16484939083a8327132a2b140b14391a6b091b061b0b4a0b690b49094607385a16498b390838253a3b2a0b1a6b061b0b6907120b3103210a1b898b3a0b390838053a8b2a0b2a1327032a2b1b351b251b05121505310 box21995_12_gram89_run0_eq (box21995_12_gram89_run32_eq)

def box21995_12_gram89 : Tree 12 := .close 64 0xa872a8b1a271a231823181baa1b8a1b481b4b481b490946084baa3b8a8b184b140b1b4a18491b460a1b8a16484939083a8327132a2b140b14391a6b091b061b0b4a0b690b49094607385a16498b390838253a3b2a0b1a6b061b0b6907120b3103210a1b898b3a0b390838053a8b2a0b2a1327032a2b1b351b251b05121505310
private theorem box21995_12_gram89_checked : box21995_12_gram89.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram89_run (by decide +kernel)

private def box21995_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram88_right.bind (run row21995Orientation.signs 32 0xb48384b1b48143814351b490946084ba81baa1b4a8b184b154b140b1b4a1b4909460a1b8a1649083a8b140b18491a6b091b061b0b4a0b690b4909460a16498b3a0b38493908343a242b140b14391a6b091b061b0b4a0b690b4909460b310a3b8a1b8a1b598b3a5b3a2b3a0b390838053a8b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_12_gram90_run0 : Option (Grid 12) := box21995_12_gram90_run0Rows.map Grid.ofRows
private theorem box21995_12_gram90_run0_eq : (box21995_12_gram88_right.bind (run row21995Orientation.signs 32 0xb48384b1b48143814351b490946084ba81baa1b4a8b184b154b140b1b4a1b4909460a1b8a1649083a8b140b18491a6b091b061b0b4a0b690b4909460a16498b3a0b38493908343a242b140b14391a6b091b061b0b4a0b690b4909460b310a3b8a1b8a1b598b3a5b3a2b3a0b390838053a8b2a0b2b351b251b05121505310)) = box21995_12_gram90_run0 := by decide +kernel

private def box21995_12_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram90_run0.bind (run row21995Orientation.signs 31 0xb48384b1b48143814351b490946084ba81baa1b4a8b184b154b140b1b4a1b4909460a1b8a1649083a8b140b18491a6b091b061b0b4a0b690b4909460a164))).map Grid.toRows)
private def box21995_12_gram90_run32 : Option (Grid 12) := box21995_12_gram90_run32Rows.map Grid.ofRows
private theorem box21995_12_gram90_run32_eq : (box21995_12_gram90_run0.bind (run row21995Orientation.signs 31 0xb48384b1b48143814351b490946084ba81baa1b4a8b184b154b140b1b4a1b4909460a1b8a1649083a8b140b18491a6b091b061b0b4a0b690b4909460a164)) = box21995_12_gram90_run32 := by decide +kernel

private theorem box21995_12_gram90_run : box21995_12_gram88_right.bind (run row21995Orientation.signs 63 0xb48384b1b48143814351b490946084ba81baa1b4a8b184b154b140b1b4a1b4909460a1b8a1649083a8b140b18491a6b091b061b0b4a0b690b4909460a16498b3a0b38493908343a242b140b14391a6b091b061b0b4a0b690b4909460b310a3b8a1b8a1b598b3a5b3a2b3a0b390838053a8b2a0b2b351b251b05121505310) = box21995_12_gram90_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0xb48384b1b48143814351b490946084ba81baa1b4a8b184b154b140b1b4a1b4909460a1b8a1649083a8b140b18491a6b091b061b0b4a0b690b4909460a16498b3a0b38493908343a242b140b14391a6b091b061b0b4a0b690b4909460b310a3b8a1b8a1b598b3a5b3a2b3a0b390838053a8b2a0b2b351b251b05121505310 box21995_12_gram90_run0_eq (box21995_12_gram90_run32_eq)

def box21995_12_gram90 : Tree 12 := .close 63 0xb48384b1b48143814351b490946084ba81baa1b4a8b184b154b140b1b4a1b4909460a1b8a1649083a8b140b18491a6b091b061b0b4a0b690b4909460a16498b3a0b38493908343a242b140b14391a6b091b061b0b4a0b690b4909460b310a3b8a1b8a1b598b3a5b3a2b3a0b390838053a8b2a0b2b351b251b05121505310
private theorem box21995_12_gram90_checked : box21995_12_gram90.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram88_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram90_run (by decide +kernel)

def box21995_12_gram88 : Tree 12 := .split 8 0xa3b898b3b310a8b2a3b2b351b251b051 0 5 (192479374126124) box21995_12_gram89 box21995_12_gram90
private theorem box21995_12_gram88_checked : box21995_12_gram88.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram84_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram88_run box21995_12_gram88_left_eq box21995_12_gram88_right_eq box21995_12_gram89_checked box21995_12_gram90_checked

def box21995_12_gram84 : Tree 12 := .split 4 0x3210805321505310 1 11 (76395330172830) box21995_12_gram85 box21995_12_gram88
private theorem box21995_12_gram84_checked : box21995_12_gram84.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram83_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram84_run box21995_12_gram84_left_eq box21995_12_gram84_right_eq box21995_12_gram85_checked box21995_12_gram88_checked

private def box21995_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram83_right.bind (run row21995Orientation.signs 7 0x2153321021538053325021505310))).map Grid.toRows)
private def box21995_12_gram91_run0 : Option (Grid 12) := box21995_12_gram91_run0Rows.map Grid.ofRows
private theorem box21995_12_gram91_run0_eq : (box21995_12_gram83_right.bind (run row21995Orientation.signs 7 0x2153321021538053325021505310)) = box21995_12_gram91_run0 := by decide +kernel

private theorem box21995_12_gram91_run : box21995_12_gram83_right.bind (run row21995Orientation.signs 7 0x2153321021538053325021505310) = box21995_12_gram91_run0 :=
  box21995_12_gram91_run0_eq

private def box21995_12_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram91_run0 0 0 1 11 (76395330172830) false).map Grid.toRows)
private def box21995_12_gram91_left : Option (Grid 12) := box21995_12_gram91_leftRows.map Grid.ofRows
private theorem box21995_12_gram91_left_eq : splitChild? row21995Orientation.signs box21995_12_gram91_run0 0 0 1 11 (76395330172830) false = box21995_12_gram91_left := by decide +kernel

private def box21995_12_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram91_run0 0 0 1 11 (76395330172830) true).map Grid.toRows)
private def box21995_12_gram91_right : Option (Grid 12) := box21995_12_gram91_rightRows.map Grid.ofRows
private theorem box21995_12_gram91_right_eq : splitChild? row21995Orientation.signs box21995_12_gram91_run0 0 0 1 11 (76395330172830) true = box21995_12_gram91_right := by decide +kernel

private def box21995_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram91_left.bind (run row21995Orientation.signs 32 0xa094a08490838043a8b184b140b1b4814351803194a0b490946084ba81ba43b8a1b8a1b49083a8b154b1a0b140b1b481b4909460984084baa1b484b140b184918451b4a0b49094608493908354b140b1439191b0b4a0b490946098b39083a0b1b310a1b898b3a8b2a0b280b1b351b251b051))).map Grid.toRows)
private def box21995_12_gram92_run0 : Option (Grid 12) := box21995_12_gram92_run0Rows.map Grid.ofRows
private theorem box21995_12_gram92_run0_eq : (box21995_12_gram91_left.bind (run row21995Orientation.signs 32 0xa094a08490838043a8b184b140b1b4814351803194a0b490946084ba81ba43b8a1b8a1b49083a8b154b1a0b140b1b481b4909460984084baa1b484b140b184918451b4a0b49094608493908354b140b1439191b0b4a0b490946098b39083a0b1b310a1b898b3a8b2a0b280b1b351b251b051)) = box21995_12_gram92_run0 := by decide +kernel

private def box21995_12_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram92_run0.bind (run row21995Orientation.signs 25 0xa094a08490838043a8b184b140b1b4814351803194a0b490946084ba81ba43b8a1b8a1b49083a8b154b1a0b140b1b481b490))).map Grid.toRows)
private def box21995_12_gram92_run32 : Option (Grid 12) := box21995_12_gram92_run32Rows.map Grid.ofRows
private theorem box21995_12_gram92_run32_eq : (box21995_12_gram92_run0.bind (run row21995Orientation.signs 25 0xa094a08490838043a8b184b140b1b4814351803194a0b490946084ba81ba43b8a1b8a1b49083a8b154b1a0b140b1b481b490)) = box21995_12_gram92_run32 := by decide +kernel

private theorem box21995_12_gram92_run : box21995_12_gram91_left.bind (run row21995Orientation.signs 57 0xa094a08490838043a8b184b140b1b4814351803194a0b490946084ba81ba43b8a1b8a1b49083a8b154b1a0b140b1b481b4909460984084baa1b484b140b184918451b4a0b49094608493908354b140b1439191b0b4a0b490946098b39083a0b1b310a1b898b3a8b2a0b280b1b351b251b051) = box21995_12_gram92_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0xa094a08490838043a8b184b140b1b4814351803194a0b490946084ba81ba43b8a1b8a1b49083a8b154b1a0b140b1b481b4909460984084baa1b484b140b184918451b4a0b49094608493908354b140b1439191b0b4a0b490946098b39083a0b1b310a1b898b3a8b2a0b280b1b351b251b051 box21995_12_gram92_run0_eq (box21995_12_gram92_run32_eq)

def box21995_12_gram92 : Tree 12 := .close 57 0xa094a08490838043a8b184b140b1b4814351803194a0b490946084ba81ba43b8a1b8a1b49083a8b154b1a0b140b1b481b4909460984084baa1b484b140b184918451b4a0b49094608493908354b140b1439191b0b4a0b490946098b39083a0b1b310a1b898b3a8b2a0b280b1b351b251b051
private theorem box21995_12_gram92_checked : box21995_12_gram92.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram91_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram92_run (by decide +kernel)

private def box21995_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram91_right.bind (run row21995Orientation.signs 21 0x40b1b490b4608493908340b1439191b0b690b4909460a3b898b39083b31098b3a8b280b1b351b251b051))).map Grid.toRows)
private def box21995_12_gram93_run0 : Option (Grid 12) := box21995_12_gram93_run0Rows.map Grid.ofRows
private theorem box21995_12_gram93_run0_eq : (box21995_12_gram91_right.bind (run row21995Orientation.signs 21 0x40b1b490b4608493908340b1439191b0b690b4909460a3b898b39083b31098b3a8b280b1b351b251b051)) = box21995_12_gram93_run0 := by decide +kernel

private theorem box21995_12_gram93_run : box21995_12_gram91_right.bind (run row21995Orientation.signs 21 0x40b1b490b4608493908340b1439191b0b690b4909460a3b898b39083b31098b3a8b280b1b351b251b051) = box21995_12_gram93_run0 :=
  box21995_12_gram93_run0_eq

private def box21995_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram93_run0 0 0 0 5 (203220157994468) false).map Grid.toRows)
private def box21995_12_gram93_left : Option (Grid 12) := box21995_12_gram93_leftRows.map Grid.ofRows
private theorem box21995_12_gram93_left_eq : splitChild? row21995Orientation.signs box21995_12_gram93_run0 0 0 0 5 (203220157994468) false = box21995_12_gram93_left := by decide +kernel

private def box21995_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram93_run0 0 0 0 5 (203220157994468) true).map Grid.toRows)
private def box21995_12_gram93_right : Option (Grid 12) := box21995_12_gram93_rightRows.map Grid.ofRows
private theorem box21995_12_gram93_right_eq : splitChild? row21995Orientation.signs box21995_12_gram93_run0 0 0 0 5 (203220157994468) true = box21995_12_gram93_right := by decide +kernel

private def box21995_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram93_left.bind (run row21995Orientation.signs 32 0x8431432184ba81ba43b8a1b84296a194a16492838153a8b185b184b18491a6b094b091b0b4a0b490946084baa1b8a16498b3a0b390838253815385b140b161b0b4a0b690a690b4909460b3103210a3b898b3a0b390838053a8b2a0b240b1b351b251b051b490b46021505310))).map Grid.toRows)
private def box21995_12_gram94_run0 : Option (Grid 12) := box21995_12_gram94_run0Rows.map Grid.ofRows
private theorem box21995_12_gram94_run0_eq : (box21995_12_gram93_left.bind (run row21995Orientation.signs 32 0x8431432184ba81ba43b8a1b84296a194a16492838153a8b185b184b18491a6b094b091b0b4a0b490946084baa1b8a16498b3a0b390838253815385b140b161b0b4a0b690a690b4909460b3103210a3b898b3a0b390838053a8b2a0b240b1b351b251b051b490b46021505310)) = box21995_12_gram94_run0 := by decide +kernel

private def box21995_12_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram94_run0.bind (run row21995Orientation.signs 22 0x8431432184ba81ba43b8a1b84296a194a16492838153a8b185b184b18491a6b094b091b0b4a0b490946084ba))).map Grid.toRows)
private def box21995_12_gram94_run32 : Option (Grid 12) := box21995_12_gram94_run32Rows.map Grid.ofRows
private theorem box21995_12_gram94_run32_eq : (box21995_12_gram94_run0.bind (run row21995Orientation.signs 22 0x8431432184ba81ba43b8a1b84296a194a16492838153a8b185b184b18491a6b094b091b0b4a0b490946084ba)) = box21995_12_gram94_run32 := by decide +kernel

private theorem box21995_12_gram94_run : box21995_12_gram93_left.bind (run row21995Orientation.signs 54 0x8431432184ba81ba43b8a1b84296a194a16492838153a8b185b184b18491a6b094b091b0b4a0b490946084baa1b8a16498b3a0b390838253815385b140b161b0b4a0b690a690b4909460b3103210a3b898b3a0b390838053a8b2a0b240b1b351b251b051b490b46021505310) = box21995_12_gram94_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0x8431432184ba81ba43b8a1b84296a194a16492838153a8b185b184b18491a6b094b091b0b4a0b490946084baa1b8a16498b3a0b390838253815385b140b161b0b4a0b690a690b4909460b3103210a3b898b3a0b390838053a8b2a0b240b1b351b251b051b490b46021505310 box21995_12_gram94_run0_eq (box21995_12_gram94_run32_eq)

def box21995_12_gram94 : Tree 12 := .close 54 0x8431432184ba81ba43b8a1b84296a194a16492838153a8b185b184b18491a6b094b091b0b4a0b490946084baa1b8a16498b3a0b390838253815385b140b161b0b4a0b690a690b4909460b3103210a3b898b3a0b390838053a8b2a0b240b1b351b251b051b490b46021505310
private theorem box21995_12_gram94_checked : box21995_12_gram94.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram93_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram94_run (by decide +kernel)

private def box21995_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram93_right.bind (run row21995Orientation.signs 32 0xba41b4a0b4909460a1b8a164a064a0b390838153805385b140b1a641a6b094b061b0b4a0b690b4909460a3b8a1b898b3a0b3908381538053a8b2a0b240b1b351b251b051b490b46021505310))).map Grid.toRows)
private def box21995_12_gram95_run0 : Option (Grid 12) := box21995_12_gram95_run0Rows.map Grid.ofRows
private theorem box21995_12_gram95_run0_eq : (box21995_12_gram93_right.bind (run row21995Orientation.signs 32 0xba41b4a0b4909460a1b8a164a064a0b390838153805385b140b1a641a6b094b061b0b4a0b690b4909460a3b8a1b898b3a0b3908381538053a8b2a0b240b1b351b251b051b490b46021505310)) = box21995_12_gram95_run0 := by decide +kernel

private def box21995_12_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram95_run0.bind (run row21995Orientation.signs 6 0xba41b4a0b4909460a1b8a164))).map Grid.toRows)
private def box21995_12_gram95_run32 : Option (Grid 12) := box21995_12_gram95_run32Rows.map Grid.ofRows
private theorem box21995_12_gram95_run32_eq : (box21995_12_gram95_run0.bind (run row21995Orientation.signs 6 0xba41b4a0b4909460a1b8a164)) = box21995_12_gram95_run32 := by decide +kernel

private theorem box21995_12_gram95_run : box21995_12_gram93_right.bind (run row21995Orientation.signs 38 0xba41b4a0b4909460a1b8a164a064a0b390838153805385b140b1a641a6b094b061b0b4a0b690b4909460a3b8a1b898b3a0b3908381538053a8b2a0b240b1b351b251b051b490b46021505310) = box21995_12_gram95_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xba41b4a0b4909460a1b8a164a064a0b390838153805385b140b1a641a6b094b061b0b4a0b690b4909460a3b8a1b898b3a0b3908381538053a8b2a0b240b1b351b251b051b490b46021505310 box21995_12_gram95_run0_eq (box21995_12_gram95_run32_eq)

def box21995_12_gram95 : Tree 12 := .close 38 0xba41b4a0b4909460a1b8a164a064a0b390838153805385b140b1a641a6b094b061b0b4a0b690b4909460a3b8a1b898b3a0b3908381538053a8b2a0b240b1b351b251b051b490b46021505310
private theorem box21995_12_gram95_checked : box21995_12_gram95.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram93_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram95_run (by decide +kernel)

def box21995_12_gram93 : Tree 12 := .split 21 0x40b1b490b4608493908340b1439191b0b690b4909460a3b898b39083b31098b3a8b280b1b351b251b051 0 5 (203220157994468) box21995_12_gram94 box21995_12_gram95
private theorem box21995_12_gram93_checked : box21995_12_gram93.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram91_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram93_run box21995_12_gram93_left_eq box21995_12_gram93_right_eq box21995_12_gram94_checked box21995_12_gram95_checked

def box21995_12_gram91 : Tree 12 := .split 7 0x2153321021538053325021505310 1 11 (76395330172830) box21995_12_gram92 box21995_12_gram93
private theorem box21995_12_gram91_checked : box21995_12_gram91.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram83_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram91_run box21995_12_gram91_left_eq box21995_12_gram91_right_eq box21995_12_gram92_checked box21995_12_gram93_checked

def box21995_12_gram83 : Tree 12 := .split 0 0x0 0 5 (197849766060296) box21995_12_gram84 box21995_12_gram91
theorem box21995_12_gram83_checked : box21995_12_gram83.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram82_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram83_run box21995_12_gram83_left_eq box21995_12_gram83_right_eq box21995_12_gram84_checked box21995_12_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
