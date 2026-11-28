module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box14.Bounds

/-! # Gram checks for row 23072 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram62_right.bind (run row23072Orientation.signs 6 0xa19491b0b96061b5b0515310))).map Grid.toRows)
private def box23072_14_gram72_run0 : Option (Grid 12) := box23072_14_gram72_run0Rows.map Grid.ofRows
private theorem box23072_14_gram72_run0_eq : (box23072_14_gram62_right.bind (run row23072Orientation.signs 6 0xa19491b0b96061b5b0515310)) = box23072_14_gram72_run0 := by decide +kernel

private theorem box23072_14_gram72_run : box23072_14_gram62_right.bind (run row23072Orientation.signs 6 0xa19491b0b96061b5b0515310) = box23072_14_gram72_run0 :=
  box23072_14_gram72_run0_eq

private def box23072_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram72_run0 0 0 1 11 (99061108965030) false).map Grid.toRows)
private def box23072_14_gram72_left : Option (Grid 12) := box23072_14_gram72_leftRows.map Grid.ofRows
private theorem box23072_14_gram72_left_eq : splitChild? row23072Orientation.signs box23072_14_gram72_run0 0 0 1 11 (99061108965030) false = box23072_14_gram72_left := by decide +kernel

private def box23072_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram72_run0 0 0 1 11 (99061108965030) true).map Grid.toRows)
private def box23072_14_gram72_right : Option (Grid 12) := box23072_14_gram72_rightRows.map Grid.ofRows
private theorem box23072_14_gram72_right_eq : splitChild? row23072Orientation.signs box23072_14_gram72_run0 0 0 1 11 (99061108965030) true = box23072_14_gram72_right := by decide +kernel

private def box23072_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram72_left.bind (run row23072Orientation.signs 32 0xa16440b1b4a0b490649040b1b4a040b1b4a0b49040b1b4a040b1b4a0b49040b1b4a0a0b3a3b840b1a861a164849386b165b165b043b061b0b4904390b960b4607385a19498b385b1b351b05191b0))).map Grid.toRows)
private def box23072_14_gram73_run0 : Option (Grid 12) := box23072_14_gram73_run0Rows.map Grid.ofRows
private theorem box23072_14_gram73_run0_eq : (box23072_14_gram72_left.bind (run row23072Orientation.signs 32 0xa16440b1b4a0b490649040b1b4a040b1b4a0b49040b1b4a040b1b4a0b49040b1b4a0a0b3a3b840b1a861a164849386b165b165b043b061b0b4904390b960b4607385a19498b385b1b351b05191b0)) = box23072_14_gram73_run0 := by decide +kernel

private def box23072_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram73_run0.bind (run row23072Orientation.signs 7 0xa16440b1b4a0b490649040b1b4a0))).map Grid.toRows)
private def box23072_14_gram73_run32 : Option (Grid 12) := box23072_14_gram73_run32Rows.map Grid.ofRows
private theorem box23072_14_gram73_run32_eq : (box23072_14_gram73_run0.bind (run row23072Orientation.signs 7 0xa16440b1b4a0b490649040b1b4a0)) = box23072_14_gram73_run32 := by decide +kernel

private theorem box23072_14_gram73_run : box23072_14_gram72_left.bind (run row23072Orientation.signs 39 0xa16440b1b4a0b490649040b1b4a040b1b4a0b49040b1b4a040b1b4a0b49040b1b4a0a0b3a3b840b1a861a164849386b165b165b043b061b0b4904390b960b4607385a19498b385b1b351b05191b0) = box23072_14_gram73_run32 :=
  run_from_eq row23072Orientation.signs 32 7 0xa16440b1b4a0b490649040b1b4a040b1b4a0b49040b1b4a040b1b4a0b49040b1b4a0a0b3a3b840b1a861a164849386b165b165b043b061b0b4904390b960b4607385a19498b385b1b351b05191b0 box23072_14_gram73_run0_eq (box23072_14_gram73_run32_eq)

private def box23072_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram73_run32 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box23072_14_gram73_left : Option (Grid 12) := box23072_14_gram73_leftRows.map Grid.ofRows
private theorem box23072_14_gram73_left_eq : splitChild? row23072Orientation.signs box23072_14_gram73_run32 0 0 0 5 (203958529519055) false = box23072_14_gram73_left := by decide +kernel

private def box23072_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram73_run32 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box23072_14_gram73_right : Option (Grid 12) := box23072_14_gram73_rightRows.map Grid.ofRows
private theorem box23072_14_gram73_right_eq : splitChild? row23072Orientation.signs box23072_14_gram73_run32 0 0 0 5 (203958529519055) true = box23072_14_gram73_right := by decide +kernel

private def box23072_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram73_left.bind (run row23072Orientation.signs 32 0xa072a0b1a271a23171baa1b8a1b481b4b7a4815385b184b174b1b7a1b781b481b49084ba74baa1b471a4a164815385b184b174b140b1a6b064b0b4a0b490849064909840b72084ba74baa3b8a1b8a0b3815385b1a0b140b1b781a86161b0b4a0b490b9607120b310a3b8a0b3815380536052a1327032a2b140b1a861b351b251b051a3b0b4a0b490325021505310))).map Grid.toRows)
private def box23072_14_gram74_run0 : Option (Grid 12) := box23072_14_gram74_run0Rows.map Grid.ofRows
private theorem box23072_14_gram74_run0_eq : (box23072_14_gram73_left.bind (run row23072Orientation.signs 32 0xa072a0b1a271a23171baa1b8a1b481b4b7a4815385b184b174b1b7a1b781b481b49084ba74baa1b471a4a164815385b184b174b140b1a6b064b0b4a0b490849064909840b72084ba74baa3b8a1b8a0b3815385b1a0b140b1b781a86161b0b4a0b490b9607120b310a3b8a0b3815380536052a1327032a2b140b1a861b351b251b051a3b0b4a0b490325021505310)) = box23072_14_gram74_run0 := by decide +kernel

private def box23072_14_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram74_run0.bind (run row23072Orientation.signs 32 0xa072a0b1a271a23171baa1b8a1b481b4b7a4815385b184b174b1b7a1b781b481b49084ba74baa1b471a4a164815385b184b174b140b1a6b064b0b4a0b490849064909840b72084ba74baa3b8a1b8))).map Grid.toRows)
private def box23072_14_gram74_run32 : Option (Grid 12) := box23072_14_gram74_run32Rows.map Grid.ofRows
private theorem box23072_14_gram74_run32_eq : (box23072_14_gram74_run0.bind (run row23072Orientation.signs 32 0xa072a0b1a271a23171baa1b8a1b481b4b7a4815385b184b174b1b7a1b781b481b49084ba74baa1b471a4a164815385b184b174b140b1a6b064b0b4a0b490849064909840b72084ba74baa3b8a1b8)) = box23072_14_gram74_run32 := by decide +kernel

private def box23072_14_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram74_run32.bind (run row23072Orientation.signs 7 0xa072a0b1a271a23171baa1b8a1b4))).map Grid.toRows)
private def box23072_14_gram74_run64 : Option (Grid 12) := box23072_14_gram74_run64Rows.map Grid.ofRows
private theorem box23072_14_gram74_run64_eq : (box23072_14_gram74_run32.bind (run row23072Orientation.signs 7 0xa072a0b1a271a23171baa1b8a1b4)) = box23072_14_gram74_run64 := by decide +kernel

private theorem box23072_14_gram74_run : box23072_14_gram73_left.bind (run row23072Orientation.signs 71 0xa072a0b1a271a23171baa1b8a1b481b4b7a4815385b184b174b1b7a1b781b481b49084ba74baa1b471a4a164815385b184b174b140b1a6b064b0b4a0b490849064909840b72084ba74baa3b8a1b8a0b3815385b1a0b140b1b781a86161b0b4a0b490b9607120b310a3b8a0b3815380536052a1327032a2b140b1a861b351b251b051a3b0b4a0b490325021505310) = box23072_14_gram74_run64 :=
  run_from_eq row23072Orientation.signs 32 39 0xa072a0b1a271a23171baa1b8a1b481b4b7a4815385b184b174b1b7a1b781b481b49084ba74baa1b471a4a164815385b184b174b140b1a6b064b0b4a0b490849064909840b72084ba74baa3b8a1b8a0b3815385b1a0b140b1b781a86161b0b4a0b490b9607120b310a3b8a0b3815380536052a1327032a2b140b1a861b351b251b051a3b0b4a0b490325021505310 box23072_14_gram74_run0_eq (run_from_eq row23072Orientation.signs 32 7 0xa072a0b1a271a23171baa1b8a1b481b4b7a4815385b184b174b1b7a1b781b481b49084ba74baa1b471a4a164815385b184b174b140b1a6b064b0b4a0b490849064909840b72084ba74baa3b8a1b8 box23072_14_gram74_run32_eq (box23072_14_gram74_run64_eq))

def box23072_14_gram74 : Tree 12 := .close 71 0xa072a0b1a271a23171baa1b8a1b481b4b7a4815385b184b174b1b7a1b781b481b49084ba74baa1b471a4a164815385b184b174b140b1a6b064b0b4a0b490849064909840b72084ba74baa3b8a1b8a0b3815385b1a0b140b1b781a86161b0b4a0b490b9607120b310a3b8a0b3815380536052a1327032a2b140b1a861b351b251b051a3b0b4a0b490325021505310
private theorem box23072_14_gram74_checked : box23072_14_gram74.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram74_run (by decide +kernel)

private def box23072_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram73_right.bind (run row23072Orientation.signs 32 0xb1966194918498b3b9a3a34164b0b4a0a94084ba43baa1b8a1b4a0b4a354a0b38153a5b185b154b140b1435161b0b4a0b4908490b960a3b8a1b898b3a0b3985381538053a13254b1a2b140b1a861b351b251b051a3b0b4a03250215095305310))).map Grid.toRows)
private def box23072_14_gram75_run0 : Option (Grid 12) := box23072_14_gram75_run0Rows.map Grid.ofRows
private theorem box23072_14_gram75_run0_eq : (box23072_14_gram73_right.bind (run row23072Orientation.signs 32 0xb1966194918498b3b9a3a34164b0b4a0a94084ba43baa1b8a1b4a0b4a354a0b38153a5b185b154b140b1435161b0b4a0b4908490b960a3b8a1b898b3a0b3985381538053a13254b1a2b140b1a861b351b251b051a3b0b4a03250215095305310)) = box23072_14_gram75_run0 := by decide +kernel

private def box23072_14_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram75_run0.bind (run row23072Orientation.signs 16 0xb1966194918498b3b9a3a34164b0b4a0a94084ba43baa1b8a1b4a0b4a354a0b3))).map Grid.toRows)
private def box23072_14_gram75_run32 : Option (Grid 12) := box23072_14_gram75_run32Rows.map Grid.ofRows
private theorem box23072_14_gram75_run32_eq : (box23072_14_gram75_run0.bind (run row23072Orientation.signs 16 0xb1966194918498b3b9a3a34164b0b4a0a94084ba43baa1b8a1b4a0b4a354a0b3)) = box23072_14_gram75_run32 := by decide +kernel

private theorem box23072_14_gram75_run : box23072_14_gram73_right.bind (run row23072Orientation.signs 48 0xb1966194918498b3b9a3a34164b0b4a0a94084ba43baa1b8a1b4a0b4a354a0b38153a5b185b154b140b1435161b0b4a0b4908490b960a3b8a1b898b3a0b3985381538053a13254b1a2b140b1a861b351b251b051a3b0b4a03250215095305310) = box23072_14_gram75_run32 :=
  run_from_eq row23072Orientation.signs 32 16 0xb1966194918498b3b9a3a34164b0b4a0a94084ba43baa1b8a1b4a0b4a354a0b38153a5b185b154b140b1435161b0b4a0b4908490b960a3b8a1b898b3a0b3985381538053a13254b1a2b140b1a861b351b251b051a3b0b4a03250215095305310 box23072_14_gram75_run0_eq (box23072_14_gram75_run32_eq)

def box23072_14_gram75 : Tree 12 := .close 48 0xb1966194918498b3b9a3a34164b0b4a0a94084ba43baa1b8a1b4a0b4a354a0b38153a5b185b154b140b1435161b0b4a0b4908490b960a3b8a1b898b3a0b3985381538053a13254b1a2b140b1a861b351b251b051a3b0b4a03250215095305310
private theorem box23072_14_gram75_checked : box23072_14_gram75.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram73_right = true :=
  Tree.checkToFrom_close_eq box23072_14_gram75_run (by decide +kernel)

def box23072_14_gram73 : Tree 12 := .split 39 0xa16440b1b4a0b490649040b1b4a040b1b4a0b49040b1b4a040b1b4a0b49040b1b4a0a0b3a3b840b1a861a164849386b165b165b043b061b0b4904390b960b4607385a19498b385b1b351b05191b0 0 5 (203958529519055) box23072_14_gram74 box23072_14_gram75
private theorem box23072_14_gram73_checked : box23072_14_gram73.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram72_left = true :=
  Tree.checkToFrom_split_eq box23072_14_gram73_run box23072_14_gram73_left_eq box23072_14_gram73_right_eq box23072_14_gram74_checked box23072_14_gram75_checked

private def box23072_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram72_right.bind (run row23072Orientation.signs 20 0xa3b8a861a164b4906490b46040b1b490b46086b140b161b0b490b960b460651085b1b351b05161b0))).map Grid.toRows)
private def box23072_14_gram76_run0 : Option (Grid 12) := box23072_14_gram76_run0Rows.map Grid.ofRows
private theorem box23072_14_gram76_run0_eq : (box23072_14_gram72_right.bind (run row23072Orientation.signs 20 0xa3b8a861a164b4906490b46040b1b490b46086b140b161b0b490b960b460651085b1b351b05161b0)) = box23072_14_gram76_run0 := by decide +kernel

private theorem box23072_14_gram76_run : box23072_14_gram72_right.bind (run row23072Orientation.signs 20 0xa3b8a861a164b4906490b46040b1b490b46086b140b161b0b490b960b460651085b1b351b05161b0) = box23072_14_gram76_run0 :=
  box23072_14_gram76_run0_eq

private def box23072_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram76_run0 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box23072_14_gram76_left : Option (Grid 12) := box23072_14_gram76_leftRows.map Grid.ofRows
private theorem box23072_14_gram76_left_eq : splitChild? row23072Orientation.signs box23072_14_gram76_run0 0 0 0 5 (203958529519055) false = box23072_14_gram76_left := by decide +kernel

private def box23072_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_14_gram76_run0 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box23072_14_gram76_right : Option (Grid 12) := box23072_14_gram76_rightRows.map Grid.ofRows
private theorem box23072_14_gram76_right_eq : splitChild? row23072Orientation.signs box23072_14_gram76_run0 0 0 0 5 (203958529519055) true = box23072_14_gram76_right := by decide +kernel

private def box23072_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram76_left.bind (run row23072Orientation.signs 32 0x419661949184916498b3813264b0b4906490b960b94084ba82a7a253a8b1a5b140b1b481a2719031b49084ba71baa1b49184a35498b38153a5b185b184b154b140b1b781b4814351b490b9409840b72084baa1b8a1b4815385b184b154b140b1b4a0b49084909840a0b3815385b140b1a861b4a0b49084baa3b8a164a0b340b1a861b4a0b490a3b8a0b38153a832a13286b185b140b1a3b091b061b0b4a0b4906490b9607120b3103210a3b898b3a2b3a0b380b382538153805360527032a0b180b1b351b251b051325021505310))).map Grid.toRows)
private def box23072_14_gram77_run0 : Option (Grid 12) := box23072_14_gram77_run0Rows.map Grid.ofRows
private theorem box23072_14_gram77_run0_eq : (box23072_14_gram76_left.bind (run row23072Orientation.signs 32 0x419661949184916498b3813264b0b4906490b960b94084ba82a7a253a8b1a5b140b1b481a2719031b49084ba71baa1b49184a35498b38153a5b185b184b154b140b1b781b4814351b490b9409840b72084baa1b8a1b4815385b184b154b140b1b4a0b49084909840a0b3815385b140b1a861b4a0b49084baa3b8a164a0b340b1a861b4a0b490a3b8a0b38153a832a13286b185b140b1a3b091b061b0b4a0b4906490b9607120b3103210a3b898b3a2b3a0b380b382538153805360527032a0b180b1b351b251b051325021505310)) = box23072_14_gram77_run0 := by decide +kernel

private def box23072_14_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram77_run0.bind (run row23072Orientation.signs 32 0x419661949184916498b3813264b0b4906490b960b94084ba82a7a253a8b1a5b140b1b481a2719031b49084ba71baa1b49184a35498b38153a5b185b184b154b140b1b781b4814351b490b9409840b72084baa1b8a1b4815385b184b154b140b1b4a0b49084909840a0b3815385b140b1a861b4a0b49084baa3b8a164a0b340b1a861b4a0b490a3b8a0b38153a832))).map Grid.toRows)
private def box23072_14_gram77_run32 : Option (Grid 12) := box23072_14_gram77_run32Rows.map Grid.ofRows
private theorem box23072_14_gram77_run32_eq : (box23072_14_gram77_run0.bind (run row23072Orientation.signs 32 0x419661949184916498b3813264b0b4906490b960b94084ba82a7a253a8b1a5b140b1b481a2719031b49084ba71baa1b49184a35498b38153a5b185b184b154b140b1b781b4814351b490b9409840b72084baa1b8a1b4815385b184b154b140b1b4a0b49084909840a0b3815385b140b1a861b4a0b49084baa3b8a164a0b340b1a861b4a0b490a3b8a0b38153a832)) = box23072_14_gram77_run32 := by decide +kernel

private def box23072_14_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram77_run32.bind (run row23072Orientation.signs 32 0x419661949184916498b3813264b0b4906490b960b94084ba82a7a253a8b1a5b140b1b481a2719031b49084ba71baa1b49184a35498b38153a5b185b184b154b140b1b781b4814351b490b9409840))).map Grid.toRows)
private def box23072_14_gram77_run64 : Option (Grid 12) := box23072_14_gram77_run64Rows.map Grid.ofRows
private theorem box23072_14_gram77_run64_eq : (box23072_14_gram77_run32.bind (run row23072Orientation.signs 32 0x419661949184916498b3813264b0b4906490b960b94084ba82a7a253a8b1a5b140b1b481a2719031b49084ba71baa1b49184a35498b38153a5b185b184b154b140b1b781b4814351b490b9409840)) = box23072_14_gram77_run64 := by decide +kernel

private def box23072_14_gram77_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram77_run64.bind (run row23072Orientation.signs 7 0x419661949184916498b3813264b0))).map Grid.toRows)
private def box23072_14_gram77_run96 : Option (Grid 12) := box23072_14_gram77_run96Rows.map Grid.ofRows
private theorem box23072_14_gram77_run96_eq : (box23072_14_gram77_run64.bind (run row23072Orientation.signs 7 0x419661949184916498b3813264b0)) = box23072_14_gram77_run96 := by decide +kernel

private theorem box23072_14_gram77_run : box23072_14_gram76_left.bind (run row23072Orientation.signs 103 0x419661949184916498b3813264b0b4906490b960b94084ba82a7a253a8b1a5b140b1b481a2719031b49084ba71baa1b49184a35498b38153a5b185b184b154b140b1b781b4814351b490b9409840b72084baa1b8a1b4815385b184b154b140b1b4a0b49084909840a0b3815385b140b1a861b4a0b49084baa3b8a164a0b340b1a861b4a0b490a3b8a0b38153a832a13286b185b140b1a3b091b061b0b4a0b4906490b9607120b3103210a3b898b3a2b3a0b380b382538153805360527032a0b180b1b351b251b051325021505310) = box23072_14_gram77_run96 :=
  run_from_eq row23072Orientation.signs 32 71 0x419661949184916498b3813264b0b4906490b960b94084ba82a7a253a8b1a5b140b1b481a2719031b49084ba71baa1b49184a35498b38153a5b185b184b154b140b1b781b4814351b490b9409840b72084baa1b8a1b4815385b184b154b140b1b4a0b49084909840a0b3815385b140b1a861b4a0b49084baa3b8a164a0b340b1a861b4a0b490a3b8a0b38153a832a13286b185b140b1a3b091b061b0b4a0b4906490b9607120b3103210a3b898b3a2b3a0b380b382538153805360527032a0b180b1b351b251b051325021505310 box23072_14_gram77_run0_eq (run_from_eq row23072Orientation.signs 32 39 0x419661949184916498b3813264b0b4906490b960b94084ba82a7a253a8b1a5b140b1b481a2719031b49084ba71baa1b49184a35498b38153a5b185b184b154b140b1b781b4814351b490b9409840b72084baa1b8a1b4815385b184b154b140b1b4a0b49084909840a0b3815385b140b1a861b4a0b49084baa3b8a164a0b340b1a861b4a0b490a3b8a0b38153a832 box23072_14_gram77_run32_eq (run_from_eq row23072Orientation.signs 32 7 0x419661949184916498b3813264b0b4906490b960b94084ba82a7a253a8b1a5b140b1b481a2719031b49084ba71baa1b49184a35498b38153a5b185b184b154b140b1b781b4814351b490b9409840 box23072_14_gram77_run64_eq (box23072_14_gram77_run96_eq)))

def box23072_14_gram77 : Tree 12 := .close 103 0x419661949184916498b3813264b0b4906490b960b94084ba82a7a253a8b1a5b140b1b481a2719031b49084ba71baa1b49184a35498b38153a5b185b184b154b140b1b781b4814351b490b9409840b72084baa1b8a1b4815385b184b154b140b1b4a0b49084909840a0b3815385b140b1a861b4a0b49084baa3b8a164a0b340b1a861b4a0b490a3b8a0b38153a832a13286b185b140b1a3b091b061b0b4a0b4906490b9607120b3103210a3b898b3a2b3a0b380b382538153805360527032a0b180b1b351b251b051325021505310
private theorem box23072_14_gram77_checked : box23072_14_gram77.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram76_left = true :=
  Tree.checkToFrom_close_eq box23072_14_gram77_run (by decide +kernel)

private def box23072_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram76_right.bind (run row23072Orientation.signs 32 0x9361634191b061b06490b96043baa3b9b3a963a990b66194609491849084a9b398b3b9a3815385b140b1b481a341a6b064b0b4a0b4906490a94084ba43baa1b8a1b4a0b4a354a0b38153a5b185b154b140b1b4814351b4a0b4908490984084baa3b8a1b8a16498b38153a13285b154b140b1a861a3b091b061b0b4a0b4906490b960a2b3a0b380b38153805340b1b351b251b051325021505310))).map Grid.toRows)
private def box23072_14_gram78_run0 : Option (Grid 12) := box23072_14_gram78_run0Rows.map Grid.ofRows
private theorem box23072_14_gram78_run0_eq : (box23072_14_gram76_right.bind (run row23072Orientation.signs 32 0x9361634191b061b06490b96043baa3b9b3a963a990b66194609491849084a9b398b3b9a3815385b140b1b481a341a6b064b0b4a0b4906490a94084ba43baa1b8a1b4a0b4a354a0b38153a5b185b154b140b1b4814351b4a0b4908490984084baa3b8a1b8a16498b38153a13285b154b140b1a861a3b091b061b0b4a0b4906490b960a2b3a0b380b38153805340b1b351b251b051325021505310)) = box23072_14_gram78_run0 := by decide +kernel

private def box23072_14_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram78_run0.bind (run row23072Orientation.signs 32 0x9361634191b061b06490b96043baa3b9b3a963a990b66194609491849084a9b398b3b9a3815385b140b1b481a341a6b064b0b4a0b4906490a94084ba43baa1b8a1b4a0b4a354a0b38153a5b185b154b140b1b4814351b4a0b490))).map Grid.toRows)
private def box23072_14_gram78_run32 : Option (Grid 12) := box23072_14_gram78_run32Rows.map Grid.ofRows
private theorem box23072_14_gram78_run32_eq : (box23072_14_gram78_run0.bind (run row23072Orientation.signs 32 0x9361634191b061b06490b96043baa3b9b3a963a990b66194609491849084a9b398b3b9a3815385b140b1b481a341a6b064b0b4a0b4906490a94084ba43baa1b8a1b4a0b4a354a0b38153a5b185b154b140b1b4814351b4a0b490)) = box23072_14_gram78_run32 := by decide +kernel

private def box23072_14_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_14_gram78_run32.bind (run row23072Orientation.signs 13 0x9361634191b061b06490b96043baa3b9b3a963a990b661946094))).map Grid.toRows)
private def box23072_14_gram78_run64 : Option (Grid 12) := box23072_14_gram78_run64Rows.map Grid.ofRows
private theorem box23072_14_gram78_run64_eq : (box23072_14_gram78_run32.bind (run row23072Orientation.signs 13 0x9361634191b061b06490b96043baa3b9b3a963a990b661946094)) = box23072_14_gram78_run64 := by decide +kernel

private theorem box23072_14_gram78_run : box23072_14_gram76_right.bind (run row23072Orientation.signs 77 0x9361634191b061b06490b96043baa3b9b3a963a990b66194609491849084a9b398b3b9a3815385b140b1b481a341a6b064b0b4a0b4906490a94084ba43baa1b8a1b4a0b4a354a0b38153a5b185b154b140b1b4814351b4a0b4908490984084baa3b8a1b8a16498b38153a13285b154b140b1a861a3b091b061b0b4a0b4906490b960a2b3a0b380b38153805340b1b351b251b051325021505310) = box23072_14_gram78_run64 :=
  run_from_eq row23072Orientation.signs 32 45 0x9361634191b061b06490b96043baa3b9b3a963a990b66194609491849084a9b398b3b9a3815385b140b1b481a341a6b064b0b4a0b4906490a94084ba43baa1b8a1b4a0b4a354a0b38153a5b185b154b140b1b4814351b4a0b4908490984084baa3b8a1b8a16498b38153a13285b154b140b1a861a3b091b061b0b4a0b4906490b960a2b3a0b380b38153805340b1b351b251b051325021505310 box23072_14_gram78_run0_eq (run_from_eq row23072Orientation.signs 32 13 0x9361634191b061b06490b96043baa3b9b3a963a990b66194609491849084a9b398b3b9a3815385b140b1b481a341a6b064b0b4a0b4906490a94084ba43baa1b8a1b4a0b4a354a0b38153a5b185b154b140b1b4814351b4a0b490 box23072_14_gram78_run32_eq (box23072_14_gram78_run64_eq))

def box23072_14_gram78 : Tree 12 := .close 77 0x9361634191b061b06490b96043baa3b9b3a963a990b66194609491849084a9b398b3b9a3815385b140b1b481a341a6b064b0b4a0b4906490a94084ba43baa1b8a1b4a0b4a354a0b38153a5b185b154b140b1b4814351b4a0b4908490984084baa3b8a1b8a16498b38153a13285b154b140b1a861a3b091b061b0b4a0b4906490b960a2b3a0b380b38153805340b1b351b251b051325021505310
private theorem box23072_14_gram78_checked : box23072_14_gram78.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box23072_14_gram78_run (by decide +kernel)

def box23072_14_gram76 : Tree 12 := .split 20 0xa3b8a861a164b4906490b46040b1b490b46086b140b161b0b490b960b460651085b1b351b05161b0 0 5 (203958529519055) box23072_14_gram77 box23072_14_gram78
private theorem box23072_14_gram76_checked : box23072_14_gram76.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram72_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram76_run box23072_14_gram76_left_eq box23072_14_gram76_right_eq box23072_14_gram77_checked box23072_14_gram78_checked

def box23072_14_gram72 : Tree 12 := .split 6 0xa19491b0b96061b5b0515310 1 11 (99061108965030) box23072_14_gram73 box23072_14_gram76
theorem box23072_14_gram72_checked : box23072_14_gram72.checkToFrom row23072Orientation.signs (fun _ => false) box23072_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box23072_14_gram72_run box23072_14_gram72_left_eq box23072_14_gram72_right_eq box23072_14_gram73_checked box23072_14_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
