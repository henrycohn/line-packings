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
private def box23072_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram84_left.bind (run row23072Orientation.signs 4 0xa19491b0b960b051))).map Grid.toRows)
private def box23072_15_gram85_run0 : Option (Grid 12) := box23072_15_gram85_run0Rows.map Grid.ofRows
private theorem box23072_15_gram85_run0_eq : (box23072_15_gram84_left.bind (run row23072Orientation.signs 4 0xa19491b0b960b051)) = box23072_15_gram85_run0 := by decide +kernel

private theorem box23072_15_gram85_run : box23072_15_gram84_left.bind (run row23072Orientation.signs 4 0xa19491b0b960b051) = box23072_15_gram85_run0 :=
  box23072_15_gram85_run0_eq

private def box23072_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram85_run0 0 0 0 5 (193583128298724) false).map Grid.toRows)
private def box23072_15_gram85_left : Option (Grid 12) := box23072_15_gram85_leftRows.map Grid.ofRows
private theorem box23072_15_gram85_left_eq : splitChild? row23072Orientation.signs box23072_15_gram85_run0 0 0 0 5 (193583128298724) false = box23072_15_gram85_left := by decide +kernel

private def box23072_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram85_run0 0 0 0 5 (193583128298724) true).map Grid.toRows)
private def box23072_15_gram85_right : Option (Grid 12) := box23072_15_gram85_rightRows.map Grid.ofRows
private theorem box23072_15_gram85_right_eq : splitChild? row23072Orientation.signs box23072_15_gram85_run0 0 0 0 5 (193583128298724) true = box23072_15_gram85_right := by decide +kernel

private def box23072_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram85_left.bind (run row23072Orientation.signs 27 0xa187a08770527532a8617385a16475328671649073857532713240b161b0b490b960b46071203210805360527032b051325021505310))).map Grid.toRows)
private def box23072_15_gram86_run0 : Option (Grid 12) := box23072_15_gram86_run0Rows.map Grid.ofRows
private theorem box23072_15_gram86_run0_eq : (box23072_15_gram85_left.bind (run row23072Orientation.signs 27 0xa187a08770527532a8617385a16475328671649073857532713240b161b0b490b960b46071203210805360527032b051325021505310)) = box23072_15_gram86_run0 := by decide +kernel

private theorem box23072_15_gram86_run : box23072_15_gram85_left.bind (run row23072Orientation.signs 27 0xa187a08770527532a8617385a16475328671649073857532713240b161b0b490b960b46071203210805360527032b051325021505310) = box23072_15_gram86_run0 :=
  box23072_15_gram86_run0_eq

private def box23072_15_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram86_run0 0 0 1 11 (99318934780389) false).map Grid.toRows)
private def box23072_15_gram86_left : Option (Grid 12) := box23072_15_gram86_leftRows.map Grid.ofRows
private theorem box23072_15_gram86_left_eq : splitChild? row23072Orientation.signs box23072_15_gram86_run0 0 0 1 11 (99318934780389) false = box23072_15_gram86_left := by decide +kernel

private def box23072_15_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram86_run0 0 0 1 11 (99318934780389) true).map Grid.toRows)
private def box23072_15_gram86_right : Option (Grid 12) := box23072_15_gram86_rightRows.map Grid.ofRows
private theorem box23072_15_gram86_right_eq : splitChild? row23072Orientation.signs box23072_15_gram86_run0 0 0 1 11 (99318934780389) true = box23072_15_gram86_right := by decide +kernel

private def box23072_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram86_left.bind (run row23072Orientation.signs 32 0x74ba71a4a164a3544051a6b06052a5b165b154b1a0b174614351762161b0b4a0b490649074ba71a4a1647461405154b17621a6b0b4a0b4906490a0b14051605265b154b1b4a0b490405154b161b0b4a0b490405174baa3b8a1b8a1646052a13265b154b1a861a6b0a3b061b0b4a0b4906490b960b310a3b886b185b1a2b1a0b140b1b781b351b251b051))).map Grid.toRows)
private def box23072_15_gram87_run0 : Option (Grid 12) := box23072_15_gram87_run0Rows.map Grid.ofRows
private theorem box23072_15_gram87_run0_eq : (box23072_15_gram86_left.bind (run row23072Orientation.signs 32 0x74ba71a4a164a3544051a6b06052a5b165b154b1a0b174614351762161b0b4a0b490649074ba71a4a1647461405154b17621a6b0b4a0b4906490a0b14051605265b154b1b4a0b490405154b161b0b4a0b490405174baa3b8a1b8a1646052a13265b154b1a861a6b0a3b061b0b4a0b4906490b960b310a3b886b185b1a2b1a0b140b1b781b351b251b051)) = box23072_15_gram87_run0 := by decide +kernel

private def box23072_15_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram87_run0.bind (run row23072Orientation.signs 32 0x74ba71a4a164a3544051a6b06052a5b165b154b1a0b174614351762161b0b4a0b490649074ba71a4a1647461405154b17621a6b0b4a0b4906490a0b14051605265b154b1b4a0b4904051))).map Grid.toRows)
private def box23072_15_gram87_run32 : Option (Grid 12) := box23072_15_gram87_run32Rows.map Grid.ofRows
private theorem box23072_15_gram87_run32_eq : (box23072_15_gram87_run0.bind (run row23072Orientation.signs 32 0x74ba71a4a164a3544051a6b06052a5b165b154b1a0b174614351762161b0b4a0b490649074ba71a4a1647461405154b17621a6b0b4a0b4906490a0b14051605265b154b1b4a0b4904051)) = box23072_15_gram87_run32 := by decide +kernel

private def box23072_15_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram87_run32.bind (run row23072Orientation.signs 5 0x74ba71a4a164a3544051))).map Grid.toRows)
private def box23072_15_gram87_run64 : Option (Grid 12) := box23072_15_gram87_run64Rows.map Grid.ofRows
private theorem box23072_15_gram87_run64_eq : (box23072_15_gram87_run32.bind (run row23072Orientation.signs 5 0x74ba71a4a164a3544051)) = box23072_15_gram87_run64 := by decide +kernel

private theorem box23072_15_gram87_run : box23072_15_gram86_left.bind (run row23072Orientation.signs 69 0x74ba71a4a164a3544051a6b06052a5b165b154b1a0b174614351762161b0b4a0b490649074ba71a4a1647461405154b17621a6b0b4a0b4906490a0b14051605265b154b1b4a0b490405154b161b0b4a0b490405174baa3b8a1b8a1646052a13265b154b1a861a6b0a3b061b0b4a0b4906490b960b310a3b886b185b1a2b1a0b140b1b781b351b251b051) = box23072_15_gram87_run64 :=
  run_from_eq row23072Orientation.signs 32 37 0x74ba71a4a164a3544051a6b06052a5b165b154b1a0b174614351762161b0b4a0b490649074ba71a4a1647461405154b17621a6b0b4a0b4906490a0b14051605265b154b1b4a0b490405154b161b0b4a0b490405174baa3b8a1b8a1646052a13265b154b1a861a6b0a3b061b0b4a0b4906490b960b310a3b886b185b1a2b1a0b140b1b781b351b251b051 box23072_15_gram87_run0_eq (run_from_eq row23072Orientation.signs 32 5 0x74ba71a4a164a3544051a6b06052a5b165b154b1a0b174614351762161b0b4a0b490649074ba71a4a1647461405154b17621a6b0b4a0b4906490a0b14051605265b154b1b4a0b4904051 box23072_15_gram87_run32_eq (box23072_15_gram87_run64_eq))

private def box23072_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram87_run64 0 0 0 5 (190897173406938) false).map Grid.toRows)
private def box23072_15_gram87_left : Option (Grid 12) := box23072_15_gram87_leftRows.map Grid.ofRows
private theorem box23072_15_gram87_left_eq : splitChild? row23072Orientation.signs box23072_15_gram87_run64 0 0 0 5 (190897173406938) false = box23072_15_gram87_left := by decide +kernel

private def box23072_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram87_run64 0 0 0 5 (190897173406938) true).map Grid.toRows)
private def box23072_15_gram87_right : Option (Grid 12) := box23072_15_gram87_rightRows.map Grid.ofRows
private theorem box23072_15_gram87_right_eq : splitChild? row23072Orientation.signs box23072_15_gram87_run64 0 0 0 5 (190897173406938) true = box23072_15_gram87_right := by decide +kernel

private def box23072_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram87_left.bind (run row23072Orientation.signs 32 0xa072a2b1a0b1a27171baa187a1b4b7a471a4a1648153a132a2717461b7217621a6b061b0b4a0b4906490b960712074ba71baa3b8a287a08782b380b3805370526052b7327532a8b1b351b251b05140517321325021505310))).map Grid.toRows)
private def box23072_15_gram88_run0 : Option (Grid 12) := box23072_15_gram88_run0Rows.map Grid.ofRows
private theorem box23072_15_gram88_run0_eq : (box23072_15_gram87_left.bind (run row23072Orientation.signs 32 0xa072a2b1a0b1a27171baa187a1b4b7a471a4a1648153a132a2717461b7217621a6b061b0b4a0b4906490b960712074ba71baa3b8a287a08782b380b3805370526052b7327532a8b1b351b251b05140517321325021505310)) = box23072_15_gram88_run0 := by decide +kernel

private def box23072_15_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram88_run0.bind (run row23072Orientation.signs 12 0xa072a2b1a0b1a27171baa187a1b4b7a471a4a1648153a132))).map Grid.toRows)
private def box23072_15_gram88_run32 : Option (Grid 12) := box23072_15_gram88_run32Rows.map Grid.ofRows
private theorem box23072_15_gram88_run32_eq : (box23072_15_gram88_run0.bind (run row23072Orientation.signs 12 0xa072a2b1a0b1a27171baa187a1b4b7a471a4a1648153a132)) = box23072_15_gram88_run32 := by decide +kernel

private theorem box23072_15_gram88_run : box23072_15_gram87_left.bind (run row23072Orientation.signs 44 0xa072a2b1a0b1a27171baa187a1b4b7a471a4a1648153a132a2717461b7217621a6b061b0b4a0b4906490b960712074ba71baa3b8a287a08782b380b3805370526052b7327532a8b1b351b251b05140517321325021505310) = box23072_15_gram88_run32 :=
  run_from_eq row23072Orientation.signs 32 12 0xa072a2b1a0b1a27171baa187a1b4b7a471a4a1648153a132a2717461b7217621a6b061b0b4a0b4906490b960712074ba71baa3b8a287a08782b380b3805370526052b7327532a8b1b351b251b05140517321325021505310 box23072_15_gram88_run0_eq (box23072_15_gram88_run32_eq)

def box23072_15_gram88 : Tree 12 := .close 44 0xa072a2b1a0b1a27171baa187a1b4b7a471a4a1648153a132a2717461b7217621a6b061b0b4a0b4906490b960712074ba71baa3b8a287a08782b380b3805370526052b7327532a8b1b351b251b05140517321325021505310
private theorem box23072_15_gram88_checked : box23072_15_gram88.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram87_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram88_run (by decide +kernel)

private def box23072_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram87_right.bind (run row23072Orientation.signs 32 0xa0949084a9b398b3b9a3a072a34242b140b1b481a2714351a231b490a94084ba71baa087a1b4a0b4b7a4815370527532a13285b154b1a2b140b1b481a2717461b721762164b061b0b4a0b4908490b9607120321084ba74baa3b8a1b8a087738571a4a16498b380b38153805370526052b7327532a132a8b1a2b140b17461b351b251b05176217321b4a0b4906490325021505310))).map Grid.toRows)
private def box23072_15_gram89_run0 : Option (Grid 12) := box23072_15_gram89_run0Rows.map Grid.ofRows
private theorem box23072_15_gram89_run0_eq : (box23072_15_gram87_right.bind (run row23072Orientation.signs 32 0xa0949084a9b398b3b9a3a072a34242b140b1b481a2714351a231b490a94084ba71baa087a1b4a0b4b7a4815370527532a13285b154b1a2b140b1b481a2717461b721762164b061b0b4a0b4908490b9607120321084ba74baa3b8a1b8a087738571a4a16498b380b38153805370526052b7327532a132a8b1a2b140b17461b351b251b05176217321b4a0b4906490325021505310)) = box23072_15_gram89_run0 := by decide +kernel

private def box23072_15_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram89_run0.bind (run row23072Orientation.signs 32 0xa0949084a9b398b3b9a3a072a34242b140b1b481a2714351a231b490a94084ba71baa087a1b4a0b4b7a4815370527532a13285b154b1a2b140b1b481a2717461b721762164b061b0b4a0b4908490b96071203210))).map Grid.toRows)
private def box23072_15_gram89_run32 : Option (Grid 12) := box23072_15_gram89_run32Rows.map Grid.ofRows
private theorem box23072_15_gram89_run32_eq : (box23072_15_gram89_run0.bind (run row23072Orientation.signs 32 0xa0949084a9b398b3b9a3a072a34242b140b1b481a2714351a231b490a94084ba71baa087a1b4a0b4b7a4815370527532a13285b154b1a2b140b1b481a2717461b721762164b061b0b4a0b4908490b96071203210)) = box23072_15_gram89_run32 := by decide +kernel

private def box23072_15_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram89_run32.bind (run row23072Orientation.signs 10 0xa0949084a9b398b3b9a3a072a34242b140b1b481))).map Grid.toRows)
private def box23072_15_gram89_run64 : Option (Grid 12) := box23072_15_gram89_run64Rows.map Grid.ofRows
private theorem box23072_15_gram89_run64_eq : (box23072_15_gram89_run32.bind (run row23072Orientation.signs 10 0xa0949084a9b398b3b9a3a072a34242b140b1b481)) = box23072_15_gram89_run64 := by decide +kernel

private theorem box23072_15_gram89_run : box23072_15_gram87_right.bind (run row23072Orientation.signs 74 0xa0949084a9b398b3b9a3a072a34242b140b1b481a2714351a231b490a94084ba71baa087a1b4a0b4b7a4815370527532a13285b154b1a2b140b1b481a2717461b721762164b061b0b4a0b4908490b9607120321084ba74baa3b8a1b8a087738571a4a16498b380b38153805370526052b7327532a132a8b1a2b140b17461b351b251b05176217321b4a0b4906490325021505310) = box23072_15_gram89_run64 :=
  run_from_eq row23072Orientation.signs 32 42 0xa0949084a9b398b3b9a3a072a34242b140b1b481a2714351a231b490a94084ba71baa087a1b4a0b4b7a4815370527532a13285b154b1a2b140b1b481a2717461b721762164b061b0b4a0b4908490b9607120321084ba74baa3b8a1b8a087738571a4a16498b380b38153805370526052b7327532a132a8b1a2b140b17461b351b251b05176217321b4a0b4906490325021505310 box23072_15_gram89_run0_eq (run_from_eq row23072Orientation.signs 32 10 0xa0949084a9b398b3b9a3a072a34242b140b1b481a2714351a231b490a94084ba71baa087a1b4a0b4b7a4815370527532a13285b154b1a2b140b1b481a2717461b721762164b061b0b4a0b4908490b96071203210 box23072_15_gram89_run32_eq (box23072_15_gram89_run64_eq))

def box23072_15_gram89 : Tree 12 := .close 74 0xa0949084a9b398b3b9a3a072a34242b140b1b481a2714351a231b490a94084ba71baa087a1b4a0b4b7a4815370527532a13285b154b1a2b140b1b481a2717461b721762164b061b0b4a0b4908490b9607120321084ba74baa3b8a1b8a087738571a4a16498b380b38153805370526052b7327532a132a8b1a2b140b17461b351b251b05176217321b4a0b4906490325021505310
private theorem box23072_15_gram89_checked : box23072_15_gram89.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram89_run (by decide +kernel)

def box23072_15_gram87 : Tree 12 := .split 69 0x74ba71a4a164a3544051a6b06052a5b165b154b1a0b174614351762161b0b4a0b490649074ba71a4a1647461405154b17621a6b0b4a0b4906490a0b14051605265b154b1b4a0b490405154b161b0b4a0b490405174baa3b8a1b8a1646052a13265b154b1a861a6b0a3b061b0b4a0b4906490b960b310a3b886b185b1a2b1a0b140b1b781b351b251b051 0 5 (190897173406938) box23072_15_gram88 box23072_15_gram89
private theorem box23072_15_gram87_checked : box23072_15_gram87.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram86_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram87_run box23072_15_gram87_left_eq box23072_15_gram87_right_eq box23072_15_gram88_checked box23072_15_gram89_checked

private def box23072_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram86_right.bind (run row23072Orientation.signs 22 0x605265b154b1a0b140b161b0b4a0a164605265b140b1a6b061b0b4a0b4906490b960a0b140b1b720b251b051))).map Grid.toRows)
private def box23072_15_gram90_run0 : Option (Grid 12) := box23072_15_gram90_run0Rows.map Grid.ofRows
private theorem box23072_15_gram90_run0_eq : (box23072_15_gram86_right.bind (run row23072Orientation.signs 22 0x605265b154b1a0b140b161b0b4a0a164605265b140b1a6b061b0b4a0b4906490b960a0b140b1b720b251b051)) = box23072_15_gram90_run0 := by decide +kernel

private theorem box23072_15_gram90_run : box23072_15_gram86_right.bind (run row23072Orientation.signs 22 0x605265b154b1a0b140b161b0b4a0a164605265b140b1a6b061b0b4a0b4906490b960a0b140b1b720b251b051) = box23072_15_gram90_run0 :=
  box23072_15_gram90_run0_eq

private def box23072_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram90_run0 0 0 0 5 (190897173406938) false).map Grid.toRows)
private def box23072_15_gram90_left : Option (Grid 12) := box23072_15_gram90_leftRows.map Grid.ofRows
private theorem box23072_15_gram90_left_eq : splitChild? row23072Orientation.signs box23072_15_gram90_run0 0 0 0 5 (190897173406938) false = box23072_15_gram90_left := by decide +kernel

private def box23072_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram90_run0 0 0 0 5 (190897173406938) true).map Grid.toRows)
private def box23072_15_gram90_right : Option (Grid 12) := box23072_15_gram90_rightRows.map Grid.ofRows
private theorem box23072_15_gram90_right_eq : splitChild? row23072Orientation.signs box23072_15_gram90_run0 0 0 0 5 (190897173406938) true = box23072_15_gram90_right := by decide +kernel

private def box23072_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram90_left.bind (run row23072Orientation.signs 32 0x7641649074ba605240b1b721762161b0b4a0b490b960712071baa087a16480b3805365b270526052b7327532b351b251b05140517321a6b06490325021505310))).map Grid.toRows)
private def box23072_15_gram91_run0 : Option (Grid 12) := box23072_15_gram91_run0Rows.map Grid.ofRows
private theorem box23072_15_gram91_run0_eq : (box23072_15_gram90_left.bind (run row23072Orientation.signs 32 0x7641649074ba605240b1b721762161b0b4a0b490b960712071baa087a16480b3805365b270526052b7327532b351b251b05140517321a6b06490325021505310)) = box23072_15_gram91_run0 := by decide +kernel

private theorem box23072_15_gram91_run : box23072_15_gram90_left.bind (run row23072Orientation.signs 32 0x7641649074ba605240b1b721762161b0b4a0b490b960712071baa087a16480b3805365b270526052b7327532b351b251b05140517321a6b06490325021505310) = box23072_15_gram91_run0 :=
  box23072_15_gram91_run0_eq

def box23072_15_gram91 : Tree 12 := .close 32 0x7641649074ba605240b1b721762161b0b4a0b490b960712071baa087a16480b3805365b270526052b7327532b351b251b05140517321a6b06490325021505310
private theorem box23072_15_gram91_checked : box23072_15_gram91.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram91_run (by decide +kernel)

private def box23072_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram90_right.bind (run row23072Orientation.signs 32 0xb0a4a072a2b140b1a271b4a071baa187a087a1b47164a2b37052753261b0b4a0b4906490b960b7207120321074baa3b8a0877385815380537052b732753240b17461b351b251b05176217321b4a0b490325021505310))).map Grid.toRows)
private def box23072_15_gram92_run0 : Option (Grid 12) := box23072_15_gram92_run0Rows.map Grid.ofRows
private theorem box23072_15_gram92_run0_eq : (box23072_15_gram90_right.bind (run row23072Orientation.signs 32 0xb0a4a072a2b140b1a271b4a071baa187a087a1b47164a2b37052753261b0b4a0b4906490b960b7207120321074baa3b8a0877385815380537052b732753240b17461b351b251b05176217321b4a0b490325021505310)) = box23072_15_gram92_run0 := by decide +kernel

private def box23072_15_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram92_run0.bind (run row23072Orientation.signs 11 0xb0a4a072a2b140b1a271b4a071baa187a087a1b47164))).map Grid.toRows)
private def box23072_15_gram92_run32 : Option (Grid 12) := box23072_15_gram92_run32Rows.map Grid.ofRows
private theorem box23072_15_gram92_run32_eq : (box23072_15_gram92_run0.bind (run row23072Orientation.signs 11 0xb0a4a072a2b140b1a271b4a071baa187a087a1b47164)) = box23072_15_gram92_run32 := by decide +kernel

private theorem box23072_15_gram92_run : box23072_15_gram90_right.bind (run row23072Orientation.signs 43 0xb0a4a072a2b140b1a271b4a071baa187a087a1b47164a2b37052753261b0b4a0b4906490b960b7207120321074baa3b8a0877385815380537052b732753240b17461b351b251b05176217321b4a0b490325021505310) = box23072_15_gram92_run32 :=
  run_from_eq row23072Orientation.signs 32 11 0xb0a4a072a2b140b1a271b4a071baa187a087a1b47164a2b37052753261b0b4a0b4906490b960b7207120321074baa3b8a0877385815380537052b732753240b17461b351b251b05176217321b4a0b490325021505310 box23072_15_gram92_run0_eq (box23072_15_gram92_run32_eq)

def box23072_15_gram92 : Tree 12 := .close 43 0xb0a4a072a2b140b1a271b4a071baa187a087a1b47164a2b37052753261b0b4a0b4906490b960b7207120321074baa3b8a0877385815380537052b732753240b17461b351b251b05176217321b4a0b490325021505310
private theorem box23072_15_gram92_checked : box23072_15_gram92.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram92_run (by decide +kernel)

def box23072_15_gram90 : Tree 12 := .split 22 0x605265b154b1a0b140b161b0b4a0a164605265b140b1a6b061b0b4a0b4906490b960a0b140b1b720b251b051 0 5 (190897173406938) box23072_15_gram91 box23072_15_gram92
private theorem box23072_15_gram90_checked : box23072_15_gram90.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram86_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram90_run box23072_15_gram90_left_eq box23072_15_gram90_right_eq box23072_15_gram91_checked box23072_15_gram92_checked

def box23072_15_gram86 : Tree 12 := .split 27 0xa187a08770527532a8617385a16475328671649073857532713240b161b0b490b960b46071203210805360527032b051325021505310 1 11 (99318934780389) box23072_15_gram87 box23072_15_gram90
private theorem box23072_15_gram86_checked : box23072_15_gram86.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram85_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram86_run box23072_15_gram86_left_eq box23072_15_gram86_right_eq box23072_15_gram87_checked box23072_15_gram90_checked

private def box23072_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram85_right.bind (run row23072Orientation.signs 21 0xa16470527532738575327385a194753291b061b0b4906490b4607120321073857032b051325021505310))).map Grid.toRows)
private def box23072_15_gram93_run0 : Option (Grid 12) := box23072_15_gram93_run0Rows.map Grid.ofRows
private theorem box23072_15_gram93_run0_eq : (box23072_15_gram85_right.bind (run row23072Orientation.signs 21 0xa16470527532738575327385a194753291b061b0b4906490b4607120321073857032b051325021505310)) = box23072_15_gram93_run0 := by decide +kernel

private theorem box23072_15_gram93_run : box23072_15_gram85_right.bind (run row23072Orientation.signs 21 0xa16470527532738575327385a194753291b061b0b4906490b4607120321073857032b051325021505310) = box23072_15_gram93_run0 :=
  box23072_15_gram93_run0_eq

private def box23072_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram93_run0 0 0 1 11 (99318934780389) false).map Grid.toRows)
private def box23072_15_gram93_left : Option (Grid 12) := box23072_15_gram93_leftRows.map Grid.ofRows
private theorem box23072_15_gram93_left_eq : splitChild? row23072Orientation.signs box23072_15_gram93_run0 0 0 1 11 (99318934780389) false = box23072_15_gram93_left := by decide +kernel

private def box23072_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram93_run0 0 0 1 11 (99318934780389) true).map Grid.toRows)
private def box23072_15_gram93_right : Option (Grid 12) := box23072_15_gram93_rightRows.map Grid.ofRows
private theorem box23072_15_gram93_right_eq : splitChild? row23072Orientation.signs box23072_15_gram93_run0 0 0 1 11 (99318934780389) true = box23072_15_gram93_right := by decide +kernel

private def box23072_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram93_left.bind (run row23072Orientation.signs 32 0x84bab4a0b49085b140b1b4a0b49040b1b4a040b1b4a0b49040b1b4a040b1b4a0b4908453815385b154b140b14351b4a0b49084ba40b1b4a0a0b3a8b1a861a3b8a1648153a13286b185b165b154b140b1a861a3b061b0b4906490b960b310a3b8815386b185b1a2b1a0b140b1a861b351b251b05161b0))).map Grid.toRows)
private def box23072_15_gram94_run0 : Option (Grid 12) := box23072_15_gram94_run0Rows.map Grid.ofRows
private theorem box23072_15_gram94_run0_eq : (box23072_15_gram93_left.bind (run row23072Orientation.signs 32 0x84bab4a0b49085b140b1b4a0b49040b1b4a040b1b4a0b49040b1b4a040b1b4a0b4908453815385b154b140b14351b4a0b49084ba40b1b4a0a0b3a8b1a861a3b8a1648153a13286b185b165b154b140b1a861a3b061b0b4906490b960b310a3b8815386b185b1a2b1a0b140b1a861b351b251b05161b0)) = box23072_15_gram94_run0 := by decide +kernel

private def box23072_15_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram94_run0.bind (run row23072Orientation.signs 27 0x84bab4a0b49085b140b1b4a0b49040b1b4a040b1b4a0b49040b1b4a040b1b4a0b4908453815385b154b140b14351b4a0b49084ba40b1))).map Grid.toRows)
private def box23072_15_gram94_run32 : Option (Grid 12) := box23072_15_gram94_run32Rows.map Grid.ofRows
private theorem box23072_15_gram94_run32_eq : (box23072_15_gram94_run0.bind (run row23072Orientation.signs 27 0x84bab4a0b49085b140b1b4a0b49040b1b4a040b1b4a0b49040b1b4a040b1b4a0b4908453815385b154b140b14351b4a0b49084ba40b1)) = box23072_15_gram94_run32 := by decide +kernel

private theorem box23072_15_gram94_run : box23072_15_gram93_left.bind (run row23072Orientation.signs 59 0x84bab4a0b49085b140b1b4a0b49040b1b4a040b1b4a0b49040b1b4a040b1b4a0b4908453815385b154b140b14351b4a0b49084ba40b1b4a0a0b3a8b1a861a3b8a1648153a13286b185b165b154b140b1a861a3b061b0b4906490b960b310a3b8815386b185b1a2b1a0b140b1a861b351b251b05161b0) = box23072_15_gram94_run32 :=
  run_from_eq row23072Orientation.signs 32 27 0x84bab4a0b49085b140b1b4a0b49040b1b4a040b1b4a0b49040b1b4a040b1b4a0b4908453815385b154b140b14351b4a0b49084ba40b1b4a0a0b3a8b1a861a3b8a1648153a13286b185b165b154b140b1a861a3b061b0b4906490b960b310a3b8815386b185b1a2b1a0b140b1a861b351b251b05161b0 box23072_15_gram94_run0_eq (box23072_15_gram94_run32_eq)

private def box23072_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram94_run32 0 0 0 5 (196269083190510) false).map Grid.toRows)
private def box23072_15_gram94_left : Option (Grid 12) := box23072_15_gram94_leftRows.map Grid.ofRows
private theorem box23072_15_gram94_left_eq : splitChild? row23072Orientation.signs box23072_15_gram94_run32 0 0 0 5 (196269083190510) false = box23072_15_gram94_left := by decide +kernel

private def box23072_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram94_run32 0 0 0 5 (196269083190510) true).map Grid.toRows)
private def box23072_15_gram94_right : Option (Grid 12) := box23072_15_gram94_rightRows.map Grid.ofRows
private theorem box23072_15_gram94_right_eq : splitChild? row23072Orientation.signs box23072_15_gram94_run32 0 0 0 5 (196269083190510) true = box23072_15_gram94_right := by decide +kernel

private def box23072_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram94_left.bind (run row23072Orientation.signs 22 0xa072a0b1a271a23171baa1b4b481b721b4a0b490b960712081536052a132713284b1a2b1b251b05121505310))).map Grid.toRows)
private def box23072_15_gram95_run0 : Option (Grid 12) := box23072_15_gram95_run0Rows.map Grid.ofRows
private theorem box23072_15_gram95_run0_eq : (box23072_15_gram94_left.bind (run row23072Orientation.signs 22 0xa072a0b1a271a23171baa1b4b481b721b4a0b490b960712081536052a132713284b1a2b1b251b05121505310)) = box23072_15_gram95_run0 := by decide +kernel

private theorem box23072_15_gram95_run : box23072_15_gram94_left.bind (run row23072Orientation.signs 22 0xa072a0b1a271a23171baa1b4b481b721b4a0b490b960712081536052a132713284b1a2b1b251b05121505310) = box23072_15_gram95_run0 :=
  box23072_15_gram95_run0_eq

def box23072_15_gram95 : Tree 12 := .close 22 0xa072a0b1a271a23171baa1b4b481b721b4a0b490b960712081536052a132713284b1a2b1b251b05121505310
private theorem box23072_15_gram95_checked : box23072_15_gram95.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram94_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram95_run (by decide +kernel)

private def box23072_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram94_right.bind (run row23072Orientation.signs 26 0xb481b490b96084ba8153605285b140b1b481903191b0b490b960918498b3815365b2605284b140b1b351b251b0512150b9405310))).map Grid.toRows)
private def box23072_15_gram96_run0 : Option (Grid 12) := box23072_15_gram96_run0Rows.map Grid.ofRows
private theorem box23072_15_gram96_run0_eq : (box23072_15_gram94_right.bind (run row23072Orientation.signs 26 0xb481b490b96084ba8153605285b140b1b481903191b0b490b960918498b3815365b2605284b140b1b351b251b0512150b9405310)) = box23072_15_gram96_run0 := by decide +kernel

private theorem box23072_15_gram96_run : box23072_15_gram94_right.bind (run row23072Orientation.signs 26 0xb481b490b96084ba8153605285b140b1b481903191b0b490b960918498b3815365b2605284b140b1b351b251b0512150b9405310) = box23072_15_gram96_run0 :=
  box23072_15_gram96_run0_eq

def box23072_15_gram96 : Tree 12 := .close 26 0xb481b490b96084ba8153605285b140b1b481903191b0b490b960918498b3815365b2605284b140b1b351b251b0512150b9405310
private theorem box23072_15_gram96_checked : box23072_15_gram96.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram94_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram96_run (by decide +kernel)

def box23072_15_gram94 : Tree 12 := .split 59 0x84bab4a0b49085b140b1b4a0b49040b1b4a040b1b4a0b49040b1b4a040b1b4a0b4908453815385b154b140b14351b4a0b49084ba40b1b4a0a0b3a8b1a861a3b8a1648153a13286b185b165b154b140b1a861a3b061b0b4906490b960b310a3b8815386b185b1a2b1a0b140b1a861b351b251b05161b0 0 5 (196269083190510) box23072_15_gram95 box23072_15_gram96
private theorem box23072_15_gram94_checked : box23072_15_gram94.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram93_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram94_run box23072_15_gram94_left_eq box23072_15_gram94_right_eq box23072_15_gram95_checked box23072_15_gram96_checked

private def box23072_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram93_right.bind (run row23072Orientation.signs 32 0x85b140b1b4a0b490b9608153605285b165b140b161b0b4a0b490b96040b1b4a0b49040b1b781b4a0b49040b1b4a0b49040b1b4a0605265b140b1b4a0b49040b1b4a0b49040b1b4a0a08740b1a86161b0b490b960b4608153805386b140b18671b05161b0))).map Grid.toRows)
private def box23072_15_gram97_run0 : Option (Grid 12) := box23072_15_gram97_run0Rows.map Grid.ofRows
private theorem box23072_15_gram97_run0_eq : (box23072_15_gram93_right.bind (run row23072Orientation.signs 32 0x85b140b1b4a0b490b9608153605285b165b140b161b0b4a0b490b96040b1b4a0b49040b1b781b4a0b49040b1b4a0b49040b1b4a0605265b140b1b4a0b49040b1b4a0b49040b1b4a0a08740b1a86161b0b490b960b4608153805386b140b18671b05161b0)) = box23072_15_gram97_run0 := by decide +kernel

private def box23072_15_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram97_run0.bind (run row23072Orientation.signs 18 0x85b140b1b4a0b490b9608153605285b165b140b161b0b4a0b490b96040b1b4a0b49040b1))).map Grid.toRows)
private def box23072_15_gram97_run32 : Option (Grid 12) := box23072_15_gram97_run32Rows.map Grid.ofRows
private theorem box23072_15_gram97_run32_eq : (box23072_15_gram97_run0.bind (run row23072Orientation.signs 18 0x85b140b1b4a0b490b9608153605285b165b140b161b0b4a0b490b96040b1b4a0b49040b1)) = box23072_15_gram97_run32 := by decide +kernel

private theorem box23072_15_gram97_run : box23072_15_gram93_right.bind (run row23072Orientation.signs 50 0x85b140b1b4a0b490b9608153605285b165b140b161b0b4a0b490b96040b1b4a0b49040b1b781b4a0b49040b1b4a0b49040b1b4a0605265b140b1b4a0b49040b1b4a0b49040b1b4a0a08740b1a86161b0b490b960b4608153805386b140b18671b05161b0) = box23072_15_gram97_run32 :=
  run_from_eq row23072Orientation.signs 32 18 0x85b140b1b4a0b490b9608153605285b165b140b161b0b4a0b490b96040b1b4a0b49040b1b781b4a0b49040b1b4a0b49040b1b4a0605265b140b1b4a0b49040b1b4a0b49040b1b4a0a08740b1a86161b0b490b960b4608153805386b140b18671b05161b0 box23072_15_gram97_run0_eq (box23072_15_gram97_run32_eq)

private def box23072_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram97_run32 0 0 0 5 (196269083190510) false).map Grid.toRows)
private def box23072_15_gram97_left : Option (Grid 12) := box23072_15_gram97_leftRows.map Grid.ofRows
private theorem box23072_15_gram97_left_eq : splitChild? row23072Orientation.signs box23072_15_gram97_run32 0 0 0 5 (196269083190510) false = box23072_15_gram97_left := by decide +kernel

private def box23072_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram97_run32 0 0 0 5 (196269083190510) true).map Grid.toRows)
private def box23072_15_gram97_right : Option (Grid 12) := box23072_15_gram97_rightRows.map Grid.ofRows
private theorem box23072_15_gram97_right_eq : splitChild? row23072Orientation.signs box23072_15_gram97_run32 0 0 0 5 (196269083190510) true = box23072_15_gram97_right := by decide +kernel

private def box23072_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram97_left.bind (run row23072Orientation.signs 32 0xb0a4a072a2b140b1a271b4a0b49071baa187a087a1b4b7a47052753281327132a2b140b17461b721762161b0b4a0b4906490b9607120321074baa0877385825380537052605275327132b251b051325021505310))).map Grid.toRows)
private def box23072_15_gram98_run0 : Option (Grid 12) := box23072_15_gram98_run0Rows.map Grid.ofRows
private theorem box23072_15_gram98_run0_eq : (box23072_15_gram97_left.bind (run row23072Orientation.signs 32 0xb0a4a072a2b140b1a271b4a0b49071baa187a087a1b4b7a47052753281327132a2b140b17461b721762161b0b4a0b4906490b9607120321074baa0877385825380537052605275327132b251b051325021505310)) = box23072_15_gram98_run0 := by decide +kernel

private def box23072_15_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram98_run0.bind (run row23072Orientation.signs 10 0xb0a4a072a2b140b1a271b4a0b49071baa187a087))).map Grid.toRows)
private def box23072_15_gram98_run32 : Option (Grid 12) := box23072_15_gram98_run32Rows.map Grid.ofRows
private theorem box23072_15_gram98_run32_eq : (box23072_15_gram98_run0.bind (run row23072Orientation.signs 10 0xb0a4a072a2b140b1a271b4a0b49071baa187a087)) = box23072_15_gram98_run32 := by decide +kernel

private theorem box23072_15_gram98_run : box23072_15_gram97_left.bind (run row23072Orientation.signs 42 0xb0a4a072a2b140b1a271b4a0b49071baa187a087a1b4b7a47052753281327132a2b140b17461b721762161b0b4a0b4906490b9607120321074baa0877385825380537052605275327132b251b051325021505310) = box23072_15_gram98_run32 :=
  run_from_eq row23072Orientation.signs 32 10 0xb0a4a072a2b140b1a271b4a0b49071baa187a087a1b4b7a47052753281327132a2b140b17461b721762161b0b4a0b4906490b9607120321074baa0877385825380537052605275327132b251b051325021505310 box23072_15_gram98_run0_eq (box23072_15_gram98_run32_eq)

def box23072_15_gram98 : Tree 12 := .close 42 0xb0a4a072a2b140b1a271b4a0b49071baa187a087a1b4b7a47052753281327132a2b140b17461b721762161b0b4a0b4906490b9607120321074baa0877385825380537052605275327132b251b051325021505310
private theorem box23072_15_gram98_checked : box23072_15_gram98.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram97_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram98_run (by decide +kernel)

private def box23072_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram97_right.bind (run row23072Orientation.signs 32 0xb4a0b490b96040ba90a3a072a342a2b142b1a0b140b1b481a2714351a9b0b490b960a94084ba71baa1b8a087a1b4a0b4b7a48153705260527532a13254b1a2b140b1b781a8617461762164b0a3b061b0b4a0b49084906490b96098407120321084ba74baa3b8a087738598b385b380b38153805365b2705260527532713265b1a0b140b1b351b251b05161b0b4a0b490325021505310))).map Grid.toRows)
private def box23072_15_gram99_run0 : Option (Grid 12) := box23072_15_gram99_run0Rows.map Grid.ofRows
private theorem box23072_15_gram99_run0_eq : (box23072_15_gram97_right.bind (run row23072Orientation.signs 32 0xb4a0b490b96040ba90a3a072a342a2b142b1a0b140b1b481a2714351a9b0b490b960a94084ba71baa1b8a087a1b4a0b4b7a48153705260527532a13254b1a2b140b1b781a8617461762164b0a3b061b0b4a0b49084906490b96098407120321084ba74baa3b8a087738598b385b380b38153805365b2705260527532713265b1a0b140b1b351b251b05161b0b4a0b490325021505310)) = box23072_15_gram99_run0 := by decide +kernel

private def box23072_15_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram99_run0.bind (run row23072Orientation.signs 32 0xb4a0b490b96040ba90a3a072a342a2b142b1a0b140b1b481a2714351a9b0b490b960a94084ba71baa1b8a087a1b4a0b4b7a48153705260527532a13254b1a2b140b1b781a8617461762164b0a3b061b0b4a0b4908490))).map Grid.toRows)
private def box23072_15_gram99_run32 : Option (Grid 12) := box23072_15_gram99_run32Rows.map Grid.ofRows
private theorem box23072_15_gram99_run32_eq : (box23072_15_gram99_run0.bind (run row23072Orientation.signs 32 0xb4a0b490b96040ba90a3a072a342a2b142b1a0b140b1b481a2714351a9b0b490b960a94084ba71baa1b8a087a1b4a0b4b7a48153705260527532a13254b1a2b140b1b781a8617461762164b0a3b061b0b4a0b4908490)) = box23072_15_gram99_run32 := by decide +kernel

private def box23072_15_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram99_run32.bind (run row23072Orientation.signs 11 0xb4a0b490b96040ba90a3a072a342a2b142b1a0b140b1))).map Grid.toRows)
private def box23072_15_gram99_run64 : Option (Grid 12) := box23072_15_gram99_run64Rows.map Grid.ofRows
private theorem box23072_15_gram99_run64_eq : (box23072_15_gram99_run32.bind (run row23072Orientation.signs 11 0xb4a0b490b96040ba90a3a072a342a2b142b1a0b140b1)) = box23072_15_gram99_run64 := by decide +kernel

private theorem box23072_15_gram99_run : box23072_15_gram97_right.bind (run row23072Orientation.signs 75 0xb4a0b490b96040ba90a3a072a342a2b142b1a0b140b1b481a2714351a9b0b490b960a94084ba71baa1b8a087a1b4a0b4b7a48153705260527532a13254b1a2b140b1b781a8617461762164b0a3b061b0b4a0b49084906490b96098407120321084ba74baa3b8a087738598b385b380b38153805365b2705260527532713265b1a0b140b1b351b251b05161b0b4a0b490325021505310) = box23072_15_gram99_run64 :=
  run_from_eq row23072Orientation.signs 32 43 0xb4a0b490b96040ba90a3a072a342a2b142b1a0b140b1b481a2714351a9b0b490b960a94084ba71baa1b8a087a1b4a0b4b7a48153705260527532a13254b1a2b140b1b781a8617461762164b0a3b061b0b4a0b49084906490b96098407120321084ba74baa3b8a087738598b385b380b38153805365b2705260527532713265b1a0b140b1b351b251b05161b0b4a0b490325021505310 box23072_15_gram99_run0_eq (run_from_eq row23072Orientation.signs 32 11 0xb4a0b490b96040ba90a3a072a342a2b142b1a0b140b1b481a2714351a9b0b490b960a94084ba71baa1b8a087a1b4a0b4b7a48153705260527532a13254b1a2b140b1b781a8617461762164b0a3b061b0b4a0b4908490 box23072_15_gram99_run32_eq (box23072_15_gram99_run64_eq))

def box23072_15_gram99 : Tree 12 := .close 75 0xb4a0b490b96040ba90a3a072a342a2b142b1a0b140b1b481a2714351a9b0b490b960a94084ba71baa1b8a087a1b4a0b4b7a48153705260527532a13254b1a2b140b1b781a8617461762164b0a3b061b0b4a0b49084906490b96098407120321084ba74baa3b8a087738598b385b380b38153805365b2705260527532713265b1a0b140b1b351b251b05161b0b4a0b490325021505310
private theorem box23072_15_gram99_checked : box23072_15_gram99.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram99_run (by decide +kernel)

def box23072_15_gram97 : Tree 12 := .split 50 0x85b140b1b4a0b490b9608153605285b165b140b161b0b4a0b490b96040b1b4a0b49040b1b781b4a0b49040b1b4a0b49040b1b4a0605265b140b1b4a0b49040b1b4a0b49040b1b4a0a08740b1a86161b0b490b960b4608153805386b140b18671b05161b0 0 5 (196269083190510) box23072_15_gram98 box23072_15_gram99
private theorem box23072_15_gram97_checked : box23072_15_gram97.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram97_run box23072_15_gram97_left_eq box23072_15_gram97_right_eq box23072_15_gram98_checked box23072_15_gram99_checked

def box23072_15_gram93 : Tree 12 := .split 21 0xa16470527532738575327385a194753291b061b0b4906490b4607120321073857032b051325021505310 1 11 (99318934780389) box23072_15_gram94 box23072_15_gram97
private theorem box23072_15_gram93_checked : box23072_15_gram93.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram85_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram93_run box23072_15_gram93_left_eq box23072_15_gram93_right_eq box23072_15_gram94_checked box23072_15_gram97_checked

def box23072_15_gram85 : Tree 12 := .split 4 0xa19491b0b960b051 0 5 (193583128298724) box23072_15_gram86 box23072_15_gram93
theorem box23072_15_gram85_checked : box23072_15_gram85.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram84_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram85_run box23072_15_gram85_left_eq box23072_15_gram85_right_eq box23072_15_gram86_checked box23072_15_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
