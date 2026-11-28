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
private def box23072_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram111_left.bind (run row23072Orientation.signs 4 0x61b0b96061b5b051))).map Grid.toRows)
private def box23072_15_gram112_run0 : Option (Grid 12) := box23072_15_gram112_run0Rows.map Grid.ofRows
private theorem box23072_15_gram112_run0_eq : (box23072_15_gram111_left.bind (run row23072Orientation.signs 4 0x61b0b96061b5b051)) = box23072_15_gram112_run0 := by decide +kernel

private theorem box23072_15_gram112_run : box23072_15_gram111_left.bind (run row23072Orientation.signs 4 0x61b0b96061b5b051) = box23072_15_gram112_run0 :=
  box23072_15_gram112_run0_eq

private def box23072_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram112_run0 0 0 0 5 (204326947865867) false).map Grid.toRows)
private def box23072_15_gram112_left : Option (Grid 12) := box23072_15_gram112_leftRows.map Grid.ofRows
private theorem box23072_15_gram112_left_eq : splitChild? row23072Orientation.signs box23072_15_gram112_run0 0 0 0 5 (204326947865867) false = box23072_15_gram112_left := by decide +kernel

private def box23072_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram112_run0 0 0 0 5 (204326947865867) true).map Grid.toRows)
private def box23072_15_gram112_right : Option (Grid 12) := box23072_15_gram112_rightRows.map Grid.ofRows
private theorem box23072_15_gram112_right_eq : splitChild? row23072Orientation.signs box23072_15_gram112_run0 0 0 0 5 (204326947865867) true = box23072_15_gram112_right := by decide +kernel

private def box23072_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram112_left.bind (run row23072Orientation.signs 21 0xa1646490a194605240b1867191b061b0b490b960b460712065b260527032b251b0513250215065105310))).map Grid.toRows)
private def box23072_15_gram113_run0 : Option (Grid 12) := box23072_15_gram113_run0Rows.map Grid.ofRows
private theorem box23072_15_gram113_run0_eq : (box23072_15_gram112_left.bind (run row23072Orientation.signs 21 0xa1646490a194605240b1867191b061b0b490b960b460712065b260527032b251b0513250215065105310)) = box23072_15_gram113_run0 := by decide +kernel

private theorem box23072_15_gram113_run : box23072_15_gram112_left.bind (run row23072Orientation.signs 21 0xa1646490a194605240b1867191b061b0b490b960b460712065b260527032b251b0513250215065105310) = box23072_15_gram113_run0 :=
  box23072_15_gram113_run0_eq

private def box23072_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram113_run0 0 0 1 11 (99318934780389) false).map Grid.toRows)
private def box23072_15_gram113_left : Option (Grid 12) := box23072_15_gram113_leftRows.map Grid.ofRows
private theorem box23072_15_gram113_left_eq : splitChild? row23072Orientation.signs box23072_15_gram113_run0 0 0 1 11 (99318934780389) false = box23072_15_gram113_left := by decide +kernel

private def box23072_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram113_run0 0 0 1 11 (99318934780389) true).map Grid.toRows)
private def box23072_15_gram113_right : Option (Grid 12) := box23072_15_gram113_rightRows.map Grid.ofRows
private theorem box23072_15_gram113_right_eq : splitChild? row23072Orientation.signs box23072_15_gram113_run0 0 0 1 11 (99318934780389) true = box23072_15_gram113_right := by decide +kernel

private def box23072_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram113_left.bind (run row23072Orientation.signs 32 0xb1966194918498b3815385b164b0b94084ba81baa1b8a1b481b4a8b184b140b1b481b49084baa1b440b1b481b4a0b49084ba815385b184b140b1b4a0b490849084baa0b38153a8b185b140b1a861b4a0b490a3b8a16498b3a0b38153a13286b185b140b1a861a3b061b0b4906490b960b460b310a3b8a1648153805386b185b1a2b1a0b140b1a861b351b251b05161b0))).map Grid.toRows)
private def box23072_15_gram114_run0 : Option (Grid 12) := box23072_15_gram114_run0Rows.map Grid.ofRows
private theorem box23072_15_gram114_run0_eq : (box23072_15_gram113_left.bind (run row23072Orientation.signs 32 0xb1966194918498b3815385b164b0b94084ba81baa1b8a1b481b4a8b184b140b1b481b49084baa1b440b1b481b4a0b49084ba815385b184b140b1b4a0b490849084baa0b38153a8b185b140b1a861b4a0b490a3b8a16498b3a0b38153a13286b185b140b1a861a3b061b0b4906490b960b460b310a3b8a1648153805386b185b1a2b1a0b140b1a861b351b251b05161b0)) = box23072_15_gram114_run0 := by decide +kernel

private def box23072_15_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram114_run0.bind (run row23072Orientation.signs 32 0xb1966194918498b3815385b164b0b94084ba81baa1b8a1b481b4a8b184b140b1b481b49084baa1b440b1b481b4a0b49084ba815385b184b140b1b4a0b490849084baa0b38153a8b185b140b1a861b4a0))).map Grid.toRows)
private def box23072_15_gram114_run32 : Option (Grid 12) := box23072_15_gram114_run32Rows.map Grid.ofRows
private theorem box23072_15_gram114_run32_eq : (box23072_15_gram114_run0.bind (run row23072Orientation.signs 32 0xb1966194918498b3815385b164b0b94084ba81baa1b8a1b481b4a8b184b140b1b481b49084baa1b440b1b481b4a0b49084ba815385b184b140b1b4a0b490849084baa0b38153a8b185b140b1a861b4a0)) = box23072_15_gram114_run32 := by decide +kernel

private def box23072_15_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram114_run32.bind (run row23072Orientation.signs 8 0xb1966194918498b3815385b164b0b940))).map Grid.toRows)
private def box23072_15_gram114_run64 : Option (Grid 12) := box23072_15_gram114_run64Rows.map Grid.ofRows
private theorem box23072_15_gram114_run64_eq : (box23072_15_gram114_run32.bind (run row23072Orientation.signs 8 0xb1966194918498b3815385b164b0b940)) = box23072_15_gram114_run64 := by decide +kernel

private theorem box23072_15_gram114_run : box23072_15_gram113_left.bind (run row23072Orientation.signs 72 0xb1966194918498b3815385b164b0b94084ba81baa1b8a1b481b4a8b184b140b1b481b49084baa1b440b1b481b4a0b49084ba815385b184b140b1b4a0b490849084baa0b38153a8b185b140b1a861b4a0b490a3b8a16498b3a0b38153a13286b185b140b1a861a3b061b0b4906490b960b460b310a3b8a1648153805386b185b1a2b1a0b140b1a861b351b251b05161b0) = box23072_15_gram114_run64 :=
  run_from_eq row23072Orientation.signs 32 40 0xb1966194918498b3815385b164b0b94084ba81baa1b8a1b481b4a8b184b140b1b481b49084baa1b440b1b481b4a0b49084ba815385b184b140b1b4a0b490849084baa0b38153a8b185b140b1a861b4a0b490a3b8a16498b3a0b38153a13286b185b140b1a861a3b061b0b4906490b960b460b310a3b8a1648153805386b185b1a2b1a0b140b1a861b351b251b05161b0 box23072_15_gram114_run0_eq (run_from_eq row23072Orientation.signs 32 8 0xb1966194918498b3815385b164b0b94084ba81baa1b8a1b481b4a8b184b140b1b481b49084baa1b440b1b481b4a0b49084ba815385b184b140b1b4a0b490849084baa0b38153a8b185b140b1a861b4a0 box23072_15_gram114_run32_eq (box23072_15_gram114_run64_eq))

def box23072_15_gram114 : Tree 12 := .close 72 0xb1966194918498b3815385b164b0b94084ba81baa1b8a1b481b4a8b184b140b1b481b49084baa1b440b1b481b4a0b49084ba815385b184b140b1b4a0b490849084baa0b38153a8b185b140b1a861b4a0b490a3b8a16498b3a0b38153a13286b185b140b1a861a3b061b0b4906490b960b460b310a3b8a1648153805386b185b1a2b1a0b140b1a861b351b251b05161b0
private theorem box23072_15_gram114_checked : box23072_15_gram114.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram113_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram114_run (by decide +kernel)

private def box23072_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram113_right.bind (run row23072Orientation.signs 32 0x85b154b140b1b4a0b490815385b140b1b4a0b490815385b140b1b4a0b490815385b140b1b781b4a0b490815385b140b1b4a040b1b4a0b49040b1b4a0a0b3815385b140b1b4a0b490a3b87385a0b3a861a3b8a164815386b185b165b140b1a86161b0b490b960b460b3108671b351b05161b0))).map Grid.toRows)
private def box23072_15_gram115_run0 : Option (Grid 12) := box23072_15_gram115_run0Rows.map Grid.ofRows
private theorem box23072_15_gram115_run0_eq : (box23072_15_gram113_right.bind (run row23072Orientation.signs 32 0x85b154b140b1b4a0b490815385b140b1b4a0b490815385b140b1b4a0b490815385b140b1b781b4a0b490815385b140b1b4a040b1b4a0b49040b1b4a0a0b3815385b140b1b4a0b490a3b87385a0b3a861a3b8a164815386b185b165b140b1a86161b0b490b960b460b3108671b351b05161b0)) = box23072_15_gram115_run0 := by decide +kernel

private def box23072_15_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram115_run0.bind (run row23072Orientation.signs 25 0x85b154b140b1b4a0b490815385b140b1b4a0b490815385b140b1b4a0b490815385b140b1b781b4a0b490815385b140b1b4a0))).map Grid.toRows)
private def box23072_15_gram115_run32 : Option (Grid 12) := box23072_15_gram115_run32Rows.map Grid.ofRows
private theorem box23072_15_gram115_run32_eq : (box23072_15_gram115_run0.bind (run row23072Orientation.signs 25 0x85b154b140b1b4a0b490815385b140b1b4a0b490815385b140b1b4a0b490815385b140b1b781b4a0b490815385b140b1b4a0)) = box23072_15_gram115_run32 := by decide +kernel

private theorem box23072_15_gram115_run : box23072_15_gram113_right.bind (run row23072Orientation.signs 57 0x85b154b140b1b4a0b490815385b140b1b4a0b490815385b140b1b4a0b490815385b140b1b781b4a0b490815385b140b1b4a040b1b4a0b49040b1b4a0a0b3815385b140b1b4a0b490a3b87385a0b3a861a3b8a164815386b185b165b140b1a86161b0b490b960b460b3108671b351b05161b0) = box23072_15_gram115_run32 :=
  run_from_eq row23072Orientation.signs 32 25 0x85b154b140b1b4a0b490815385b140b1b4a0b490815385b140b1b4a0b490815385b140b1b781b4a0b490815385b140b1b4a040b1b4a0b49040b1b4a0a0b3815385b140b1b4a0b490a3b87385a0b3a861a3b8a164815386b185b165b140b1a86161b0b490b960b460b3108671b351b05161b0 box23072_15_gram115_run0_eq (box23072_15_gram115_run32_eq)

private def box23072_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram115_run32 0 0 0 5 (201640992974081) false).map Grid.toRows)
private def box23072_15_gram115_left : Option (Grid 12) := box23072_15_gram115_leftRows.map Grid.ofRows
private theorem box23072_15_gram115_left_eq : splitChild? row23072Orientation.signs box23072_15_gram115_run32 0 0 0 5 (201640992974081) false = box23072_15_gram115_left := by decide +kernel

private def box23072_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram115_run32 0 0 0 5 (201640992974081) true).map Grid.toRows)
private def box23072_15_gram115_right : Option (Grid 12) := box23072_15_gram115_rightRows.map Grid.ofRows
private theorem box23072_15_gram115_right_eq : splitChild? row23072Orientation.signs box23072_15_gram115_run32 0 0 0 5 (201640992974081) true = box23072_15_gram115_right := by decide +kernel

private def box23072_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram115_left.bind (run row23072Orientation.signs 32 0xb4a0b490b9606094908498b3a072a2b140b1b481a27164b0b4a0b4906490b960b94084ba71baa1b8a087a1b4b7a48153705260527532a13285b174b140b1b781b481b4a0b4908490b9609840b7207120321084ba74ba7385a35498b3a2b3a0b380b38153805365b27052605275327132a5b140b1b3514351b251b051b4a0b490325021505310))).map Grid.toRows)
private def box23072_15_gram116_run0 : Option (Grid 12) := box23072_15_gram116_run0Rows.map Grid.ofRows
private theorem box23072_15_gram116_run0_eq : (box23072_15_gram115_left.bind (run row23072Orientation.signs 32 0xb4a0b490b9606094908498b3a072a2b140b1b481a27164b0b4a0b4906490b960b94084ba71baa1b8a087a1b4b7a48153705260527532a13285b174b140b1b781b481b4a0b4908490b9609840b7207120321084ba74ba7385a35498b3a2b3a0b380b38153805365b27052605275327132a5b140b1b3514351b251b051b4a0b490325021505310)) = box23072_15_gram116_run0 := by decide +kernel

private def box23072_15_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram116_run0.bind (run row23072Orientation.signs 32 0xb4a0b490b9606094908498b3a072a2b140b1b481a27164b0b4a0b4906490b960b94084ba71baa1b8a087a1b4b7a48153705260527532a13285b174b140b1b781b481b4a0b490))).map Grid.toRows)
private def box23072_15_gram116_run32 : Option (Grid 12) := box23072_15_gram116_run32Rows.map Grid.ofRows
private theorem box23072_15_gram116_run32_eq : (box23072_15_gram116_run0.bind (run row23072Orientation.signs 32 0xb4a0b490b9606094908498b3a072a2b140b1b481a27164b0b4a0b4906490b960b94084ba71baa1b8a087a1b4b7a48153705260527532a13285b174b140b1b781b481b4a0b490)) = box23072_15_gram116_run32 := by decide +kernel

private def box23072_15_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram116_run32.bind (run row23072Orientation.signs 3 0xb4a0b490b960))).map Grid.toRows)
private def box23072_15_gram116_run64 : Option (Grid 12) := box23072_15_gram116_run64Rows.map Grid.ofRows
private theorem box23072_15_gram116_run64_eq : (box23072_15_gram116_run32.bind (run row23072Orientation.signs 3 0xb4a0b490b960)) = box23072_15_gram116_run64 := by decide +kernel

private theorem box23072_15_gram116_run : box23072_15_gram115_left.bind (run row23072Orientation.signs 67 0xb4a0b490b9606094908498b3a072a2b140b1b481a27164b0b4a0b4906490b960b94084ba71baa1b8a087a1b4b7a48153705260527532a13285b174b140b1b781b481b4a0b4908490b9609840b7207120321084ba74ba7385a35498b3a2b3a0b380b38153805365b27052605275327132a5b140b1b3514351b251b051b4a0b490325021505310) = box23072_15_gram116_run64 :=
  run_from_eq row23072Orientation.signs 32 35 0xb4a0b490b9606094908498b3a072a2b140b1b481a27164b0b4a0b4906490b960b94084ba71baa1b8a087a1b4b7a48153705260527532a13285b174b140b1b781b481b4a0b4908490b9609840b7207120321084ba74ba7385a35498b3a2b3a0b380b38153805365b27052605275327132a5b140b1b3514351b251b051b4a0b490325021505310 box23072_15_gram116_run0_eq (run_from_eq row23072Orientation.signs 32 3 0xb4a0b490b9606094908498b3a072a2b140b1b481a27164b0b4a0b4906490b960b94084ba71baa1b8a087a1b4b7a48153705260527532a13285b174b140b1b781b481b4a0b490 box23072_15_gram116_run32_eq (box23072_15_gram116_run64_eq))

def box23072_15_gram116 : Tree 12 := .close 67 0xb4a0b490b9606094908498b3a072a2b140b1b481a27164b0b4a0b4906490b960b94084ba71baa1b8a087a1b4b7a48153705260527532a13285b174b140b1b781b481b4a0b4908490b9609840b7207120321084ba74ba7385a35498b3a2b3a0b380b38153805365b27052605275327132a5b140b1b3514351b251b051b4a0b490325021505310
private theorem box23072_15_gram116_checked : box23072_15_gram116.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram115_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram116_run (by decide +kernel)

private def box23072_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram115_right.bind (run row23072Orientation.signs 32 0xba41b490b960a18771a6a196a1b461946094918490849164a9b398b3b9a38153764285b142b140b1b481a321a6b064b061b0b4a0b4906490b960a94084ba74baa087a1b4a0b4a2b3815370526052753285b140b1b781b481b4a0b4908490b96098407120321084ba738598b3a0b38153805365b2753240b1b351b251b051325021505310))).map Grid.toRows)
private def box23072_15_gram117_run0 : Option (Grid 12) := box23072_15_gram117_run0Rows.map Grid.ofRows
private theorem box23072_15_gram117_run0_eq : (box23072_15_gram115_right.bind (run row23072Orientation.signs 32 0xba41b490b960a18771a6a196a1b461946094918490849164a9b398b3b9a38153764285b142b140b1b481a321a6b064b061b0b4a0b4906490b960a94084ba74baa087a1b4a0b4a2b3815370526052753285b140b1b781b481b4a0b4908490b96098407120321084ba738598b3a0b38153805365b2753240b1b351b251b051325021505310)) = box23072_15_gram117_run0 := by decide +kernel

private def box23072_15_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram117_run0.bind (run row23072Orientation.signs 32 0xba41b490b960a18771a6a196a1b461946094918490849164a9b398b3b9a38153764285b142b140b1b481a321a6b064b061b0b4a0b4906490b960a94084ba74baa087a1b4))).map Grid.toRows)
private def box23072_15_gram117_run32 : Option (Grid 12) := box23072_15_gram117_run32Rows.map Grid.ofRows
private theorem box23072_15_gram117_run32_eq : (box23072_15_gram117_run0.bind (run row23072Orientation.signs 32 0xba41b490b960a18771a6a196a1b461946094918490849164a9b398b3b9a38153764285b142b140b1b481a321a6b064b061b0b4a0b4906490b960a94084ba74baa087a1b4)) = box23072_15_gram117_run32 := by decide +kernel

private def box23072_15_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram117_run32.bind (run row23072Orientation.signs 2 0xba41b490))).map Grid.toRows)
private def box23072_15_gram117_run64 : Option (Grid 12) := box23072_15_gram117_run64Rows.map Grid.ofRows
private theorem box23072_15_gram117_run64_eq : (box23072_15_gram117_run32.bind (run row23072Orientation.signs 2 0xba41b490)) = box23072_15_gram117_run64 := by decide +kernel

private theorem box23072_15_gram117_run : box23072_15_gram115_right.bind (run row23072Orientation.signs 66 0xba41b490b960a18771a6a196a1b461946094918490849164a9b398b3b9a38153764285b142b140b1b481a321a6b064b061b0b4a0b4906490b960a94084ba74baa087a1b4a0b4a2b3815370526052753285b140b1b781b481b4a0b4908490b96098407120321084ba738598b3a0b38153805365b2753240b1b351b251b051325021505310) = box23072_15_gram117_run64 :=
  run_from_eq row23072Orientation.signs 32 34 0xba41b490b960a18771a6a196a1b461946094918490849164a9b398b3b9a38153764285b142b140b1b481a321a6b064b061b0b4a0b4906490b960a94084ba74baa087a1b4a0b4a2b3815370526052753285b140b1b781b481b4a0b4908490b96098407120321084ba738598b3a0b38153805365b2753240b1b351b251b051325021505310 box23072_15_gram117_run0_eq (run_from_eq row23072Orientation.signs 32 2 0xba41b490b960a18771a6a196a1b461946094918490849164a9b398b3b9a38153764285b142b140b1b481a321a6b064b061b0b4a0b4906490b960a94084ba74baa087a1b4 box23072_15_gram117_run32_eq (box23072_15_gram117_run64_eq))

def box23072_15_gram117 : Tree 12 := .close 66 0xba41b490b960a18771a6a196a1b461946094918490849164a9b398b3b9a38153764285b142b140b1b481a321a6b064b061b0b4a0b4906490b960a94084ba74baa087a1b4a0b4a2b3815370526052753285b140b1b781b481b4a0b4908490b96098407120321084ba738598b3a0b38153805365b2753240b1b351b251b051325021505310
private theorem box23072_15_gram117_checked : box23072_15_gram117.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram115_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram117_run (by decide +kernel)

def box23072_15_gram115 : Tree 12 := .split 57 0x85b154b140b1b4a0b490815385b140b1b4a0b490815385b140b1b4a0b490815385b140b1b781b4a0b490815385b140b1b4a040b1b4a0b49040b1b4a0a0b3815385b140b1b4a0b490a3b87385a0b3a861a3b8a164815386b185b165b140b1a86161b0b490b960b460b3108671b351b05161b0 0 5 (201640992974081) box23072_15_gram116 box23072_15_gram117
private theorem box23072_15_gram115_checked : box23072_15_gram115.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram113_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram115_run box23072_15_gram115_left_eq box23072_15_gram115_right_eq box23072_15_gram116_checked box23072_15_gram117_checked

def box23072_15_gram113 : Tree 12 := .split 21 0xa1646490a194605240b1867191b061b0b490b960b460712065b260527032b251b0513250215065105310 1 11 (99318934780389) box23072_15_gram114 box23072_15_gram115
private theorem box23072_15_gram113_checked : box23072_15_gram113.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram112_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram113_run box23072_15_gram113_left_eq box23072_15_gram113_right_eq box23072_15_gram114_checked box23072_15_gram115_checked

private def box23072_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram112_right.bind (run row23072Orientation.signs 21 0xb490b460a194849340b191b0b4904390b960b460a3b898b398538153a8b2b351b251b051215095305310))).map Grid.toRows)
private def box23072_15_gram118_run0 : Option (Grid 12) := box23072_15_gram118_run0Rows.map Grid.ofRows
private theorem box23072_15_gram118_run0_eq : (box23072_15_gram112_right.bind (run row23072Orientation.signs 21 0xb490b460a194849340b191b0b4904390b960b460a3b898b398538153a8b2b351b251b051215095305310)) = box23072_15_gram118_run0 := by decide +kernel

private theorem box23072_15_gram118_run : box23072_15_gram112_right.bind (run row23072Orientation.signs 21 0xb490b460a194849340b191b0b4904390b960b460a3b898b398538153a8b2b351b251b051215095305310) = box23072_15_gram118_run0 :=
  box23072_15_gram118_run0_eq

private def box23072_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram118_run0 0 0 1 11 (99318934780389) false).map Grid.toRows)
private def box23072_15_gram118_left : Option (Grid 12) := box23072_15_gram118_leftRows.map Grid.ofRows
private theorem box23072_15_gram118_left_eq : splitChild? row23072Orientation.signs box23072_15_gram118_run0 0 0 1 11 (99318934780389) false = box23072_15_gram118_left := by decide +kernel

private def box23072_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram118_run0 0 0 1 11 (99318934780389) true).map Grid.toRows)
private def box23072_15_gram118_right : Option (Grid 12) := box23072_15_gram118_rightRows.map Grid.ofRows
private theorem box23072_15_gram118_right_eq : splitChild? row23072Orientation.signs box23072_15_gram118_run0 0 0 1 11 (99318934780389) true = box23072_15_gram118_right := by decide +kernel

private def box23072_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram118_left.bind (run row23072Orientation.signs 32 0x9184916498b3815385b164b0b4906490b960b94084ba81baa1b4908498b3b9a3a8b140b1b481a341b490a94084ba43baa3b8a1b8a1b4a0b4a3548153a5b185b184b154b140b1a8614351b4a0b4908490a164a0b38153a13286b185b154b140b1a3b061b0b4a0b490b960a3b8a2b3a0b381538053a8b285b140b1b351b251b051))).map Grid.toRows)
private def box23072_15_gram119_run0 : Option (Grid 12) := box23072_15_gram119_run0Rows.map Grid.ofRows
private theorem box23072_15_gram119_run0_eq : (box23072_15_gram118_left.bind (run row23072Orientation.signs 32 0x9184916498b3815385b164b0b4906490b960b94084ba81baa1b4908498b3b9a3a8b140b1b481a341b490a94084ba43baa3b8a1b8a1b4a0b4a3548153a5b185b184b154b140b1a8614351b4a0b4908490a164a0b38153a13286b185b154b140b1a3b061b0b4a0b490b960a3b8a2b3a0b381538053a8b285b140b1b351b251b051)) = box23072_15_gram119_run0 := by decide +kernel

private def box23072_15_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram119_run0.bind (run row23072Orientation.signs 32 0x9184916498b3815385b164b0b4906490b960b94084ba81baa1b4908498b3b9a3a8b140b1b481a341b490a94084ba43baa3b8a1b8a1b4a0b4a3548153a5b185b1))).map Grid.toRows)
private def box23072_15_gram119_run32 : Option (Grid 12) := box23072_15_gram119_run32Rows.map Grid.ofRows
private theorem box23072_15_gram119_run32_eq : (box23072_15_gram119_run0.bind (run row23072Orientation.signs 32 0x9184916498b3815385b164b0b4906490b960b94084ba81baa1b4908498b3b9a3a8b140b1b481a341b490a94084ba43baa3b8a1b8a1b4a0b4a3548153a5b185b1)) = box23072_15_gram119_run32 := by decide +kernel

private theorem box23072_15_gram119_run : box23072_15_gram118_left.bind (run row23072Orientation.signs 64 0x9184916498b3815385b164b0b4906490b960b94084ba81baa1b4908498b3b9a3a8b140b1b481a341b490a94084ba43baa3b8a1b8a1b4a0b4a3548153a5b185b184b154b140b1a8614351b4a0b4908490a164a0b38153a13286b185b154b140b1a3b061b0b4a0b490b960a3b8a2b3a0b381538053a8b285b140b1b351b251b051) = box23072_15_gram119_run32 :=
  run_from_eq row23072Orientation.signs 32 32 0x9184916498b3815385b164b0b4906490b960b94084ba81baa1b4908498b3b9a3a8b140b1b481a341b490a94084ba43baa3b8a1b8a1b4a0b4a3548153a5b185b184b154b140b1a8614351b4a0b4908490a164a0b38153a13286b185b154b140b1a3b061b0b4a0b490b960a3b8a2b3a0b381538053a8b285b140b1b351b251b051 box23072_15_gram119_run0_eq (box23072_15_gram119_run32_eq)

def box23072_15_gram119 : Tree 12 := .close 64 0x9184916498b3815385b164b0b4906490b960b94084ba81baa1b4908498b3b9a3a8b140b1b481a341b490a94084ba43baa3b8a1b8a1b4a0b4a3548153a5b185b184b154b140b1a8614351b4a0b4908490a164a0b38153a13286b185b154b140b1a3b061b0b4a0b490b960a3b8a2b3a0b381538053a8b285b140b1b351b251b051
private theorem box23072_15_gram119_checked : box23072_15_gram119.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram118_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram119_run (by decide +kernel)

private def box23072_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram118_right.bind (run row23072Orientation.signs 32 0x9184916498b3819364b091b06490b960984084ba90b6609440b1b481903164b0b94084ba918498b340b1b481b490b940984084ba40b1b481b49084ba815385b184b140b1a861b4a0b4908490a164a0b3815385b140b191b061b0b4a0b490b960a3b8a0b380b381538053a8b286b185b140b1b351b251b05161b0))).map Grid.toRows)
private def box23072_15_gram120_run0 : Option (Grid 12) := box23072_15_gram120_run0Rows.map Grid.ofRows
private theorem box23072_15_gram120_run0_eq : (box23072_15_gram118_right.bind (run row23072Orientation.signs 32 0x9184916498b3819364b091b06490b960984084ba90b6609440b1b481903164b0b94084ba918498b340b1b481b490b940984084ba40b1b481b49084ba815385b184b140b1a861b4a0b4908490a164a0b3815385b140b191b061b0b4a0b490b960a3b8a0b380b381538053a8b286b185b140b1b351b251b05161b0)) = box23072_15_gram120_run0 := by decide +kernel

private def box23072_15_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram120_run0.bind (run row23072Orientation.signs 29 0x9184916498b3819364b091b06490b960984084ba90b6609440b1b481903164b0b94084ba918498b340b1b481b490b940984084ba40b1b481b490))).map Grid.toRows)
private def box23072_15_gram120_run32 : Option (Grid 12) := box23072_15_gram120_run32Rows.map Grid.ofRows
private theorem box23072_15_gram120_run32_eq : (box23072_15_gram120_run0.bind (run row23072Orientation.signs 29 0x9184916498b3819364b091b06490b960984084ba90b6609440b1b481903164b0b94084ba918498b340b1b481b490b940984084ba40b1b481b490)) = box23072_15_gram120_run32 := by decide +kernel

private theorem box23072_15_gram120_run : box23072_15_gram118_right.bind (run row23072Orientation.signs 61 0x9184916498b3819364b091b06490b960984084ba90b6609440b1b481903164b0b94084ba918498b340b1b481b490b940984084ba40b1b481b49084ba815385b184b140b1a861b4a0b4908490a164a0b3815385b140b191b061b0b4a0b490b960a3b8a0b380b381538053a8b286b185b140b1b351b251b05161b0) = box23072_15_gram120_run32 :=
  run_from_eq row23072Orientation.signs 32 29 0x9184916498b3819364b091b06490b960984084ba90b6609440b1b481903164b0b94084ba918498b340b1b481b490b940984084ba40b1b481b49084ba815385b184b140b1a861b4a0b4908490a164a0b3815385b140b191b061b0b4a0b490b960a3b8a0b380b381538053a8b286b185b140b1b351b251b05161b0 box23072_15_gram120_run0_eq (box23072_15_gram120_run32_eq)

def box23072_15_gram120 : Tree 12 := .close 61 0x9184916498b3819364b091b06490b960984084ba90b6609440b1b481903164b0b94084ba918498b340b1b481b490b940984084ba40b1b481b49084ba815385b184b140b1a861b4a0b4908490a164a0b3815385b140b191b061b0b4a0b490b960a3b8a0b380b381538053a8b286b185b140b1b351b251b05161b0
private theorem box23072_15_gram120_checked : box23072_15_gram120.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram118_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram120_run (by decide +kernel)

def box23072_15_gram118 : Tree 12 := .split 21 0xb490b460a194849340b191b0b4904390b960b460a3b898b398538153a8b2b351b251b051215095305310 1 11 (99318934780389) box23072_15_gram119 box23072_15_gram120
private theorem box23072_15_gram118_checked : box23072_15_gram118.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram118_run box23072_15_gram118_left_eq box23072_15_gram118_right_eq box23072_15_gram119_checked box23072_15_gram120_checked

def box23072_15_gram112 : Tree 12 := .split 4 0x61b0b96061b5b051 0 5 (204326947865867) box23072_15_gram113 box23072_15_gram118
theorem box23072_15_gram112_checked : box23072_15_gram112.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram111_left = true :=
  Tree.checkToFrom_split_eq box23072_15_gram112_run box23072_15_gram112_left_eq box23072_15_gram112_right_eq box23072_15_gram113_checked box23072_15_gram118_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
