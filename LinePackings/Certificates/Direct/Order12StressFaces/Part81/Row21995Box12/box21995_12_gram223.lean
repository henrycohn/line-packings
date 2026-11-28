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
private def box21995_12_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram222_left.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_12_gram223_run0 : Option (Grid 12) := box21995_12_gram223_run0Rows.map Grid.ofRows
private theorem box21995_12_gram223_run0_eq : (box21995_12_gram222_left.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_12_gram223_run0 := by decide +kernel

private theorem box21995_12_gram223_run : box21995_12_gram222_left.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_12_gram223_run0 :=
  box21995_12_gram223_run0_eq

private def box21995_12_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram223_run0 0 0 0 5 (192479374126124) false).map Grid.toRows)
private def box21995_12_gram223_left : Option (Grid 12) := box21995_12_gram223_leftRows.map Grid.ofRows
private theorem box21995_12_gram223_left_eq : splitChild? row21995Orientation.signs box21995_12_gram223_run0 0 0 0 5 (192479374126124) false = box21995_12_gram223_left := by decide +kernel

private def box21995_12_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram223_run0 0 0 0 5 (192479374126124) true).map Grid.toRows)
private def box21995_12_gram223_right : Option (Grid 12) := box21995_12_gram223_rightRows.map Grid.ofRows
private theorem box21995_12_gram223_right_eq : splitChild? row21995Orientation.signs box21995_12_gram223_run0 0 0 0 5 (192479374126124) true = box21995_12_gram223_right := by decide +kernel

private def box21995_12_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram223_left.bind (run row21995Orientation.signs 9 0x705275327032321073859083805321505310))).map Grid.toRows)
private def box21995_12_gram224_run0 : Option (Grid 12) := box21995_12_gram224_run0Rows.map Grid.ofRows
private theorem box21995_12_gram224_run0_eq : (box21995_12_gram223_left.bind (run row21995Orientation.signs 9 0x705275327032321073859083805321505310)) = box21995_12_gram224_run0 := by decide +kernel

private theorem box21995_12_gram224_run : box21995_12_gram223_left.bind (run row21995Orientation.signs 9 0x705275327032321073859083805321505310) = box21995_12_gram224_run0 :=
  box21995_12_gram224_run0_eq

private def box21995_12_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram224_run0 0 0 1 11 (106833044371280) false).map Grid.toRows)
private def box21995_12_gram224_left : Option (Grid 12) := box21995_12_gram224_leftRows.map Grid.ofRows
private theorem box21995_12_gram224_left_eq : splitChild? row21995Orientation.signs box21995_12_gram224_run0 0 0 1 11 (106833044371280) false = box21995_12_gram224_left := by decide +kernel

private def box21995_12_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram224_run0 0 0 1 11 (106833044371280) true).map Grid.toRows)
private def box21995_12_gram224_right : Option (Grid 12) := box21995_12_gram224_rightRows.map Grid.ofRows
private theorem box21995_12_gram224_right_eq : splitChild? row21995Orientation.signs box21995_12_gram224_run0 0 0 1 11 (106833044371280) true = box21995_12_gram224_right := by decide +kernel

private def box21995_12_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram224_left.bind (run row21995Orientation.signs 32 0xa164a6b040b1a091a164a6b0b46040b1a091b460a16440b1a6b0b46040b1a091a16461b2a6b0b690b460a091a16461b260b2a6b091b0b690a3b8a0879083a8b260b2b690738598b385b382b380b3b310a0b2b251b051))).map Grid.toRows)
private def box21995_12_gram225_run0 : Option (Grid 12) := box21995_12_gram225_run0Rows.map Grid.ofRows
private theorem box21995_12_gram225_run0_eq : (box21995_12_gram224_left.bind (run row21995Orientation.signs 32 0xa164a6b040b1a091a164a6b0b46040b1a091b460a16440b1a6b0b46040b1a091a16461b2a6b0b690b460a091a16461b260b2a6b091b0b690a3b8a0879083a8b260b2b690738598b385b382b380b3b310a0b2b251b051)) = box21995_12_gram225_run0 := by decide +kernel

private def box21995_12_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram225_run0.bind (run row21995Orientation.signs 11 0xa164a6b040b1a091a164a6b0b46040b1a091b460a164))).map Grid.toRows)
private def box21995_12_gram225_run32 : Option (Grid 12) := box21995_12_gram225_run32Rows.map Grid.ofRows
private theorem box21995_12_gram225_run32_eq : (box21995_12_gram225_run0.bind (run row21995Orientation.signs 11 0xa164a6b040b1a091a164a6b0b46040b1a091b460a164)) = box21995_12_gram225_run32 := by decide +kernel

private theorem box21995_12_gram225_run : box21995_12_gram224_left.bind (run row21995Orientation.signs 43 0xa164a6b040b1a091a164a6b0b46040b1a091b460a16440b1a6b0b46040b1a091a16461b2a6b0b690b460a091a16461b260b2a6b091b0b690a3b8a0879083a8b260b2b690738598b385b382b380b3b310a0b2b251b051) = box21995_12_gram225_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xa164a6b040b1a091a164a6b0b46040b1a091b460a16440b1a6b0b46040b1a091a16461b2a6b0b690b460a091a16461b260b2a6b091b0b690a3b8a0879083a8b260b2b690738598b385b382b380b3b310a0b2b251b051 box21995_12_gram225_run0_eq (box21995_12_gram225_run32_eq)

private def box21995_12_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram225_run32 0 0 0 5 (189794178159038) false).map Grid.toRows)
private def box21995_12_gram225_left : Option (Grid 12) := box21995_12_gram225_leftRows.map Grid.ofRows
private theorem box21995_12_gram225_left_eq : splitChild? row21995Orientation.signs box21995_12_gram225_run32 0 0 0 5 (189794178159038) false = box21995_12_gram225_left := by decide +kernel

private def box21995_12_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram225_run32 0 0 0 5 (189794178159038) true).map Grid.toRows)
private def box21995_12_gram225_right : Option (Grid 12) := box21995_12_gram225_rightRows.map Grid.ofRows
private theorem box21995_12_gram225_right_eq : splitChild? row21995Orientation.signs box21995_12_gram225_run32 0 0 0 5 (189794178159038) true = box21995_12_gram225_right := by decide +kernel

private def box21995_12_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram225_left.bind (run row21995Orientation.signs 32 0xb1a771a4a16461b2b73274b1a6b0a1b0b4a0b690b460b720712074baa087a1b57385a5b385b380b390838053a8b260b27052b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram226_run0 : Option (Grid 12) := box21995_12_gram226_run0Rows.map Grid.ofRows
private theorem box21995_12_gram226_run0_eq : (box21995_12_gram225_left.bind (run row21995Orientation.signs 32 0xb1a771a4a16461b2b73274b1a6b0a1b0b4a0b690b460b720712074baa087a1b57385a5b385b380b390838053a8b260b27052b7327532b351b251b051325021505310)) = box21995_12_gram226_run0 := by decide +kernel

private def box21995_12_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram226_run0.bind (run row21995Orientation.signs 1 0xb1a7))).map Grid.toRows)
private def box21995_12_gram226_run32 : Option (Grid 12) := box21995_12_gram226_run32Rows.map Grid.ofRows
private theorem box21995_12_gram226_run32_eq : (box21995_12_gram226_run0.bind (run row21995Orientation.signs 1 0xb1a7)) = box21995_12_gram226_run32 := by decide +kernel

private theorem box21995_12_gram226_run : box21995_12_gram225_left.bind (run row21995Orientation.signs 33 0xb1a771a4a16461b2b73274b1a6b0a1b0b4a0b690b460b720712074baa087a1b57385a5b385b380b390838053a8b260b27052b7327532b351b251b051325021505310) = box21995_12_gram226_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xb1a771a4a16461b2b73274b1a6b0a1b0b4a0b690b460b720712074baa087a1b57385a5b385b380b390838053a8b260b27052b7327532b351b251b051325021505310 box21995_12_gram226_run0_eq (box21995_12_gram226_run32_eq)

def box21995_12_gram226 : Tree 12 := .close 33 0xb1a771a4a16461b2b73274b1a6b0a1b0b4a0b690b460b720712074baa087a1b57385a5b385b380b390838053a8b260b27052b7327532b351b251b051325021505310
private theorem box21995_12_gram226_checked : box21995_12_gram226.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram225_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram226_run (by decide +kernel)

private def box21995_12_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram225_right.bind (run row21995Orientation.signs 32 0xb1a771a4a16461b2b76276527642b732753274b142b1a6b0a1b0b4a0b690b460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b265b260b27052b732753240b1a091b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_12_gram227_run0 : Option (Grid 12) := box21995_12_gram227_run0Rows.map Grid.ofRows
private theorem box21995_12_gram227_run0_eq : (box21995_12_gram225_right.bind (run row21995Orientation.signs 32 0xb1a771a4a16461b2b76276527642b732753274b142b1a6b0a1b0b4a0b690b460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b265b260b27052b732753240b1a091b351b251b051b460325021505310)) = box21995_12_gram227_run0 := by decide +kernel

private def box21995_12_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram227_run0.bind (run row21995Orientation.signs 12 0xb1a771a4a16461b2b76276527642b732753274b142b1a6b0))).map Grid.toRows)
private def box21995_12_gram227_run32 : Option (Grid 12) := box21995_12_gram227_run32Rows.map Grid.ofRows
private theorem box21995_12_gram227_run32_eq : (box21995_12_gram227_run0.bind (run row21995Orientation.signs 12 0xb1a771a4a16461b2b76276527642b732753274b142b1a6b0)) = box21995_12_gram227_run32 := by decide +kernel

private theorem box21995_12_gram227_run : box21995_12_gram225_right.bind (run row21995Orientation.signs 44 0xb1a771a4a16461b2b76276527642b732753274b142b1a6b0a1b0b4a0b690b460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b265b260b27052b732753240b1a091b351b251b051b460325021505310) = box21995_12_gram227_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xb1a771a4a16461b2b76276527642b732753274b142b1a6b0a1b0b4a0b690b460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b265b260b27052b732753240b1a091b351b251b051b460325021505310 box21995_12_gram227_run0_eq (box21995_12_gram227_run32_eq)

def box21995_12_gram227 : Tree 12 := .close 44 0xb1a771a4a16461b2b76276527642b732753274b142b1a6b0a1b0b4a0b690b460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b265b260b27052b732753240b1a091b351b251b051b460325021505310
private theorem box21995_12_gram227_checked : box21995_12_gram227.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram225_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram227_run (by decide +kernel)

def box21995_12_gram225 : Tree 12 := .split 43 0xa164a6b040b1a091a164a6b0b46040b1a091b460a16440b1a6b0b46040b1a091a16461b2a6b0b690b460a091a16461b260b2a6b091b0b690a3b8a0879083a8b260b2b690738598b385b382b380b3b310a0b2b251b051 0 5 (189794178159038) box21995_12_gram226 box21995_12_gram227
private theorem box21995_12_gram225_checked : box21995_12_gram225.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram224_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram225_run box21995_12_gram225_left_eq box21995_12_gram225_right_eq box21995_12_gram226_checked box21995_12_gram227_checked

private def box21995_12_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram224_right.bind (run row21995Orientation.signs 32 0xa164a6b0a091a164a6b040b1a091a16461b2a6b0b690b46060b2a091b690a16461b260b2a6b0b690a091a16461b260b2a6b0b690a087a8b260b2b69082b380b360b291b0b690b3107385a0b2b251b051))).map Grid.toRows)
private def box21995_12_gram228_run0 : Option (Grid 12) := box21995_12_gram228_run0Rows.map Grid.ofRows
private theorem box21995_12_gram228_run0_eq : (box21995_12_gram224_right.bind (run row21995Orientation.signs 32 0xa164a6b0a091a164a6b040b1a091a16461b2a6b0b690b46060b2a091b690a16461b260b2a6b0b690a091a16461b260b2a6b0b690a087a8b260b2b69082b380b360b291b0b690b3107385a0b2b251b051)) = box21995_12_gram228_run0 := by decide +kernel

private def box21995_12_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram228_run0.bind (run row21995Orientation.signs 8 0xa164a6b0a091a164a6b040b1a091a164))).map Grid.toRows)
private def box21995_12_gram228_run32 : Option (Grid 12) := box21995_12_gram228_run32Rows.map Grid.ofRows
private theorem box21995_12_gram228_run32_eq : (box21995_12_gram228_run0.bind (run row21995Orientation.signs 8 0xa164a6b0a091a164a6b040b1a091a164)) = box21995_12_gram228_run32 := by decide +kernel

private theorem box21995_12_gram228_run : box21995_12_gram224_right.bind (run row21995Orientation.signs 40 0xa164a6b0a091a164a6b040b1a091a16461b2a6b0b690b46060b2a091b690a16461b260b2a6b0b690a091a16461b260b2a6b0b690a087a8b260b2b69082b380b360b291b0b690b3107385a0b2b251b051) = box21995_12_gram228_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0xa164a6b0a091a164a6b040b1a091a16461b2a6b0b690b46060b2a091b690a16461b260b2a6b0b690a091a16461b260b2a6b0b690a087a8b260b2b69082b380b360b291b0b690b3107385a0b2b251b051 box21995_12_gram228_run0_eq (box21995_12_gram228_run32_eq)

private def box21995_12_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram228_run32 0 0 0 5 (189794178159038) false).map Grid.toRows)
private def box21995_12_gram228_left : Option (Grid 12) := box21995_12_gram228_leftRows.map Grid.ofRows
private theorem box21995_12_gram228_left_eq : splitChild? row21995Orientation.signs box21995_12_gram228_run32 0 0 0 5 (189794178159038) false = box21995_12_gram228_left := by decide +kernel

private def box21995_12_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram228_run32 0 0 0 5 (189794178159038) true).map Grid.toRows)
private def box21995_12_gram228_right : Option (Grid 12) := box21995_12_gram228_rightRows.map Grid.ofRows
private theorem box21995_12_gram228_right_eq : splitChild? row21995Orientation.signs box21995_12_gram228_run32 0 0 0 5 (189794178159038) true = box21995_12_gram228_right := by decide +kernel

private def box21995_12_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram228_left.bind (run row21995Orientation.signs 29 0x71baa187a164815361b2b762b7327621a6b061b0b6907120b3103210a087738585b380b390838053a8b2a0b260b27052b351b251b05121505310))).map Grid.toRows)
private def box21995_12_gram229_run0 : Option (Grid 12) := box21995_12_gram229_run0Rows.map Grid.ofRows
private theorem box21995_12_gram229_run0_eq : (box21995_12_gram228_left.bind (run row21995Orientation.signs 29 0x71baa187a164815361b2b762b7327621a6b061b0b6907120b3103210a087738585b380b390838053a8b2a0b260b27052b351b251b05121505310)) = box21995_12_gram229_run0 := by decide +kernel

private theorem box21995_12_gram229_run : box21995_12_gram228_left.bind (run row21995Orientation.signs 29 0x71baa187a164815361b2b762b7327621a6b061b0b6907120b3103210a087738585b380b390838053a8b2a0b260b27052b351b251b05121505310) = box21995_12_gram229_run0 :=
  box21995_12_gram229_run0_eq

def box21995_12_gram229 : Tree 12 := .close 29 0x71baa187a164815361b2b762b7327621a6b061b0b6907120b3103210a087738585b380b390838053a8b2a0b260b27052b351b251b05121505310
private theorem box21995_12_gram229_checked : box21995_12_gram229.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram228_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram229_run (by decide +kernel)

private def box21995_12_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram228_right.bind (run row21995Orientation.signs 32 0x71baa187a164a8b261b2b76276527642b732753242b1a6b0b4a0b6907120b310321074baa087738585b382b380b390838053a8b265b260b27052b732753240b1a091b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_12_gram230_run0 : Option (Grid 12) := box21995_12_gram230_run0Rows.map Grid.ofRows
private theorem box21995_12_gram230_run0_eq : (box21995_12_gram228_right.bind (run row21995Orientation.signs 32 0x71baa187a164a8b261b2b76276527642b732753242b1a6b0b4a0b6907120b310321074baa087738585b382b380b390838053a8b265b260b27052b732753240b1a091b351b251b051b460325021505310)) = box21995_12_gram230_run0 := by decide +kernel

private def box21995_12_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram230_run0.bind (run row21995Orientation.signs 8 0x71baa187a164a8b261b2b76276527642))).map Grid.toRows)
private def box21995_12_gram230_run32 : Option (Grid 12) := box21995_12_gram230_run32Rows.map Grid.ofRows
private theorem box21995_12_gram230_run32_eq : (box21995_12_gram230_run0.bind (run row21995Orientation.signs 8 0x71baa187a164a8b261b2b76276527642)) = box21995_12_gram230_run32 := by decide +kernel

private theorem box21995_12_gram230_run : box21995_12_gram228_right.bind (run row21995Orientation.signs 40 0x71baa187a164a8b261b2b76276527642b732753242b1a6b0b4a0b6907120b310321074baa087738585b382b380b390838053a8b265b260b27052b732753240b1a091b351b251b051b460325021505310) = box21995_12_gram230_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0x71baa187a164a8b261b2b76276527642b732753242b1a6b0b4a0b6907120b310321074baa087738585b382b380b390838053a8b265b260b27052b732753240b1a091b351b251b051b460325021505310 box21995_12_gram230_run0_eq (box21995_12_gram230_run32_eq)

def box21995_12_gram230 : Tree 12 := .close 40 0x71baa187a164a8b261b2b76276527642b732753242b1a6b0b4a0b6907120b310321074baa087738585b382b380b390838053a8b265b260b27052b732753240b1a091b351b251b051b460325021505310
private theorem box21995_12_gram230_checked : box21995_12_gram230.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram228_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram230_run (by decide +kernel)

def box21995_12_gram228 : Tree 12 := .split 40 0xa164a6b0a091a164a6b040b1a091a16461b2a6b0b690b46060b2a091b690a16461b260b2a6b0b690a091a16461b260b2a6b0b690a087a8b260b2b69082b380b360b291b0b690b3107385a0b2b251b051 0 5 (189794178159038) box21995_12_gram229 box21995_12_gram230
private theorem box21995_12_gram228_checked : box21995_12_gram228.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram224_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram228_run box21995_12_gram228_left_eq box21995_12_gram228_right_eq box21995_12_gram229_checked box21995_12_gram230_checked

def box21995_12_gram224 : Tree 12 := .split 9 0x705275327032321073859083805321505310 1 11 (106833044371280) box21995_12_gram225 box21995_12_gram228
private theorem box21995_12_gram224_checked : box21995_12_gram224.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram223_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram224_run box21995_12_gram224_left_eq box21995_12_gram224_right_eq box21995_12_gram225_checked box21995_12_gram228_checked

private def box21995_12_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram223_right.bind (run row21995Orientation.signs 9 0x75327032b690321073859083805321505310))).map Grid.toRows)
private def box21995_12_gram231_run0 : Option (Grid 12) := box21995_12_gram231_run0Rows.map Grid.ofRows
private theorem box21995_12_gram231_run0_eq : (box21995_12_gram223_right.bind (run row21995Orientation.signs 9 0x75327032b690321073859083805321505310)) = box21995_12_gram231_run0 := by decide +kernel

private theorem box21995_12_gram231_run : box21995_12_gram223_right.bind (run row21995Orientation.signs 9 0x75327032b690321073859083805321505310) = box21995_12_gram231_run0 :=
  box21995_12_gram231_run0_eq

private def box21995_12_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram231_run0 0 0 1 11 (106833044371280) false).map Grid.toRows)
private def box21995_12_gram231_left : Option (Grid 12) := box21995_12_gram231_leftRows.map Grid.ofRows
private theorem box21995_12_gram231_left_eq : splitChild? row21995Orientation.signs box21995_12_gram231_run0 0 0 1 11 (106833044371280) false = box21995_12_gram231_left := by decide +kernel

private def box21995_12_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram231_run0 0 0 1 11 (106833044371280) true).map Grid.toRows)
private def box21995_12_gram231_right : Option (Grid 12) := box21995_12_gram231_rightRows.map Grid.ofRows
private theorem box21995_12_gram231_right_eq : splitChild? row21995Orientation.signs box21995_12_gram231_run0 0 0 1 11 (106833044371280) true = box21995_12_gram231_right := by decide +kernel

private def box21995_12_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram231_left.bind (run row21995Orientation.signs 32 0xa16440b1a6b0b46040b1a091a164a6b0a091a164a6b0a091a164a6b0b460a091a1b5a164a5b3a0b361b2a6b091b0b690a3b8a0b39083a8b2a3b8738598b385b382b3a8b260b2b690b31082b3a0b260b2b351b251b051))).map Grid.toRows)
private def box21995_12_gram232_run0 : Option (Grid 12) := box21995_12_gram232_run0Rows.map Grid.ofRows
private theorem box21995_12_gram232_run0_eq : (box21995_12_gram231_left.bind (run row21995Orientation.signs 32 0xa16440b1a6b0b46040b1a091a164a6b0a091a164a6b0a091a164a6b0b460a091a1b5a164a5b3a0b361b2a6b091b0b690a3b8a0b39083a8b2a3b8738598b385b382b3a8b260b2b690b31082b3a0b260b2b351b251b051)) = box21995_12_gram232_run0 := by decide +kernel

private def box21995_12_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram232_run0.bind (run row21995Orientation.signs 11 0xa16440b1a6b0b46040b1a091a164a6b0a091a164a6b0))).map Grid.toRows)
private def box21995_12_gram232_run32 : Option (Grid 12) := box21995_12_gram232_run32Rows.map Grid.ofRows
private theorem box21995_12_gram232_run32_eq : (box21995_12_gram232_run0.bind (run row21995Orientation.signs 11 0xa16440b1a6b0b46040b1a091a164a6b0a091a164a6b0)) = box21995_12_gram232_run32 := by decide +kernel

private theorem box21995_12_gram232_run : box21995_12_gram231_left.bind (run row21995Orientation.signs 43 0xa16440b1a6b0b46040b1a091a164a6b0a091a164a6b0a091a164a6b0b460a091a1b5a164a5b3a0b361b2a6b091b0b690a3b8a0b39083a8b2a3b8738598b385b382b3a8b260b2b690b31082b3a0b260b2b351b251b051) = box21995_12_gram232_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xa16440b1a6b0b46040b1a091a164a6b0a091a164a6b0a091a164a6b0b460a091a1b5a164a5b3a0b361b2a6b091b0b690a3b8a0b39083a8b2a3b8738598b385b382b3a8b260b2b690b31082b3a0b260b2b351b251b051 box21995_12_gram232_run0_eq (box21995_12_gram232_run32_eq)

private def box21995_12_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram232_run32 0 0 0 5 (195164570093210) false).map Grid.toRows)
private def box21995_12_gram232_left : Option (Grid 12) := box21995_12_gram232_leftRows.map Grid.ofRows
private theorem box21995_12_gram232_left_eq : splitChild? row21995Orientation.signs box21995_12_gram232_run32 0 0 0 5 (195164570093210) false = box21995_12_gram232_left := by decide +kernel

private def box21995_12_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram232_run32 0 0 0 5 (195164570093210) true).map Grid.toRows)
private def box21995_12_gram232_right : Option (Grid 12) := box21995_12_gram232_rightRows.map Grid.ofRows
private theorem box21995_12_gram232_right_eq : splitChild? row21995Orientation.signs box21995_12_gram232_run32 0 0 0 5 (195164570093210) true = box21995_12_gram232_right := by decide +kernel

private def box21995_12_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram232_left.bind (run row21995Orientation.signs 32 0x7031732171ba7385a16485b361b2b76276527642b732753242b1a6b0b4a0b690b4607120b310321074baa087738585b380b390838053a8b265b260b27052b732753240b1a091b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_12_gram233_run0 : Option (Grid 12) := box21995_12_gram233_run0Rows.map Grid.ofRows
private theorem box21995_12_gram233_run0_eq : (box21995_12_gram232_left.bind (run row21995Orientation.signs 32 0x7031732171ba7385a16485b361b2b76276527642b732753242b1a6b0b4a0b690b4607120b310321074baa087738585b380b390838053a8b265b260b27052b732753240b1a091b351b251b051b460325021505310)) = box21995_12_gram233_run0 := by decide +kernel

private def box21995_12_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram233_run0.bind (run row21995Orientation.signs 10 0x7031732171ba7385a16485b361b2b76276527642))).map Grid.toRows)
private def box21995_12_gram233_run32 : Option (Grid 12) := box21995_12_gram233_run32Rows.map Grid.ofRows
private theorem box21995_12_gram233_run32_eq : (box21995_12_gram233_run0.bind (run row21995Orientation.signs 10 0x7031732171ba7385a16485b361b2b76276527642)) = box21995_12_gram233_run32 := by decide +kernel

private theorem box21995_12_gram233_run : box21995_12_gram232_left.bind (run row21995Orientation.signs 42 0x7031732171ba7385a16485b361b2b76276527642b732753242b1a6b0b4a0b690b4607120b310321074baa087738585b380b390838053a8b265b260b27052b732753240b1a091b351b251b051b460325021505310) = box21995_12_gram233_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0x7031732171ba7385a16485b361b2b76276527642b732753242b1a6b0b4a0b690b4607120b310321074baa087738585b380b390838053a8b265b260b27052b732753240b1a091b351b251b051b460325021505310 box21995_12_gram233_run0_eq (box21995_12_gram233_run32_eq)

def box21995_12_gram233 : Tree 12 := .close 42 0x7031732171ba7385a16485b361b2b76276527642b732753242b1a6b0b4a0b690b4607120b310321074baa087738585b380b390838053a8b265b260b27052b732753240b1a091b351b251b051b460325021505310
private theorem box21995_12_gram233_checked : box21995_12_gram233.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram232_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram233_run (by decide +kernel)

private def box21995_12_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram232_right.bind (run row21995Orientation.signs 32 0xb1a771a4a16461b2b762b73274b1a6b0a1b0b4a0b6907120321074baa087738585b380b390838053a8b260b2b7627052b7327532a0b1a091b351b251b05121505310))).map Grid.toRows)
private def box21995_12_gram234_run0 : Option (Grid 12) := box21995_12_gram234_run0Rows.map Grid.ofRows
private theorem box21995_12_gram234_run0_eq : (box21995_12_gram232_right.bind (run row21995Orientation.signs 32 0xb1a771a4a16461b2b762b73274b1a6b0a1b0b4a0b6907120321074baa087738585b380b390838053a8b260b2b7627052b7327532a0b1a091b351b251b05121505310)) = box21995_12_gram234_run0 := by decide +kernel

private def box21995_12_gram234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram234_run0.bind (run row21995Orientation.signs 1 0xb1a7))).map Grid.toRows)
private def box21995_12_gram234_run32 : Option (Grid 12) := box21995_12_gram234_run32Rows.map Grid.ofRows
private theorem box21995_12_gram234_run32_eq : (box21995_12_gram234_run0.bind (run row21995Orientation.signs 1 0xb1a7)) = box21995_12_gram234_run32 := by decide +kernel

private theorem box21995_12_gram234_run : box21995_12_gram232_right.bind (run row21995Orientation.signs 33 0xb1a771a4a16461b2b762b73274b1a6b0a1b0b4a0b6907120321074baa087738585b380b390838053a8b260b2b7627052b7327532a0b1a091b351b251b05121505310) = box21995_12_gram234_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xb1a771a4a16461b2b762b73274b1a6b0a1b0b4a0b6907120321074baa087738585b380b390838053a8b260b2b7627052b7327532a0b1a091b351b251b05121505310 box21995_12_gram234_run0_eq (box21995_12_gram234_run32_eq)

def box21995_12_gram234 : Tree 12 := .close 33 0xb1a771a4a16461b2b762b73274b1a6b0a1b0b4a0b6907120321074baa087738585b380b390838053a8b260b2b7627052b7327532a0b1a091b351b251b05121505310
private theorem box21995_12_gram234_checked : box21995_12_gram234.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram232_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram234_run (by decide +kernel)

def box21995_12_gram232 : Tree 12 := .split 43 0xa16440b1a6b0b46040b1a091a164a6b0a091a164a6b0a091a164a6b0b460a091a1b5a164a5b3a0b361b2a6b091b0b690a3b8a0b39083a8b2a3b8738598b385b382b3a8b260b2b690b31082b3a0b260b2b351b251b051 0 5 (195164570093210) box21995_12_gram233 box21995_12_gram234
private theorem box21995_12_gram232_checked : box21995_12_gram232.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram231_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram232_run box21995_12_gram232_left_eq box21995_12_gram232_right_eq box21995_12_gram233_checked box21995_12_gram234_checked

private def box21995_12_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram231_right.bind (run row21995Orientation.signs 16 0x40b1b460a3b8a8b240b1b690b460738585b382b360b2b690b31060b2b251b051))).map Grid.toRows)
private def box21995_12_gram235_run0 : Option (Grid 12) := box21995_12_gram235_run0Rows.map Grid.ofRows
private theorem box21995_12_gram235_run0_eq : (box21995_12_gram231_right.bind (run row21995Orientation.signs 16 0x40b1b460a3b8a8b240b1b690b460738585b382b360b2b690b31060b2b251b051)) = box21995_12_gram235_run0 := by decide +kernel

private theorem box21995_12_gram235_run : box21995_12_gram231_right.bind (run row21995Orientation.signs 16 0x40b1b460a3b8a8b240b1b690b460738585b382b360b2b690b31060b2b251b051) = box21995_12_gram235_run0 :=
  box21995_12_gram235_run0_eq

private def box21995_12_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram235_run0 0 0 0 5 (195164570093210) false).map Grid.toRows)
private def box21995_12_gram235_left : Option (Grid 12) := box21995_12_gram235_leftRows.map Grid.ofRows
private theorem box21995_12_gram235_left_eq : splitChild? row21995Orientation.signs box21995_12_gram235_run0 0 0 0 5 (195164570093210) false = box21995_12_gram235_left := by decide +kernel

private def box21995_12_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram235_run0 0 0 0 5 (195164570093210) true).map Grid.toRows)
private def box21995_12_gram235_right : Option (Grid 12) := box21995_12_gram235_rightRows.map Grid.ofRows
private theorem box21995_12_gram235_right_eq : splitChild? row21995Orientation.signs box21995_12_gram235_run0 0 0 0 5 (195164570093210) true = box21995_12_gram235_right := by decide +kernel

private def box21995_12_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram235_left.bind (run row21995Orientation.signs 32 0xb1a771a4a194a164b73274b1a1b091b0a690b4609460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b261b2a0b260b27052b732753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_12_gram236_run0 : Option (Grid 12) := box21995_12_gram236_run0Rows.map Grid.ofRows
private theorem box21995_12_gram236_run0_eq : (box21995_12_gram235_left.bind (run row21995Orientation.signs 32 0xb1a771a4a194a164b73274b1a1b091b0a690b4609460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b261b2a0b260b27052b732753240b1b351b251b051b460325021505310)) = box21995_12_gram236_run0 := by decide +kernel

private def box21995_12_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram236_run0.bind (run row21995Orientation.signs 7 0xb1a771a4a194a164b73274b1a1b0))).map Grid.toRows)
private def box21995_12_gram236_run32 : Option (Grid 12) := box21995_12_gram236_run32Rows.map Grid.ofRows
private theorem box21995_12_gram236_run32_eq : (box21995_12_gram236_run0.bind (run row21995Orientation.signs 7 0xb1a771a4a194a164b73274b1a1b0)) = box21995_12_gram236_run32 := by decide +kernel

private theorem box21995_12_gram236_run : box21995_12_gram235_left.bind (run row21995Orientation.signs 39 0xb1a771a4a194a164b73274b1a1b091b0a690b4609460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b261b2a0b260b27052b732753240b1b351b251b051b460325021505310) = box21995_12_gram236_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0xb1a771a4a194a164b73274b1a1b091b0a690b4609460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b261b2a0b260b27052b732753240b1b351b251b051b460325021505310 box21995_12_gram236_run0_eq (box21995_12_gram236_run32_eq)

def box21995_12_gram236 : Tree 12 := .close 39 0xb1a771a4a194a164b73274b1a1b091b0a690b4609460b7207120b310321074baa087a1b57385a5b385b380b390838053a8b261b2a0b260b27052b732753240b1b351b251b051b460325021505310
private theorem box21995_12_gram236_checked : box21995_12_gram236.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram235_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram236_run (by decide +kernel)

private def box21995_12_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram235_right.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164b73274b1a1b091b0a690b490b46094608130b7207120b310321074baa087a1b57385a5b385b380b390838053a8b261b2a0b260b2b73240b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_12_gram237_run0 : Option (Grid 12) := box21995_12_gram237_run0Rows.map Grid.ofRows
private theorem box21995_12_gram237_run0_eq : (box21995_12_gram235_right.bind (run row21995Orientation.signs 32 0xb1a7a18771a4a194a164b73274b1a1b091b0a690b490b46094608130b7207120b310321074baa087a1b57385a5b385b380b390838053a8b261b2a0b260b2b73240b1b351b251b051b46021505310)) = box21995_12_gram237_run0 := by decide +kernel

private def box21995_12_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram237_run0.bind (run row21995Orientation.signs 7 0xb1a7a18771a4a194a164b73274b1))).map Grid.toRows)
private def box21995_12_gram237_run32 : Option (Grid 12) := box21995_12_gram237_run32Rows.map Grid.ofRows
private theorem box21995_12_gram237_run32_eq : (box21995_12_gram237_run0.bind (run row21995Orientation.signs 7 0xb1a7a18771a4a194a164b73274b1)) = box21995_12_gram237_run32 := by decide +kernel

private theorem box21995_12_gram237_run : box21995_12_gram235_right.bind (run row21995Orientation.signs 39 0xb1a7a18771a4a194a164b73274b1a1b091b0a690b490b46094608130b7207120b310321074baa087a1b57385a5b385b380b390838053a8b261b2a0b260b2b73240b1b351b251b051b46021505310) = box21995_12_gram237_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0xb1a7a18771a4a194a164b73274b1a1b091b0a690b490b46094608130b7207120b310321074baa087a1b57385a5b385b380b390838053a8b261b2a0b260b2b73240b1b351b251b051b46021505310 box21995_12_gram237_run0_eq (box21995_12_gram237_run32_eq)

def box21995_12_gram237 : Tree 12 := .close 39 0xb1a7a18771a4a194a164b73274b1a1b091b0a690b490b46094608130b7207120b310321074baa087a1b57385a5b385b380b390838053a8b261b2a0b260b2b73240b1b351b251b051b46021505310
private theorem box21995_12_gram237_checked : box21995_12_gram237.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram235_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram237_run (by decide +kernel)

def box21995_12_gram235 : Tree 12 := .split 16 0x40b1b460a3b8a8b240b1b690b460738585b382b360b2b690b31060b2b251b051 0 5 (195164570093210) box21995_12_gram236 box21995_12_gram237
private theorem box21995_12_gram235_checked : box21995_12_gram235.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram231_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram235_run box21995_12_gram235_left_eq box21995_12_gram235_right_eq box21995_12_gram236_checked box21995_12_gram237_checked

def box21995_12_gram231 : Tree 12 := .split 9 0x75327032b690321073859083805321505310 1 11 (106833044371280) box21995_12_gram232 box21995_12_gram235
private theorem box21995_12_gram231_checked : box21995_12_gram231.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram223_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram231_run box21995_12_gram231_left_eq box21995_12_gram231_right_eq box21995_12_gram232_checked box21995_12_gram235_checked

def box21995_12_gram223 : Tree 12 := .split 3 0x98b3b310b051 0 5 (192479374126124) box21995_12_gram224 box21995_12_gram231
theorem box21995_12_gram223_checked : box21995_12_gram223.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram222_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram223_run box21995_12_gram223_left_eq box21995_12_gram223_right_eq box21995_12_gram224_checked box21995_12_gram231_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
