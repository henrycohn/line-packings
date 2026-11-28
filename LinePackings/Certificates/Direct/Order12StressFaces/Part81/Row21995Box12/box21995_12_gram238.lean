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
private def box21995_12_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram222_right.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_12_gram238_run0 : Option (Grid 12) := box21995_12_gram238_run0Rows.map Grid.ofRows
private theorem box21995_12_gram238_run0_eq : (box21995_12_gram222_right.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_12_gram238_run0 := by decide +kernel

private theorem box21995_12_gram238_run : box21995_12_gram222_right.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_12_gram238_run0 :=
  box21995_12_gram238_run0_eq

private def box21995_12_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram238_run0 0 0 0 5 (192479374126124) false).map Grid.toRows)
private def box21995_12_gram238_left : Option (Grid 12) := box21995_12_gram238_leftRows.map Grid.ofRows
private theorem box21995_12_gram238_left_eq : splitChild? row21995Orientation.signs box21995_12_gram238_run0 0 0 0 5 (192479374126124) false = box21995_12_gram238_left := by decide +kernel

private def box21995_12_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram238_run0 0 0 0 5 (192479374126124) true).map Grid.toRows)
private def box21995_12_gram238_right : Option (Grid 12) := box21995_12_gram238_rightRows.map Grid.ofRows
private theorem box21995_12_gram238_right_eq : splitChild? row21995Orientation.signs box21995_12_gram238_run0 0 0 0 5 (192479374126124) true = box21995_12_gram238_right := by decide +kernel

private def box21995_12_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram238_left.bind (run row21995Orientation.signs 15 0x705275327132738575327032712032107385908380537032325021505310))).map Grid.toRows)
private def box21995_12_gram239_run0 : Option (Grid 12) := box21995_12_gram239_run0Rows.map Grid.ofRows
private theorem box21995_12_gram239_run0_eq : (box21995_12_gram238_left.bind (run row21995Orientation.signs 15 0x705275327132738575327032712032107385908380537032325021505310)) = box21995_12_gram239_run0 := by decide +kernel

private theorem box21995_12_gram239_run : box21995_12_gram238_left.bind (run row21995Orientation.signs 15 0x705275327132738575327032712032107385908380537032325021505310) = box21995_12_gram239_run0 :=
  box21995_12_gram239_run0_eq

private def box21995_12_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram239_run0 0 0 1 11 (112367174225544) false).map Grid.toRows)
private def box21995_12_gram239_left : Option (Grid 12) := box21995_12_gram239_leftRows.map Grid.ofRows
private theorem box21995_12_gram239_left_eq : splitChild? row21995Orientation.signs box21995_12_gram239_run0 0 0 1 11 (112367174225544) false = box21995_12_gram239_left := by decide +kernel

private def box21995_12_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram239_run0 0 0 1 11 (112367174225544) true).map Grid.toRows)
private def box21995_12_gram239_right : Option (Grid 12) := box21995_12_gram239_rightRows.map Grid.ofRows
private theorem box21995_12_gram239_right_eq : splitChild? row21995Orientation.signs box21995_12_gram239_run0 0 0 1 11 (112367174225544) true = box21995_12_gram239_right := by decide +kernel

private def box21995_12_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram239_left.bind (run row21995Orientation.signs 32 0xa16440b1a091a6b0b460a16440b1a091a6b0b460a16440b1a091a6b0b460a16461b240b1a091a6b0b690b460a16461b260b2a6b0b690a087a8b265b260b2b690738585b382b380b360b291b0b690b310a0b2b251b051))).map Grid.toRows)
private def box21995_12_gram240_run0 : Option (Grid 12) := box21995_12_gram240_run0Rows.map Grid.ofRows
private theorem box21995_12_gram240_run0_eq : (box21995_12_gram239_left.bind (run row21995Orientation.signs 32 0xa16440b1a091a6b0b460a16440b1a091a6b0b460a16440b1a091a6b0b460a16461b240b1a091a6b0b690b460a16461b260b2a6b0b690a087a8b265b260b2b690738585b382b380b360b291b0b690b310a0b2b251b051)) = box21995_12_gram240_run0 := by decide +kernel

private def box21995_12_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram240_run0.bind (run row21995Orientation.signs 11 0xa16440b1a091a6b0b460a16440b1a091a6b0b460a164))).map Grid.toRows)
private def box21995_12_gram240_run32 : Option (Grid 12) := box21995_12_gram240_run32Rows.map Grid.ofRows
private theorem box21995_12_gram240_run32_eq : (box21995_12_gram240_run0.bind (run row21995Orientation.signs 11 0xa16440b1a091a6b0b460a16440b1a091a6b0b460a164)) = box21995_12_gram240_run32 := by decide +kernel

private theorem box21995_12_gram240_run : box21995_12_gram239_left.bind (run row21995Orientation.signs 43 0xa16440b1a091a6b0b460a16440b1a091a6b0b460a16440b1a091a6b0b460a16461b240b1a091a6b0b690b460a16461b260b2a6b0b690a087a8b265b260b2b690738585b382b380b360b291b0b690b310a0b2b251b051) = box21995_12_gram240_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0xa16440b1a091a6b0b460a16440b1a091a6b0b460a16440b1a091a6b0b460a16461b240b1a091a6b0b690b460a16461b260b2a6b0b690a087a8b265b260b2b690738585b382b380b360b291b0b690b310a0b2b251b051 box21995_12_gram240_run0_eq (box21995_12_gram240_run32_eq)

private def box21995_12_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram240_run32 0 0 0 5 (189794178159038) false).map Grid.toRows)
private def box21995_12_gram240_left : Option (Grid 12) := box21995_12_gram240_leftRows.map Grid.ofRows
private theorem box21995_12_gram240_left_eq : splitChild? row21995Orientation.signs box21995_12_gram240_run32 0 0 0 5 (189794178159038) false = box21995_12_gram240_left := by decide +kernel

private def box21995_12_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram240_run32 0 0 0 5 (189794178159038) true).map Grid.toRows)
private def box21995_12_gram240_right : Option (Grid 12) := box21995_12_gram240_rightRows.map Grid.ofRows
private theorem box21995_12_gram240_right_eq : splitChild? row21995Orientation.signs box21995_12_gram240_run32 0 0 0 5 (189794178159038) true = box21995_12_gram240_right := by decide +kernel

private def box21995_12_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram240_left.bind (run row21995Orientation.signs 32 0xb1a7a1977194a16461b297819471b7419741a6b091b0b4a0b690b4609460b720712074ba71ba97b8a087a16480b390838053a8b261b260b27052b7327532a091b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram241_run0 : Option (Grid 12) := box21995_12_gram241_run0Rows.map Grid.ofRows
private theorem box21995_12_gram241_run0_eq : (box21995_12_gram240_left.bind (run row21995Orientation.signs 32 0xb1a7a1977194a16461b297819471b7419741a6b091b0b4a0b690b4609460b720712074ba71ba97b8a087a16480b390838053a8b261b260b27052b7327532a091b351b251b051325021505310)) = box21995_12_gram241_run0 := by decide +kernel

private def box21995_12_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram241_run0.bind (run row21995Orientation.signs 6 0xb1a7a1977194a16461b29781))).map Grid.toRows)
private def box21995_12_gram241_run32 : Option (Grid 12) := box21995_12_gram241_run32Rows.map Grid.ofRows
private theorem box21995_12_gram241_run32_eq : (box21995_12_gram241_run0.bind (run row21995Orientation.signs 6 0xb1a7a1977194a16461b29781)) = box21995_12_gram241_run32 := by decide +kernel

private theorem box21995_12_gram241_run : box21995_12_gram240_left.bind (run row21995Orientation.signs 38 0xb1a7a1977194a16461b297819471b7419741a6b091b0b4a0b690b4609460b720712074ba71ba97b8a087a16480b390838053a8b261b260b27052b7327532a091b351b251b051325021505310) = box21995_12_gram241_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xb1a7a1977194a16461b297819471b7419741a6b091b0b4a0b690b4609460b720712074ba71ba97b8a087a16480b390838053a8b261b260b27052b7327532a091b351b251b051325021505310 box21995_12_gram241_run0_eq (box21995_12_gram241_run32_eq)

def box21995_12_gram241 : Tree 12 := .close 38 0xb1a7a1977194a16461b297819471b7419741a6b091b0b4a0b690b4609460b720712074ba71ba97b8a087a16480b390838053a8b261b260b27052b7327532a091b351b251b051325021505310
private theorem box21995_12_gram241_checked : box21995_12_gram241.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram240_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram241_run (by decide +kernel)

private def box21995_12_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram240_right.bind (run row21995Orientation.signs 32 0xb1a7a1977194a16461b2b7627652b7327532978194719741a6b091b0b690946081307120b310321074ba71ba97b8a0877385a16498b385b380b3908381538053a8b265b261b260b2b76276527052b732753240b1a091b351b251b051a6b0b460325021505310))).map Grid.toRows)
private def box21995_12_gram242_run0 : Option (Grid 12) := box21995_12_gram242_run0Rows.map Grid.ofRows
private theorem box21995_12_gram242_run0_eq : (box21995_12_gram240_right.bind (run row21995Orientation.signs 32 0xb1a7a1977194a16461b2b7627652b7327532978194719741a6b091b0b690946081307120b310321074ba71ba97b8a0877385a16498b385b380b3908381538053a8b265b261b260b2b76276527052b732753240b1a091b351b251b051a6b0b460325021505310)) = box21995_12_gram242_run0 := by decide +kernel

private def box21995_12_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram242_run0.bind (run row21995Orientation.signs 19 0xb1a7a1977194a16461b2b7627652b7327532978194719741a6b091b0b690946081307120b310))).map Grid.toRows)
private def box21995_12_gram242_run32 : Option (Grid 12) := box21995_12_gram242_run32Rows.map Grid.ofRows
private theorem box21995_12_gram242_run32_eq : (box21995_12_gram242_run0.bind (run row21995Orientation.signs 19 0xb1a7a1977194a16461b2b7627652b7327532978194719741a6b091b0b690946081307120b310)) = box21995_12_gram242_run32 := by decide +kernel

private theorem box21995_12_gram242_run : box21995_12_gram240_right.bind (run row21995Orientation.signs 51 0xb1a7a1977194a16461b2b7627652b7327532978194719741a6b091b0b690946081307120b310321074ba71ba97b8a0877385a16498b385b380b3908381538053a8b265b261b260b2b76276527052b732753240b1a091b351b251b051a6b0b460325021505310) = box21995_12_gram242_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0xb1a7a1977194a16461b2b7627652b7327532978194719741a6b091b0b690946081307120b310321074ba71ba97b8a0877385a16498b385b380b3908381538053a8b265b261b260b2b76276527052b732753240b1a091b351b251b051a6b0b460325021505310 box21995_12_gram242_run0_eq (box21995_12_gram242_run32_eq)

def box21995_12_gram242 : Tree 12 := .close 51 0xb1a7a1977194a16461b2b7627652b7327532978194719741a6b091b0b690946081307120b310321074ba71ba97b8a0877385a16498b385b380b3908381538053a8b265b261b260b2b76276527052b732753240b1a091b351b251b051a6b0b460325021505310
private theorem box21995_12_gram242_checked : box21995_12_gram242.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram240_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram242_run (by decide +kernel)

def box21995_12_gram240 : Tree 12 := .split 43 0xa16440b1a091a6b0b460a16440b1a091a6b0b460a16440b1a091a6b0b460a16461b240b1a091a6b0b690b460a16461b260b2a6b0b690a087a8b265b260b2b690738585b382b380b360b291b0b690b310a0b2b251b051 0 5 (189794178159038) box21995_12_gram241 box21995_12_gram242
private theorem box21995_12_gram240_checked : box21995_12_gram240.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram239_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram240_run box21995_12_gram240_left_eq box21995_12_gram240_right_eq box21995_12_gram241_checked box21995_12_gram242_checked

private def box21995_12_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram239_right.bind (run row21995Orientation.signs 32 0x719440b1a091b460946074baa16440b1a6b0b46040b1a091b460a16440b1a6b0b46061b260b240b1a091b690b460a16461b260b240b1a6b0b690b46097b8a087a8b260b2b732b690738598b385b382b380b360b291b0b690b720b310a0b2b251b051))).map Grid.toRows)
private def box21995_12_gram243_run0 : Option (Grid 12) := box21995_12_gram243_run0Rows.map Grid.ofRows
private theorem box21995_12_gram243_run0_eq : (box21995_12_gram239_right.bind (run row21995Orientation.signs 32 0x719440b1a091b460946074baa16440b1a6b0b46040b1a091b460a16440b1a6b0b46061b260b240b1a091b690b460a16461b260b240b1a6b0b690b46097b8a087a8b260b2b732b690738598b385b382b380b360b291b0b690b720b310a0b2b251b051)) = box21995_12_gram243_run0 := by decide +kernel

private def box21995_12_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram243_run0.bind (run row21995Orientation.signs 17 0x719440b1a091b460946074baa16440b1a6b0b46040b1a091b460a16440b1a6b0b460))).map Grid.toRows)
private def box21995_12_gram243_run32 : Option (Grid 12) := box21995_12_gram243_run32Rows.map Grid.ofRows
private theorem box21995_12_gram243_run32_eq : (box21995_12_gram243_run0.bind (run row21995Orientation.signs 17 0x719440b1a091b460946074baa16440b1a6b0b46040b1a091b460a16440b1a6b0b460)) = box21995_12_gram243_run32 := by decide +kernel

private theorem box21995_12_gram243_run : box21995_12_gram239_right.bind (run row21995Orientation.signs 49 0x719440b1a091b460946074baa16440b1a6b0b46040b1a091b460a16440b1a6b0b46061b260b240b1a091b690b460a16461b260b240b1a6b0b690b46097b8a087a8b260b2b732b690738598b385b382b380b360b291b0b690b720b310a0b2b251b051) = box21995_12_gram243_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0x719440b1a091b460946074baa16440b1a6b0b46040b1a091b460a16440b1a6b0b46061b260b240b1a091b690b460a16461b260b240b1a6b0b690b46097b8a087a8b260b2b732b690738598b385b382b380b360b291b0b690b720b310a0b2b251b051 box21995_12_gram243_run0_eq (box21995_12_gram243_run32_eq)

private def box21995_12_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram243_run32 0 0 0 5 (189794178159038) false).map Grid.toRows)
private def box21995_12_gram243_left : Option (Grid 12) := box21995_12_gram243_leftRows.map Grid.ofRows
private theorem box21995_12_gram243_left_eq : splitChild? row21995Orientation.signs box21995_12_gram243_run32 0 0 0 5 (189794178159038) false = box21995_12_gram243_left := by decide +kernel

private def box21995_12_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram243_run32 0 0 0 5 (189794178159038) true).map Grid.toRows)
private def box21995_12_gram243_right : Option (Grid 12) := box21995_12_gram243_rightRows.map Grid.ofRows
private theorem box21995_12_gram243_right_eq : splitChild? row21995Orientation.signs box21995_12_gram243_run32 0 0 0 5 (189794178159038) true = box21995_12_gram243_right := by decide +kernel

private def box21995_12_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram243_left.bind (run row21995Orientation.signs 32 0xb17571b4b7a4b462753274b142b1b471b741b690b460b720712074ba71ba7385a16485b39083805361b260b2b7327491b351b251b051a6b0b460325021505310))).map Grid.toRows)
private def box21995_12_gram244_run0 : Option (Grid 12) := box21995_12_gram244_run0Rows.map Grid.ofRows
private theorem box21995_12_gram244_run0_eq : (box21995_12_gram243_left.bind (run row21995Orientation.signs 32 0xb17571b4b7a4b462753274b142b1b471b741b690b460b720712074ba71ba7385a16485b39083805361b260b2b7327491b351b251b051a6b0b460325021505310)) = box21995_12_gram244_run0 := by decide +kernel

private theorem box21995_12_gram244_run : box21995_12_gram243_left.bind (run row21995Orientation.signs 32 0xb17571b4b7a4b462753274b142b1b471b741b690b460b720712074ba71ba7385a16485b39083805361b260b2b7327491b351b251b051a6b0b460325021505310) = box21995_12_gram244_run0 :=
  box21995_12_gram244_run0_eq

def box21995_12_gram244 : Tree 12 := .close 32 0xb17571b4b7a4b462753274b142b1b471b741b690b460b720712074ba71ba7385a16485b39083805361b260b2b7327491b351b251b051a6b0b460325021505310
private theorem box21995_12_gram244_checked : box21995_12_gram244.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram243_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram244_run (by decide +kernel)

private def box21995_12_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram243_right.bind (run row21995Orientation.signs 32 0x40b6b475b7a4b462753274b154b142b140b1b471b741b4a0b690b460b720712074ba71baa0877385a16485b380b390838053a8b261b260b27052b732753240b17491b351b251b051a6b0325021505310))).map Grid.toRows)
private def box21995_12_gram245_run0 : Option (Grid 12) := box21995_12_gram245_run0Rows.map Grid.ofRows
private theorem box21995_12_gram245_run0_eq : (box21995_12_gram243_right.bind (run row21995Orientation.signs 32 0x40b6b475b7a4b462753274b154b142b140b1b471b741b4a0b690b460b720712074ba71baa0877385a16485b380b390838053a8b261b260b27052b732753240b17491b351b251b051a6b0325021505310)) = box21995_12_gram245_run0 := by decide +kernel

private def box21995_12_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram245_run0.bind (run row21995Orientation.signs 8 0x40b6b475b7a4b462753274b154b142b1))).map Grid.toRows)
private def box21995_12_gram245_run32 : Option (Grid 12) := box21995_12_gram245_run32Rows.map Grid.ofRows
private theorem box21995_12_gram245_run32_eq : (box21995_12_gram245_run0.bind (run row21995Orientation.signs 8 0x40b6b475b7a4b462753274b154b142b1)) = box21995_12_gram245_run32 := by decide +kernel

private theorem box21995_12_gram245_run : box21995_12_gram243_right.bind (run row21995Orientation.signs 40 0x40b6b475b7a4b462753274b154b142b140b1b471b741b4a0b690b460b720712074ba71baa0877385a16485b380b390838053a8b261b260b27052b732753240b17491b351b251b051a6b0325021505310) = box21995_12_gram245_run32 :=
  run_from_eq row21995Orientation.signs 32 8 0x40b6b475b7a4b462753274b154b142b140b1b471b741b4a0b690b460b720712074ba71baa0877385a16485b380b390838053a8b261b260b27052b732753240b17491b351b251b051a6b0325021505310 box21995_12_gram245_run0_eq (box21995_12_gram245_run32_eq)

def box21995_12_gram245 : Tree 12 := .close 40 0x40b6b475b7a4b462753274b154b142b140b1b471b741b4a0b690b460b720712074ba71baa0877385a16485b380b390838053a8b261b260b27052b732753240b17491b351b251b051a6b0325021505310
private theorem box21995_12_gram245_checked : box21995_12_gram245.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram243_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram245_run (by decide +kernel)

def box21995_12_gram243 : Tree 12 := .split 49 0x719440b1a091b460946074baa16440b1a6b0b46040b1a091b460a16440b1a6b0b46061b260b240b1a091b690b460a16461b260b240b1a6b0b690b46097b8a087a8b260b2b732b690738598b385b382b380b360b291b0b690b720b310a0b2b251b051 0 5 (189794178159038) box21995_12_gram244 box21995_12_gram245
private theorem box21995_12_gram243_checked : box21995_12_gram243.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram239_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram243_run box21995_12_gram243_left_eq box21995_12_gram243_right_eq box21995_12_gram244_checked box21995_12_gram245_checked

def box21995_12_gram239 : Tree 12 := .split 15 0x705275327132738575327032712032107385908380537032325021505310 1 11 (112367174225544) box21995_12_gram240 box21995_12_gram243
private theorem box21995_12_gram239_checked : box21995_12_gram239.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram238_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram239_run box21995_12_gram239_left_eq box21995_12_gram239_right_eq box21995_12_gram240_checked box21995_12_gram243_checked

private def box21995_12_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram238_right.bind (run row21995Orientation.signs 16 0x70527532b6907385753271327032712032107385908380537032325021505310))).map Grid.toRows)
private def box21995_12_gram246_run0 : Option (Grid 12) := box21995_12_gram246_run0Rows.map Grid.ofRows
private theorem box21995_12_gram246_run0_eq : (box21995_12_gram238_right.bind (run row21995Orientation.signs 16 0x70527532b6907385753271327032712032107385908380537032325021505310)) = box21995_12_gram246_run0 := by decide +kernel

private theorem box21995_12_gram246_run : box21995_12_gram238_right.bind (run row21995Orientation.signs 16 0x70527532b6907385753271327032712032107385908380537032325021505310) = box21995_12_gram246_run0 :=
  box21995_12_gram246_run0_eq

private def box21995_12_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram246_run0 0 0 1 11 (112367174225544) false).map Grid.toRows)
private def box21995_12_gram246_left : Option (Grid 12) := box21995_12_gram246_leftRows.map Grid.ofRows
private theorem box21995_12_gram246_left_eq : splitChild? row21995Orientation.signs box21995_12_gram246_run0 0 0 1 11 (112367174225544) false = box21995_12_gram246_left := by decide +kernel

private def box21995_12_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram246_run0 0 0 1 11 (112367174225544) true).map Grid.toRows)
private def box21995_12_gram246_right : Option (Grid 12) := box21995_12_gram246_rightRows.map Grid.ofRows
private theorem box21995_12_gram246_right_eq : splitChild? row21995Orientation.signs box21995_12_gram246_run0 0 0 1 11 (112367174225544) true = box21995_12_gram246_right := by decide +kernel

private def box21995_12_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram246_left.bind (run row21995Orientation.signs 16 0x40b1b690b460a3b8a8b260b240b1b460738585b382b3b690b31060b2b251b051))).map Grid.toRows)
private def box21995_12_gram247_run0 : Option (Grid 12) := box21995_12_gram247_run0Rows.map Grid.ofRows
private theorem box21995_12_gram247_run0_eq : (box21995_12_gram246_left.bind (run row21995Orientation.signs 16 0x40b1b690b460a3b8a8b260b240b1b460738585b382b3b690b31060b2b251b051)) = box21995_12_gram247_run0 := by decide +kernel

private theorem box21995_12_gram247_run : box21995_12_gram246_left.bind (run row21995Orientation.signs 16 0x40b1b690b460a3b8a8b260b240b1b460738585b382b3b690b31060b2b251b051) = box21995_12_gram247_run0 :=
  box21995_12_gram247_run0_eq

private def box21995_12_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram247_run0 0 0 0 5 (195164570093210) false).map Grid.toRows)
private def box21995_12_gram247_left : Option (Grid 12) := box21995_12_gram247_leftRows.map Grid.ofRows
private theorem box21995_12_gram247_left_eq : splitChild? row21995Orientation.signs box21995_12_gram247_run0 0 0 0 5 (195164570093210) false = box21995_12_gram247_left := by decide +kernel

private def box21995_12_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram247_run0 0 0 0 5 (195164570093210) true).map Grid.toRows)
private def box21995_12_gram247_right : Option (Grid 12) := box21995_12_gram247_rightRows.map Grid.ofRows
private theorem box21995_12_gram247_right_eq : splitChild? row21995Orientation.signs box21995_12_gram247_run0 0 0 0 5 (195164570093210) true = box21995_12_gram247_right := by decide +kernel

private def box21995_12_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram247_left.bind (run row21995Orientation.signs 32 0xb1a7a197a1947194a164b7419741a6b091b061b0b4a0b4909460b720712074ba97b8a08798b380b390838053a8b2a0b260b2b762b732713240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_12_gram248_run0 : Option (Grid 12) := box21995_12_gram248_run0Rows.map Grid.ofRows
private theorem box21995_12_gram248_run0_eq : (box21995_12_gram247_left.bind (run row21995Orientation.signs 32 0xb1a7a197a1947194a164b7419741a6b091b061b0b4a0b4909460b720712074ba97b8a08798b380b390838053a8b2a0b260b2b762b732713240b1b351b251b051b460325021505310)) = box21995_12_gram248_run0 := by decide +kernel

private def box21995_12_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram248_run0.bind (run row21995Orientation.signs 4 0xb1a7a197a1947194))).map Grid.toRows)
private def box21995_12_gram248_run32 : Option (Grid 12) := box21995_12_gram248_run32Rows.map Grid.ofRows
private theorem box21995_12_gram248_run32_eq : (box21995_12_gram248_run0.bind (run row21995Orientation.signs 4 0xb1a7a197a1947194)) = box21995_12_gram248_run32 := by decide +kernel

private theorem box21995_12_gram248_run : box21995_12_gram247_left.bind (run row21995Orientation.signs 36 0xb1a7a197a1947194a164b7419741a6b091b061b0b4a0b4909460b720712074ba97b8a08798b380b390838053a8b2a0b260b2b762b732713240b1b351b251b051b460325021505310) = box21995_12_gram248_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xb1a7a197a1947194a164b7419741a6b091b061b0b4a0b4909460b720712074ba97b8a08798b380b390838053a8b2a0b260b2b762b732713240b1b351b251b051b460325021505310 box21995_12_gram248_run0_eq (box21995_12_gram248_run32_eq)

def box21995_12_gram248 : Tree 12 := .close 36 0xb1a7a197a1947194a164b7419741a6b091b061b0b4a0b4909460b720712074ba97b8a08798b380b390838053a8b2a0b260b2b762b732713240b1b351b251b051b460325021505310
private theorem box21995_12_gram248_checked : box21995_12_gram248.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram247_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram248_run (by decide +kernel)

private def box21995_12_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram247_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a471a4a194a1648153a13274b191b061b0b4a0a690b4909460b7207120321074baa3b8a08785b3a2b380b390838053a8b2a3b2a0b260b27052b732753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_12_gram249_run0 : Option (Grid 12) := box21995_12_gram249_run0Rows.map Grid.ofRows
private theorem box21995_12_gram249_run0_eq : (box21995_12_gram247_right.bind (run row21995Orientation.signs 32 0xb1a7a187b7a471a4a194a1648153a13274b191b061b0b4a0a690b4909460b7207120321074baa3b8a08785b3a2b380b390838053a8b2a3b2a0b260b27052b732753240b1b351b251b051b460325021505310)) = box21995_12_gram249_run0 := by decide +kernel

private def box21995_12_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram249_run0.bind (run row21995Orientation.signs 9 0xb1a7a187b7a471a4a194a1648153a13274b1))).map Grid.toRows)
private def box21995_12_gram249_run32 : Option (Grid 12) := box21995_12_gram249_run32Rows.map Grid.ofRows
private theorem box21995_12_gram249_run32_eq : (box21995_12_gram249_run0.bind (run row21995Orientation.signs 9 0xb1a7a187b7a471a4a194a1648153a13274b1)) = box21995_12_gram249_run32 := by decide +kernel

private theorem box21995_12_gram249_run : box21995_12_gram247_right.bind (run row21995Orientation.signs 41 0xb1a7a187b7a471a4a194a1648153a13274b191b061b0b4a0a690b4909460b7207120321074baa3b8a08785b3a2b380b390838053a8b2a3b2a0b260b27052b732753240b1b351b251b051b460325021505310) = box21995_12_gram249_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xb1a7a187b7a471a4a194a1648153a13274b191b061b0b4a0a690b4909460b7207120321074baa3b8a08785b3a2b380b390838053a8b2a3b2a0b260b27052b732753240b1b351b251b051b460325021505310 box21995_12_gram249_run0_eq (box21995_12_gram249_run32_eq)

def box21995_12_gram249 : Tree 12 := .close 41 0xb1a7a187b7a471a4a194a1648153a13274b191b061b0b4a0a690b4909460b7207120321074baa3b8a08785b3a2b380b390838053a8b2a3b2a0b260b27052b732753240b1b351b251b051b460325021505310
private theorem box21995_12_gram249_checked : box21995_12_gram249.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram247_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram249_run (by decide +kernel)

def box21995_12_gram247 : Tree 12 := .split 16 0x40b1b690b460a3b8a8b260b240b1b460738585b382b3b690b31060b2b251b051 0 5 (195164570093210) box21995_12_gram248 box21995_12_gram249
private theorem box21995_12_gram247_checked : box21995_12_gram247.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram246_left = true :=
  Tree.checkToFrom_split_eq box21995_12_gram247_run box21995_12_gram247_left_eq box21995_12_gram247_right_eq box21995_12_gram248_checked box21995_12_gram249_checked

private def box21995_12_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram246_right.bind (run row21995Orientation.signs 32 0x74ba719440b19781b460946074ba719440b19781b460946074ba719440b19781b46074ba719440b19781b460946074ba719440b19781b690b460946074ba719460b240b1b690b460946074ba60b240b1b690b46060b240b1b46040b1b690b46097b8815360b2b73240b1b690b460738598b385b382b360b291b0b690b720b31060b2b251b051))).map Grid.toRows)
private def box21995_12_gram250_run0 : Option (Grid 12) := box21995_12_gram250_run0Rows.map Grid.ofRows
private theorem box21995_12_gram250_run0_eq : (box21995_12_gram246_right.bind (run row21995Orientation.signs 32 0x74ba719440b19781b460946074ba719440b19781b460946074ba719440b19781b46074ba719440b19781b460946074ba719440b19781b690b460946074ba719460b240b1b690b460946074ba60b240b1b690b46060b240b1b46040b1b690b46097b8815360b2b73240b1b690b460738598b385b382b360b291b0b690b720b31060b2b251b051)) = box21995_12_gram250_run0 := by decide +kernel

private def box21995_12_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram250_run0.bind (run row21995Orientation.signs 32 0x74ba719440b19781b460946074ba719440b19781b460946074ba719440b19781b46074ba719440b19781b460946074ba719440b19781b690b460946074ba719460b240b1b690))).map Grid.toRows)
private def box21995_12_gram250_run32 : Option (Grid 12) := box21995_12_gram250_run32Rows.map Grid.ofRows
private theorem box21995_12_gram250_run32_eq : (box21995_12_gram250_run0.bind (run row21995Orientation.signs 32 0x74ba719440b19781b460946074ba719440b19781b460946074ba719440b19781b46074ba719440b19781b460946074ba719440b19781b690b460946074ba719460b240b1b690)) = box21995_12_gram250_run32 := by decide +kernel

private def box21995_12_gram250_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram250_run32.bind (run row21995Orientation.signs 3 0x74ba719440b1))).map Grid.toRows)
private def box21995_12_gram250_run64 : Option (Grid 12) := box21995_12_gram250_run64Rows.map Grid.ofRows
private theorem box21995_12_gram250_run64_eq : (box21995_12_gram250_run32.bind (run row21995Orientation.signs 3 0x74ba719440b1)) = box21995_12_gram250_run64 := by decide +kernel

private theorem box21995_12_gram250_run : box21995_12_gram246_right.bind (run row21995Orientation.signs 67 0x74ba719440b19781b460946074ba719440b19781b460946074ba719440b19781b46074ba719440b19781b460946074ba719440b19781b690b460946074ba719460b240b1b690b460946074ba60b240b1b690b46060b240b1b46040b1b690b46097b8815360b2b73240b1b690b460738598b385b382b360b291b0b690b720b31060b2b251b051) = box21995_12_gram250_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0x74ba719440b19781b460946074ba719440b19781b460946074ba719440b19781b46074ba719440b19781b460946074ba719440b19781b690b460946074ba719460b240b1b690b460946074ba60b240b1b690b46060b240b1b46040b1b690b46097b8815360b2b73240b1b690b460738598b385b382b360b291b0b690b720b31060b2b251b051 box21995_12_gram250_run0_eq (run_from_eq row21995Orientation.signs 32 3 0x74ba719440b19781b460946074ba719440b19781b460946074ba719440b19781b46074ba719440b19781b460946074ba719440b19781b690b460946074ba719460b240b1b690 box21995_12_gram250_run32_eq (box21995_12_gram250_run64_eq))

private def box21995_12_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram250_run64 0 0 0 5 (195164570093210) false).map Grid.toRows)
private def box21995_12_gram250_left : Option (Grid 12) := box21995_12_gram250_leftRows.map Grid.ofRows
private theorem box21995_12_gram250_left_eq : splitChild? row21995Orientation.signs box21995_12_gram250_run64 0 0 0 5 (195164570093210) false = box21995_12_gram250_left := by decide +kernel

private def box21995_12_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram250_run64 0 0 0 5 (195164570093210) true).map Grid.toRows)
private def box21995_12_gram250_right : Option (Grid 12) := box21995_12_gram250_rightRows.map Grid.ofRows
private theorem box21995_12_gram250_right_eq : splitChild? row21995Orientation.signs box21995_12_gram250_run64 0 0 0 5 (195164570093210) true = box21995_12_gram250_right := by decide +kernel

private def box21995_12_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram250_left.bind (run row21995Orientation.signs 32 0xb0a6a096a076907676b5b67570b4b7a497a4a094a674908365b260b265727562b46276527642753274b142b140b1b4719471b7419741a6b091b0b4a0b690b4609460b7207120321074ba97b8a0877385719498b385b380b390838053a8b265b2a0b260b27052b732753274919781b351b251b051b4609460325021505310))).map Grid.toRows)
private def box21995_12_gram251_run0 : Option (Grid 12) := box21995_12_gram251_run0Rows.map Grid.ofRows
private theorem box21995_12_gram251_run0_eq : (box21995_12_gram250_left.bind (run row21995Orientation.signs 32 0xb0a6a096a076907676b5b67570b4b7a497a4a094a674908365b260b265727562b46276527642753274b142b140b1b4719471b7419741a6b091b0b4a0b690b4609460b7207120321074ba97b8a0877385719498b385b380b390838053a8b265b2a0b260b27052b732753274919781b351b251b051b4609460325021505310)) = box21995_12_gram251_run0 := by decide +kernel

private def box21995_12_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram251_run0.bind (run row21995Orientation.signs 31 0xb0a6a096a076907676b5b67570b4b7a497a4a094a674908365b260b265727562b46276527642753274b142b140b1b4719471b7419741a6b091b0b4a0b690))).map Grid.toRows)
private def box21995_12_gram251_run32 : Option (Grid 12) := box21995_12_gram251_run32Rows.map Grid.ofRows
private theorem box21995_12_gram251_run32_eq : (box21995_12_gram251_run0.bind (run row21995Orientation.signs 31 0xb0a6a096a076907676b5b67570b4b7a497a4a094a674908365b260b265727562b46276527642753274b142b140b1b4719471b7419741a6b091b0b4a0b690)) = box21995_12_gram251_run32 := by decide +kernel

private theorem box21995_12_gram251_run : box21995_12_gram250_left.bind (run row21995Orientation.signs 63 0xb0a6a096a076907676b5b67570b4b7a497a4a094a674908365b260b265727562b46276527642753274b142b140b1b4719471b7419741a6b091b0b4a0b690b4609460b7207120321074ba97b8a0877385719498b385b380b390838053a8b265b2a0b260b27052b732753274919781b351b251b051b4609460325021505310) = box21995_12_gram251_run32 :=
  run_from_eq row21995Orientation.signs 32 31 0xb0a6a096a076907676b5b67570b4b7a497a4a094a674908365b260b265727562b46276527642753274b142b140b1b4719471b7419741a6b091b0b4a0b690b4609460b7207120321074ba97b8a0877385719498b385b380b390838053a8b265b2a0b260b27052b732753274919781b351b251b051b4609460325021505310 box21995_12_gram251_run0_eq (box21995_12_gram251_run32_eq)

def box21995_12_gram251 : Tree 12 := .close 63 0xb0a6a096a076907676b5b67570b4b7a497a4a094a674908365b260b265727562b46276527642753274b142b140b1b4719471b7419741a6b091b0b4a0b690b4609460b7207120321074ba97b8a0877385719498b385b380b390838053a8b265b2a0b260b27052b732753274919781b351b251b051b4609460325021505310
private theorem box21995_12_gram251_checked : box21995_12_gram251.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram250_left = true :=
  Tree.checkToFrom_close_eq box21995_12_gram251_run (by decide +kernel)

private def box21995_12_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram250_right.bind (run row21995Orientation.signs 30 0xa19797a4a19471949174a1647491978194719741a6b091b061b09460712074ba97b8a087908381538053a8b260b2b732b351b251b051325021505310))).map Grid.toRows)
private def box21995_12_gram252_run0 : Option (Grid 12) := box21995_12_gram252_run0Rows.map Grid.ofRows
private theorem box21995_12_gram252_run0_eq : (box21995_12_gram250_right.bind (run row21995Orientation.signs 30 0xa19797a4a19471949174a1647491978194719741a6b091b061b09460712074ba97b8a087908381538053a8b260b2b732b351b251b051325021505310)) = box21995_12_gram252_run0 := by decide +kernel

private theorem box21995_12_gram252_run : box21995_12_gram250_right.bind (run row21995Orientation.signs 30 0xa19797a4a19471949174a1647491978194719741a6b091b061b09460712074ba97b8a087908381538053a8b260b2b732b351b251b051325021505310) = box21995_12_gram252_run0 :=
  box21995_12_gram252_run0_eq

def box21995_12_gram252 : Tree 12 := .close 30 0xa19797a4a19471949174a1647491978194719741a6b091b061b09460712074ba97b8a087908381538053a8b260b2b732b351b251b051325021505310
private theorem box21995_12_gram252_checked : box21995_12_gram252.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram250_right = true :=
  Tree.checkToFrom_close_eq box21995_12_gram252_run (by decide +kernel)

def box21995_12_gram250 : Tree 12 := .split 67 0x74ba719440b19781b460946074ba719440b19781b460946074ba719440b19781b46074ba719440b19781b460946074ba719440b19781b690b460946074ba719460b240b1b690b460946074ba60b240b1b690b46060b240b1b46040b1b690b46097b8815360b2b73240b1b690b460738598b385b382b360b291b0b690b720b31060b2b251b051 0 5 (195164570093210) box21995_12_gram251 box21995_12_gram252
private theorem box21995_12_gram250_checked : box21995_12_gram250.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram246_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram250_run box21995_12_gram250_left_eq box21995_12_gram250_right_eq box21995_12_gram251_checked box21995_12_gram252_checked

def box21995_12_gram246 : Tree 12 := .split 16 0x70527532b6907385753271327032712032107385908380537032325021505310 1 11 (112367174225544) box21995_12_gram247 box21995_12_gram250
private theorem box21995_12_gram246_checked : box21995_12_gram246.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram238_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram246_run box21995_12_gram246_left_eq box21995_12_gram246_right_eq box21995_12_gram247_checked box21995_12_gram250_checked

def box21995_12_gram238 : Tree 12 := .split 3 0x98b3b310b051 0 5 (192479374126124) box21995_12_gram239 box21995_12_gram246
theorem box21995_12_gram238_checked : box21995_12_gram238.checkToFrom row21995Orientation.signs (fun _ => false) box21995_12_gram222_right = true :=
  Tree.checkToFrom_split_eq box21995_12_gram238_run box21995_12_gram238_left_eq box21995_12_gram238_right_eq box21995_12_gram239_checked box21995_12_gram246_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
