module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box13.Bounds

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_13_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram392_left.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_13_gram393_run0 : Option (Grid 12) := box21995_13_gram393_run0Rows.map Grid.ofRows
private theorem box21995_13_gram393_run0_eq : (box21995_13_gram392_left.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_13_gram393_run0 := by decide +kernel

private theorem box21995_13_gram393_run : box21995_13_gram392_left.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_13_gram393_run0 :=
  box21995_13_gram393_run0_eq

private def box21995_13_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram393_run0 0 0 0 5 (192848810022344) false).map Grid.toRows)
private def box21995_13_gram393_left : Option (Grid 12) := box21995_13_gram393_leftRows.map Grid.ofRows
private theorem box21995_13_gram393_left_eq : splitChild? row21995Orientation.signs box21995_13_gram393_run0 0 0 0 5 (192848810022344) false = box21995_13_gram393_left := by decide +kernel

private def box21995_13_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram393_run0 0 0 0 5 (192848810022344) true).map Grid.toRows)
private def box21995_13_gram393_right : Option (Grid 12) := box21995_13_gram393_rightRows.map Grid.ofRows
private theorem box21995_13_gram393_right_eq : splitChild? row21995Orientation.signs box21995_13_gram393_run0 0 0 0 5 (192848810022344) true = box21995_13_gram393_right := by decide +kernel

private def box21995_13_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram393_left.bind (run row21995Orientation.signs 5 0x80537032325021505310))).map Grid.toRows)
private def box21995_13_gram394_run0 : Option (Grid 12) := box21995_13_gram394_run0Rows.map Grid.ofRows
private theorem box21995_13_gram394_run0_eq : (box21995_13_gram393_left.bind (run row21995Orientation.signs 5 0x80537032325021505310)) = box21995_13_gram394_run0 := by decide +kernel

private theorem box21995_13_gram394_run : box21995_13_gram393_left.bind (run row21995Orientation.signs 5 0x80537032325021505310) = box21995_13_gram394_run0 :=
  box21995_13_gram394_run0_eq

private def box21995_13_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram394_run0 0 0 1 11 (117945430268443) false).map Grid.toRows)
private def box21995_13_gram394_left : Option (Grid 12) := box21995_13_gram394_leftRows.map Grid.ofRows
private theorem box21995_13_gram394_left_eq : splitChild? row21995Orientation.signs box21995_13_gram394_run0 0 0 1 11 (117945430268443) false = box21995_13_gram394_left := by decide +kernel

private def box21995_13_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram394_run0 0 0 1 11 (117945430268443) true).map Grid.toRows)
private def box21995_13_gram394_right : Option (Grid 12) := box21995_13_gram394_rightRows.map Grid.ofRows
private theorem box21995_13_gram394_right_eq : splitChild? row21995Orientation.signs box21995_13_gram394_run0 0 0 1 11 (117945430268443) true = box21995_13_gram394_right := by decide +kernel

private def box21995_13_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram394_left.bind (run row21995Orientation.signs 19 0x40b1b46040b1b460b69060b2b690908360b2b690738598b385b380b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_13_gram395_run0 : Option (Grid 12) := box21995_13_gram395_run0Rows.map Grid.ofRows
private theorem box21995_13_gram395_run0_eq : (box21995_13_gram394_left.bind (run row21995Orientation.signs 19 0x40b1b46040b1b460b69060b2b690908360b2b690738598b385b380b360b2b690b310b251b051)) = box21995_13_gram395_run0 := by decide +kernel

private theorem box21995_13_gram395_run : box21995_13_gram394_left.bind (run row21995Orientation.signs 19 0x40b1b46040b1b460b69060b2b690908360b2b690738598b385b380b360b2b690b310b251b051) = box21995_13_gram395_run0 :=
  box21995_13_gram395_run0_eq

private def box21995_13_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram395_run0 0 0 0 5 (190163614053472) false).map Grid.toRows)
private def box21995_13_gram395_left : Option (Grid 12) := box21995_13_gram395_leftRows.map Grid.ofRows
private theorem box21995_13_gram395_left_eq : splitChild? row21995Orientation.signs box21995_13_gram395_run0 0 0 0 5 (190163614053472) false = box21995_13_gram395_left := by decide +kernel

private def box21995_13_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram395_run0 0 0 0 5 (190163614053472) true).map Grid.toRows)
private def box21995_13_gram395_right : Option (Grid 12) := box21995_13_gram395_rightRows.map Grid.ofRows
private theorem box21995_13_gram395_right_eq : splitChild? row21995Orientation.signs box21995_13_gram395_run0 0 0 0 5 (190163614053472) true = box21995_13_gram395_right := by decide +kernel

private def box21995_13_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram395_left.bind (run row21995Orientation.signs 32 0x97617641743143b0b4a074ba71ba97b8a197a0977385a194a16485b361b27642b732753243519741a6b091b061b0b690b4609460b7207120b310321074ba97b8a087738585b390838053a8b2a0b260b2b7327532713254b142b140b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram396_run0 : Option (Grid 12) := box21995_13_gram396_run0Rows.map Grid.ofRows
private theorem box21995_13_gram396_run0_eq : (box21995_13_gram395_left.bind (run row21995Orientation.signs 32 0x97617641743143b0b4a074ba71ba97b8a197a0977385a194a16485b361b27642b732753243519741a6b091b061b0b690b4609460b7207120b310321074ba97b8a087738585b390838053a8b2a0b260b2b7327532713254b142b140b1b351b251b051b460325021505310)) = box21995_13_gram396_run0 := by decide +kernel

private def box21995_13_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram396_run0.bind (run row21995Orientation.signs 21 0x97617641743143b0b4a074ba71ba97b8a197a0977385a194a16485b361b27642b732753243519741a6b0))).map Grid.toRows)
private def box21995_13_gram396_run32 : Option (Grid 12) := box21995_13_gram396_run32Rows.map Grid.ofRows
private theorem box21995_13_gram396_run32_eq : (box21995_13_gram396_run0.bind (run row21995Orientation.signs 21 0x97617641743143b0b4a074ba71ba97b8a197a0977385a194a16485b361b27642b732753243519741a6b0)) = box21995_13_gram396_run32 := by decide +kernel

private theorem box21995_13_gram396_run : box21995_13_gram395_left.bind (run row21995Orientation.signs 53 0x97617641743143b0b4a074ba71ba97b8a197a0977385a194a16485b361b27642b732753243519741a6b091b061b0b690b4609460b7207120b310321074ba97b8a087738585b390838053a8b2a0b260b2b7327532713254b142b140b1b351b251b051b460325021505310) = box21995_13_gram396_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x97617641743143b0b4a074ba71ba97b8a197a0977385a194a16485b361b27642b732753243519741a6b091b061b0b690b4609460b7207120b310321074ba97b8a087738585b390838053a8b2a0b260b2b7327532713254b142b140b1b351b251b051b460325021505310 box21995_13_gram396_run0_eq (box21995_13_gram396_run32_eq)

def box21995_13_gram396 : Tree 12 := .close 53 0x97617641743143b0b4a074ba71ba97b8a197a0977385a194a16485b361b27642b732753243519741a6b091b061b0b690b4609460b7207120b310321074ba97b8a087738585b390838053a8b2a0b260b2b7327532713254b142b140b1b351b251b051b460325021505310
private theorem box21995_13_gram396_checked : box21995_13_gram396.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram395_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram396_run (by decide +kernel)

private def box21995_13_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram395_right.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8a197a1947194a16498b361b260b2b7627652b732753240b1978191b0b690a690b46094607120b310321074ba97b8a087738598b385b3908381538053a8b265b2a0b260b2b7327532713240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram397_run0 : Option (Grid 12) := box21995_13_gram397_run0Rows.map Grid.ofRows
private theorem box21995_13_gram397_run0_eq : (box21995_13_gram395_right.bind (run row21995Orientation.signs 32 0x9741946074ba71ba97b8a197a1947194a16498b361b260b2b7627652b732753240b1978191b0b690a690b46094607120b310321074ba97b8a087738598b385b3908381538053a8b265b2a0b260b2b7327532713240b1b351b251b051b460325021505310)) = box21995_13_gram397_run0 := by decide +kernel

private def box21995_13_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram397_run0.bind (run row21995Orientation.signs 18 0x9741946074ba71ba97b8a197a1947194a16498b361b260b2b7627652b732753240b19781))).map Grid.toRows)
private def box21995_13_gram397_run32 : Option (Grid 12) := box21995_13_gram397_run32Rows.map Grid.ofRows
private theorem box21995_13_gram397_run32_eq : (box21995_13_gram397_run0.bind (run row21995Orientation.signs 18 0x9741946074ba71ba97b8a197a1947194a16498b361b260b2b7627652b732753240b19781)) = box21995_13_gram397_run32 := by decide +kernel

private theorem box21995_13_gram397_run : box21995_13_gram395_right.bind (run row21995Orientation.signs 50 0x9741946074ba71ba97b8a197a1947194a16498b361b260b2b7627652b732753240b1978191b0b690a690b46094607120b310321074ba97b8a087738598b385b3908381538053a8b265b2a0b260b2b7327532713240b1b351b251b051b460325021505310) = box21995_13_gram397_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x9741946074ba71ba97b8a197a1947194a16498b361b260b2b7627652b732753240b1978191b0b690a690b46094607120b310321074ba97b8a087738598b385b3908381538053a8b265b2a0b260b2b7327532713240b1b351b251b051b460325021505310 box21995_13_gram397_run0_eq (box21995_13_gram397_run32_eq)

def box21995_13_gram397 : Tree 12 := .close 50 0x9741946074ba71ba97b8a197a1947194a16498b361b260b2b7627652b732753240b1978191b0b690a690b46094607120b310321074ba97b8a087738598b385b3908381538053a8b265b2a0b260b2b7327532713240b1b351b251b051b460325021505310
private theorem box21995_13_gram397_checked : box21995_13_gram397.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram395_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram397_run (by decide +kernel)

def box21995_13_gram395 : Tree 12 := .split 19 0x40b1b46040b1b460b69060b2b690908360b2b690738598b385b380b360b2b690b310b251b051 0 5 (190163614053472) box21995_13_gram396 box21995_13_gram397
private theorem box21995_13_gram395_checked : box21995_13_gram395.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram394_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram395_run box21995_13_gram395_left_eq box21995_13_gram395_right_eq box21995_13_gram396_checked box21995_13_gram397_checked

private def box21995_13_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram394_right.bind (run row21995Orientation.signs 20 0x40b1b46040b1b690b46060b240b1b690b46060b2b690908360b2b690b720738585b3b351b251b051))).map Grid.toRows)
private def box21995_13_gram398_run0 : Option (Grid 12) := box21995_13_gram398_run0Rows.map Grid.ofRows
private theorem box21995_13_gram398_run0_eq : (box21995_13_gram394_right.bind (run row21995Orientation.signs 20 0x40b1b46040b1b690b46060b240b1b690b46060b2b690908360b2b690b720738585b3b351b251b051)) = box21995_13_gram398_run0 := by decide +kernel

private theorem box21995_13_gram398_run : box21995_13_gram394_right.bind (run row21995Orientation.signs 20 0x40b1b46040b1b690b46060b240b1b690b46060b2b690908360b2b690b720738585b3b351b251b051) = box21995_13_gram398_run0 :=
  box21995_13_gram398_run0_eq

private def box21995_13_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram398_run0 0 0 0 5 (190163614053472) false).map Grid.toRows)
private def box21995_13_gram398_left : Option (Grid 12) := box21995_13_gram398_leftRows.map Grid.ofRows
private theorem box21995_13_gram398_left_eq : splitChild? row21995Orientation.signs box21995_13_gram398_run0 0 0 0 5 (190163614053472) false = box21995_13_gram398_left := by decide +kernel

private def box21995_13_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram398_run0 0 0 0 5 (190163614053472) true).map Grid.toRows)
private def box21995_13_gram398_right : Option (Grid 12) := box21995_13_gram398_rightRows.map Grid.ofRows
private theorem box21995_13_gram398_right_eq : splitChild? row21995Orientation.signs box21995_13_gram398_run0 0 0 0 5 (190163614053472) true = box21995_13_gram398_right := by decide +kernel

private def box21995_13_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram398_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a4a1947194a164b73274919741a6b091b061b0b690b46094607120321074ba97b8a087738598b385b380b390838053a8b2a0b260b2b7327132b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram399_run0 : Option (Grid 12) := box21995_13_gram399_run0Rows.map Grid.ofRows
private theorem box21995_13_gram399_run0_eq : (box21995_13_gram398_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a4a1947194a164b73274919741a6b091b061b0b690b46094607120321074ba97b8a087738598b385b380b390838053a8b2a0b260b2b7327132b351b251b051b460325021505310)) = box21995_13_gram399_run0 := by decide +kernel

private def box21995_13_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram399_run0.bind (run row21995Orientation.signs 6 0xb1a7a197b7a4a1947194a164))).map Grid.toRows)
private def box21995_13_gram399_run32 : Option (Grid 12) := box21995_13_gram399_run32Rows.map Grid.ofRows
private theorem box21995_13_gram399_run32_eq : (box21995_13_gram399_run0.bind (run row21995Orientation.signs 6 0xb1a7a197b7a4a1947194a164)) = box21995_13_gram399_run32 := by decide +kernel

private theorem box21995_13_gram399_run : box21995_13_gram398_left.bind (run row21995Orientation.signs 38 0xb1a7a197b7a4a1947194a164b73274919741a6b091b061b0b690b46094607120321074ba97b8a087738598b385b380b390838053a8b2a0b260b2b7327132b351b251b051b460325021505310) = box21995_13_gram399_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xb1a7a197b7a4a1947194a164b73274919741a6b091b061b0b690b46094607120321074ba97b8a087738598b385b380b390838053a8b2a0b260b2b7327132b351b251b051b460325021505310 box21995_13_gram399_run0_eq (box21995_13_gram399_run32_eq)

def box21995_13_gram399 : Tree 12 := .close 38 0xb1a7a197b7a4a1947194a164b73274919741a6b091b061b0b690b46094607120321074ba97b8a087738598b385b380b390838053a8b2a0b260b2b7327132b351b251b051b460325021505310
private theorem box21995_13_gram399_checked : box21995_13_gram399.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram398_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram399_run (by decide +kernel)

private def box21995_13_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram398_right.bind (run row21995Orientation.signs 32 0xb1a7a197b7a4a1947194a16461b2b7327491974191b0b690a690b46094607120321074ba97b8a087738598b385b380b390838053a8b2a0b260b2b732713240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram400_run0 : Option (Grid 12) := box21995_13_gram400_run0Rows.map Grid.ofRows
private theorem box21995_13_gram400_run0_eq : (box21995_13_gram398_right.bind (run row21995Orientation.signs 32 0xb1a7a197b7a4a1947194a16461b2b7327491974191b0b690a690b46094607120321074ba97b8a087738598b385b380b390838053a8b2a0b260b2b732713240b1b351b251b051b460325021505310)) = box21995_13_gram400_run0 := by decide +kernel

private def box21995_13_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram400_run0.bind (run row21995Orientation.signs 7 0xb1a7a197b7a4a1947194a16461b2))).map Grid.toRows)
private def box21995_13_gram400_run32 : Option (Grid 12) := box21995_13_gram400_run32Rows.map Grid.ofRows
private theorem box21995_13_gram400_run32_eq : (box21995_13_gram400_run0.bind (run row21995Orientation.signs 7 0xb1a7a197b7a4a1947194a16461b2)) = box21995_13_gram400_run32 := by decide +kernel

private theorem box21995_13_gram400_run : box21995_13_gram398_right.bind (run row21995Orientation.signs 39 0xb1a7a197b7a4a1947194a16461b2b7327491974191b0b690a690b46094607120321074ba97b8a087738598b385b380b390838053a8b2a0b260b2b732713240b1b351b251b051b460325021505310) = box21995_13_gram400_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0xb1a7a197b7a4a1947194a16461b2b7327491974191b0b690a690b46094607120321074ba97b8a087738598b385b380b390838053a8b2a0b260b2b732713240b1b351b251b051b460325021505310 box21995_13_gram400_run0_eq (box21995_13_gram400_run32_eq)

def box21995_13_gram400 : Tree 12 := .close 39 0xb1a7a197b7a4a1947194a16461b2b7327491974191b0b690a690b46094607120321074ba97b8a087738598b385b380b390838053a8b2a0b260b2b732713240b1b351b251b051b460325021505310
private theorem box21995_13_gram400_checked : box21995_13_gram400.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram398_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram400_run (by decide +kernel)

def box21995_13_gram398 : Tree 12 := .split 20 0x40b1b46040b1b690b46060b240b1b690b46060b2b690908360b2b690b720738585b3b351b251b051 0 5 (190163614053472) box21995_13_gram399 box21995_13_gram400
private theorem box21995_13_gram398_checked : box21995_13_gram398.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram394_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram398_run box21995_13_gram398_left_eq box21995_13_gram398_right_eq box21995_13_gram399_checked box21995_13_gram400_checked

def box21995_13_gram394 : Tree 12 := .split 5 0x80537032325021505310 1 11 (117945430268443) box21995_13_gram395 box21995_13_gram398
private theorem box21995_13_gram394_checked : box21995_13_gram394.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram393_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram394_run box21995_13_gram394_left_eq box21995_13_gram394_right_eq box21995_13_gram395_checked box21995_13_gram398_checked

private def box21995_13_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram393_right.bind (run row21995Orientation.signs 8 0x75327032321073859083805321505310))).map Grid.toRows)
private def box21995_13_gram401_run0 : Option (Grid 12) := box21995_13_gram401_run0Rows.map Grid.ofRows
private theorem box21995_13_gram401_run0_eq : (box21995_13_gram393_right.bind (run row21995Orientation.signs 8 0x75327032321073859083805321505310)) = box21995_13_gram401_run0 := by decide +kernel

private theorem box21995_13_gram401_run : box21995_13_gram393_right.bind (run row21995Orientation.signs 8 0x75327032321073859083805321505310) = box21995_13_gram401_run0 :=
  box21995_13_gram401_run0_eq

private def box21995_13_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram401_run0 0 0 1 11 (117945430268443) false).map Grid.toRows)
private def box21995_13_gram401_left : Option (Grid 12) := box21995_13_gram401_leftRows.map Grid.ofRows
private theorem box21995_13_gram401_left_eq : splitChild? row21995Orientation.signs box21995_13_gram401_run0 0 0 1 11 (117945430268443) false = box21995_13_gram401_left := by decide +kernel

private def box21995_13_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram401_run0 0 0 1 11 (117945430268443) true).map Grid.toRows)
private def box21995_13_gram401_right : Option (Grid 12) := box21995_13_gram401_rightRows.map Grid.ofRows
private theorem box21995_13_gram401_right_eq : splitChild? row21995Orientation.signs box21995_13_gram401_run0 0 0 1 11 (117945430268443) true = box21995_13_gram401_right := by decide +kernel

private def box21995_13_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram401_left.bind (run row21995Orientation.signs 20 0x40b1b46040b1b690b46060b240b1b690b46060b240b1b690b460738585b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_13_gram402_run0 : Option (Grid 12) := box21995_13_gram402_run0Rows.map Grid.ofRows
private theorem box21995_13_gram402_run0_eq : (box21995_13_gram401_left.bind (run row21995Orientation.signs 20 0x40b1b46040b1b690b46060b240b1b690b46060b240b1b690b460738585b360b2b690b310b251b051)) = box21995_13_gram402_run0 := by decide +kernel

private theorem box21995_13_gram402_run : box21995_13_gram401_left.bind (run row21995Orientation.signs 20 0x40b1b46040b1b690b46060b240b1b690b46060b240b1b690b460738585b360b2b690b310b251b051) = box21995_13_gram402_run0 :=
  box21995_13_gram402_run0_eq

private def box21995_13_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram402_run0 0 0 0 5 (195534005991215) false).map Grid.toRows)
private def box21995_13_gram402_left : Option (Grid 12) := box21995_13_gram402_leftRows.map Grid.ofRows
private theorem box21995_13_gram402_left_eq : splitChild? row21995Orientation.signs box21995_13_gram402_run0 0 0 0 5 (195534005991215) false = box21995_13_gram402_left := by decide +kernel

private def box21995_13_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram402_run0 0 0 0 5 (195534005991215) true).map Grid.toRows)
private def box21995_13_gram402_right : Option (Grid 12) := box21995_13_gram402_rightRows.map Grid.ofRows
private theorem box21995_13_gram402_right_eq : splitChild? row21995Orientation.signs box21995_13_gram402_run0 0 0 0 5 (195534005991215) true = box21995_13_gram402_right := by decide +kernel

private def box21995_13_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram402_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a4a1947194a164749197819741a6b091b061b0b690b4609460b720712074ba97b8a087908381538053a8b260b27052b73275327132b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram403_run0 : Option (Grid 12) := box21995_13_gram403_run0Rows.map Grid.ofRows
private theorem box21995_13_gram403_run0_eq : (box21995_13_gram402_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a4a1947194a164749197819741a6b091b061b0b690b4609460b720712074ba97b8a087908381538053a8b260b27052b73275327132b351b251b051b460325021505310)) = box21995_13_gram403_run0 := by decide +kernel

private def box21995_13_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram403_run0.bind (run row21995Orientation.signs 4 0xb1a7a197b7a4a194))).map Grid.toRows)
private def box21995_13_gram403_run32 : Option (Grid 12) := box21995_13_gram403_run32Rows.map Grid.ofRows
private theorem box21995_13_gram403_run32_eq : (box21995_13_gram403_run0.bind (run row21995Orientation.signs 4 0xb1a7a197b7a4a194)) = box21995_13_gram403_run32 := by decide +kernel

private theorem box21995_13_gram403_run : box21995_13_gram402_left.bind (run row21995Orientation.signs 36 0xb1a7a197b7a4a1947194a164749197819741a6b091b061b0b690b4609460b720712074ba97b8a087908381538053a8b260b27052b73275327132b351b251b051b460325021505310) = box21995_13_gram403_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xb1a7a197b7a4a1947194a164749197819741a6b091b061b0b690b4609460b720712074ba97b8a087908381538053a8b260b27052b73275327132b351b251b051b460325021505310 box21995_13_gram403_run0_eq (box21995_13_gram403_run32_eq)

def box21995_13_gram403 : Tree 12 := .close 36 0xb1a7a197b7a4a1947194a164749197819741a6b091b061b0b690b4609460b720712074ba97b8a087908381538053a8b260b27052b73275327132b351b251b051b460325021505310
private theorem box21995_13_gram403_checked : box21995_13_gram403.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram402_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram403_run (by decide +kernel)

private def box21995_13_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram402_right.bind (run row21995Orientation.signs 32 0xb1a7a197a1947194a16461b2b7627652b732753297819741a6b091b0b690946081307120b310321074ba97b8a087738598b385b380b3908381538053a8b265b260b2b7327532713240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram404_run0 : Option (Grid 12) := box21995_13_gram404_run0Rows.map Grid.ofRows
private theorem box21995_13_gram404_run0_eq : (box21995_13_gram402_right.bind (run row21995Orientation.signs 32 0xb1a7a197a1947194a16461b2b7627652b732753297819741a6b091b0b690946081307120b310321074ba97b8a087738598b385b380b3908381538053a8b265b260b2b7327532713240b1b351b251b051b460325021505310)) = box21995_13_gram404_run0 := by decide +kernel

private def box21995_13_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram404_run0.bind (run row21995Orientation.signs 12 0xb1a7a197a1947194a16461b2b7627652b732753297819741))).map Grid.toRows)
private def box21995_13_gram404_run32 : Option (Grid 12) := box21995_13_gram404_run32Rows.map Grid.ofRows
private theorem box21995_13_gram404_run32_eq : (box21995_13_gram404_run0.bind (run row21995Orientation.signs 12 0xb1a7a197a1947194a16461b2b7627652b732753297819741)) = box21995_13_gram404_run32 := by decide +kernel

private theorem box21995_13_gram404_run : box21995_13_gram402_right.bind (run row21995Orientation.signs 44 0xb1a7a197a1947194a16461b2b7627652b732753297819741a6b091b0b690946081307120b310321074ba97b8a087738598b385b380b3908381538053a8b265b260b2b7327532713240b1b351b251b051b460325021505310) = box21995_13_gram404_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xb1a7a197a1947194a16461b2b7627652b732753297819741a6b091b0b690946081307120b310321074ba97b8a087738598b385b380b3908381538053a8b265b260b2b7327532713240b1b351b251b051b460325021505310 box21995_13_gram404_run0_eq (box21995_13_gram404_run32_eq)

def box21995_13_gram404 : Tree 12 := .close 44 0xb1a7a197a1947194a16461b2b7627652b732753297819741a6b091b0b690946081307120b310321074ba97b8a087738598b385b380b3908381538053a8b265b260b2b7327532713240b1b351b251b051b460325021505310
private theorem box21995_13_gram404_checked : box21995_13_gram404.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram402_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram404_run (by decide +kernel)

def box21995_13_gram402 : Tree 12 := .split 20 0x40b1b46040b1b690b46060b240b1b690b46060b240b1b690b460738585b360b2b690b310b251b051 0 5 (195534005991215) box21995_13_gram403 box21995_13_gram404
private theorem box21995_13_gram402_checked : box21995_13_gram402.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram401_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram402_run box21995_13_gram402_left_eq box21995_13_gram402_right_eq box21995_13_gram403_checked box21995_13_gram404_checked

private def box21995_13_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram401_right.bind (run row21995Orientation.signs 12 0x40b1b690b46060b2b690738585b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_13_gram405_run0 : Option (Grid 12) := box21995_13_gram405_run0Rows.map Grid.ofRows
private theorem box21995_13_gram405_run0_eq : (box21995_13_gram401_right.bind (run row21995Orientation.signs 12 0x40b1b690b46060b2b690738585b360b2b690b310b251b051)) = box21995_13_gram405_run0 := by decide +kernel

private theorem box21995_13_gram405_run : box21995_13_gram401_right.bind (run row21995Orientation.signs 12 0x40b1b690b46060b2b690738585b360b2b690b310b251b051) = box21995_13_gram405_run0 :=
  box21995_13_gram405_run0_eq

private def box21995_13_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram405_run0 0 0 0 5 (195534005991215) false).map Grid.toRows)
private def box21995_13_gram405_left : Option (Grid 12) := box21995_13_gram405_leftRows.map Grid.ofRows
private theorem box21995_13_gram405_left_eq : splitChild? row21995Orientation.signs box21995_13_gram405_run0 0 0 0 5 (195534005991215) false = box21995_13_gram405_left := by decide +kernel

private def box21995_13_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram405_run0 0 0 0 5 (195534005991215) true).map Grid.toRows)
private def box21995_13_gram405_right : Option (Grid 12) := box21995_13_gram405_rightRows.map Grid.ofRows
private theorem box21995_13_gram405_right_eq : splitChild? row21995Orientation.signs box21995_13_gram405_run0 0 0 0 5 (195534005991215) true = box21995_13_gram405_right := by decide +kernel

private def box21995_13_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram405_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a4a1947194a164749197819741a6b091b061b0b690b4609460b720712074ba97b8a08781538053a8b260b27052b7327532713240b1b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram406_run0 : Option (Grid 12) := box21995_13_gram406_run0Rows.map Grid.ofRows
private theorem box21995_13_gram406_run0_eq : (box21995_13_gram405_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a4a1947194a164749197819741a6b091b061b0b690b4609460b720712074ba97b8a08781538053a8b260b27052b7327532713240b1b251b051b460325021505310)) = box21995_13_gram406_run0 := by decide +kernel

private def box21995_13_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram406_run0.bind (run row21995Orientation.signs 3 0xb1a7a197b7a4))).map Grid.toRows)
private def box21995_13_gram406_run32 : Option (Grid 12) := box21995_13_gram406_run32Rows.map Grid.ofRows
private theorem box21995_13_gram406_run32_eq : (box21995_13_gram406_run0.bind (run row21995Orientation.signs 3 0xb1a7a197b7a4)) = box21995_13_gram406_run32 := by decide +kernel

private theorem box21995_13_gram406_run : box21995_13_gram405_left.bind (run row21995Orientation.signs 35 0xb1a7a197b7a4a1947194a164749197819741a6b091b061b0b690b4609460b720712074ba97b8a08781538053a8b260b27052b7327532713240b1b251b051b460325021505310) = box21995_13_gram406_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xb1a7a197b7a4a1947194a164749197819741a6b091b061b0b690b4609460b720712074ba97b8a08781538053a8b260b27052b7327532713240b1b251b051b460325021505310 box21995_13_gram406_run0_eq (box21995_13_gram406_run32_eq)

def box21995_13_gram406 : Tree 12 := .close 35 0xb1a7a197b7a4a1947194a164749197819741a6b091b061b0b690b4609460b720712074ba97b8a08781538053a8b260b27052b7327532713240b1b251b051b460325021505310
private theorem box21995_13_gram406_checked : box21995_13_gram406.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram405_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram406_run (by decide +kernel)

private def box21995_13_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram405_right.bind (run row21995Orientation.signs 32 0xb1a7a197b7a497a4a1947194a164749197819741a6b091b061b0b690b4609460712074ba97b8a08798b3908381538053a8b2a0b260b2b732713240b1b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram407_run0 : Option (Grid 12) := box21995_13_gram407_run0Rows.map Grid.ofRows
private theorem box21995_13_gram407_run0_eq : (box21995_13_gram405_right.bind (run row21995Orientation.signs 32 0xb1a7a197b7a497a4a1947194a164749197819741a6b091b061b0b690b4609460712074ba97b8a08798b3908381538053a8b2a0b260b2b732713240b1b251b051b460325021505310)) = box21995_13_gram407_run0 := by decide +kernel

private def box21995_13_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram407_run0.bind (run row21995Orientation.signs 4 0xb1a7a197b7a497a4))).map Grid.toRows)
private def box21995_13_gram407_run32 : Option (Grid 12) := box21995_13_gram407_run32Rows.map Grid.ofRows
private theorem box21995_13_gram407_run32_eq : (box21995_13_gram407_run0.bind (run row21995Orientation.signs 4 0xb1a7a197b7a497a4)) = box21995_13_gram407_run32 := by decide +kernel

private theorem box21995_13_gram407_run : box21995_13_gram405_right.bind (run row21995Orientation.signs 36 0xb1a7a197b7a497a4a1947194a164749197819741a6b091b061b0b690b4609460712074ba97b8a08798b3908381538053a8b2a0b260b2b732713240b1b251b051b460325021505310) = box21995_13_gram407_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xb1a7a197b7a497a4a1947194a164749197819741a6b091b061b0b690b4609460712074ba97b8a08798b3908381538053a8b2a0b260b2b732713240b1b251b051b460325021505310 box21995_13_gram407_run0_eq (box21995_13_gram407_run32_eq)

def box21995_13_gram407 : Tree 12 := .close 36 0xb1a7a197b7a497a4a1947194a164749197819741a6b091b061b0b690b4609460712074ba97b8a08798b3908381538053a8b2a0b260b2b732713240b1b251b051b460325021505310
private theorem box21995_13_gram407_checked : box21995_13_gram407.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram405_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram407_run (by decide +kernel)

def box21995_13_gram405 : Tree 12 := .split 12 0x40b1b690b46060b2b690738585b360b2b690b310b251b051 0 5 (195534005991215) box21995_13_gram406 box21995_13_gram407
private theorem box21995_13_gram405_checked : box21995_13_gram405.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram401_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram405_run box21995_13_gram405_left_eq box21995_13_gram405_right_eq box21995_13_gram406_checked box21995_13_gram407_checked

def box21995_13_gram401 : Tree 12 := .split 8 0x75327032321073859083805321505310 1 11 (117945430268443) box21995_13_gram402 box21995_13_gram405
private theorem box21995_13_gram401_checked : box21995_13_gram401.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram393_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram401_run box21995_13_gram401_left_eq box21995_13_gram401_right_eq box21995_13_gram402_checked box21995_13_gram405_checked

def box21995_13_gram393 : Tree 12 := .split 3 0x98b3b310b051 0 5 (192848810022344) box21995_13_gram394 box21995_13_gram401
theorem box21995_13_gram393_checked : box21995_13_gram393.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram392_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram393_run box21995_13_gram393_left_eq box21995_13_gram393_right_eq box21995_13_gram394_checked box21995_13_gram401_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
