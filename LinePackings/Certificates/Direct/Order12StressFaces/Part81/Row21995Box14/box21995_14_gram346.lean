module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_14_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram330_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box21995_14_gram346_run0 : Option (Grid 12) := box21995_14_gram346_run0Rows.map Grid.ofRows
private theorem box21995_14_gram346_run0_eq : (box21995_14_gram330_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_14_gram346_run0 := by decide +kernel

private theorem box21995_14_gram346_run : box21995_14_gram330_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_14_gram346_run0 :=
  box21995_14_gram346_run0_eq

private def box21995_14_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram346_run0 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box21995_14_gram346_left : Option (Grid 12) := box21995_14_gram346_leftRows.map Grid.ofRows
private theorem box21995_14_gram346_left_eq : splitChild? row21995Orientation.signs box21995_14_gram346_run0 0 0 0 5 (193216745072153) false = box21995_14_gram346_left := by decide +kernel

private def box21995_14_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram346_run0 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box21995_14_gram346_right : Option (Grid 12) := box21995_14_gram346_rightRows.map Grid.ofRows
private theorem box21995_14_gram346_right_eq : splitChild? row21995Orientation.signs box21995_14_gram346_run0 0 0 0 5 (193216745072153) true = box21995_14_gram346_right := by decide +kernel

private def box21995_14_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram346_left.bind (run row21995Orientation.signs 7 0x7032738590838053325021505310))).map Grid.toRows)
private def box21995_14_gram347_run0 : Option (Grid 12) := box21995_14_gram347_run0Rows.map Grid.ofRows
private theorem box21995_14_gram347_run0_eq : (box21995_14_gram346_left.bind (run row21995Orientation.signs 7 0x7032738590838053325021505310)) = box21995_14_gram347_run0 := by decide +kernel

private theorem box21995_14_gram347_run : box21995_14_gram346_left.bind (run row21995Orientation.signs 7 0x7032738590838053325021505310) = box21995_14_gram347_run0 :=
  box21995_14_gram347_run0_eq

private def box21995_14_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram347_run0 0 0 1 11 (112577021793169) false).map Grid.toRows)
private def box21995_14_gram347_left : Option (Grid 12) := box21995_14_gram347_leftRows.map Grid.ofRows
private theorem box21995_14_gram347_left_eq : splitChild? row21995Orientation.signs box21995_14_gram347_run0 0 0 1 11 (112577021793169) false = box21995_14_gram347_left := by decide +kernel

private def box21995_14_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram347_run0 0 0 1 11 (112577021793169) true).map Grid.toRows)
private def box21995_14_gram347_right : Option (Grid 12) := box21995_14_gram347_rightRows.map Grid.ofRows
private theorem box21995_14_gram347_right_eq : splitChild? row21995Orientation.signs box21995_14_gram347_run0 0 0 1 11 (112577021793169) true = box21995_14_gram347_right := by decide +kernel

private def box21995_14_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram347_left.bind (run row21995Orientation.signs 11 0x40b1b690b46060b2b69082b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_14_gram348_run0 : Option (Grid 12) := box21995_14_gram348_run0Rows.map Grid.ofRows
private theorem box21995_14_gram348_run0_eq : (box21995_14_gram347_left.bind (run row21995Orientation.signs 11 0x40b1b690b46060b2b69082b360b2b690b310b251b051)) = box21995_14_gram348_run0 := by decide +kernel

private theorem box21995_14_gram348_run : box21995_14_gram347_left.bind (run row21995Orientation.signs 11 0x40b1b690b46060b2b69082b360b2b690b310b251b051) = box21995_14_gram348_run0 :=
  box21995_14_gram348_run0_eq

private def box21995_14_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram348_run0 0 0 0 5 (190531298960428) false).map Grid.toRows)
private def box21995_14_gram348_left : Option (Grid 12) := box21995_14_gram348_leftRows.map Grid.ofRows
private theorem box21995_14_gram348_left_eq : splitChild? row21995Orientation.signs box21995_14_gram348_run0 0 0 0 5 (190531298960428) false = box21995_14_gram348_left := by decide +kernel

private def box21995_14_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram348_run0 0 0 0 5 (190531298960428) true).map Grid.toRows)
private def box21995_14_gram348_right : Option (Grid 12) := box21995_14_gram348_rightRows.map Grid.ofRows
private theorem box21995_14_gram348_right_eq : splitChild? row21995Orientation.signs box21995_14_gram348_run0 0 0 0 5 (190531298960428) true = box21995_14_gram348_right := by decide +kernel

private def box21995_14_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram348_left.bind (run row21995Orientation.signs 32 0x21a7a187a274a16461b274b1a2b142b1a891b781a6b0a1b091b0b4a0b690b46074ba71baa087a094a164a06480b38153a8b261b260b2b76276527052b732753240b1a6b0b690b46094607120b3103210a087738585b382b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram349_run0 : Option (Grid 12) := box21995_14_gram349_run0Rows.map Grid.ofRows
private theorem box21995_14_gram349_run0_eq : (box21995_14_gram348_left.bind (run row21995Orientation.signs 32 0x21a7a187a274a16461b274b1a2b142b1a891b781a6b0a1b091b0b4a0b690b46074ba71baa087a094a164a06480b38153a8b261b260b2b76276527052b732753240b1a6b0b690b46094607120b3103210a087738585b382b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_14_gram349_run0 := by decide +kernel

private def box21995_14_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram349_run0.bind (run row21995Orientation.signs 29 0x21a7a187a274a16461b274b1a2b142b1a891b781a6b0a1b091b0b4a0b690b46074ba71baa087a094a164a06480b38153a8b261b260b2b7627652))).map Grid.toRows)
private def box21995_14_gram349_run32 : Option (Grid 12) := box21995_14_gram349_run32Rows.map Grid.ofRows
private theorem box21995_14_gram349_run32_eq : (box21995_14_gram349_run0.bind (run row21995Orientation.signs 29 0x21a7a187a274a16461b274b1a2b142b1a891b781a6b0a1b091b0b4a0b690b46074ba71baa087a094a164a06480b38153a8b261b260b2b7627652)) = box21995_14_gram349_run32 := by decide +kernel

private theorem box21995_14_gram349_run : box21995_14_gram348_left.bind (run row21995Orientation.signs 61 0x21a7a187a274a16461b274b1a2b142b1a891b781a6b0a1b091b0b4a0b690b46074ba71baa087a094a164a06480b38153a8b261b260b2b76276527052b732753240b1a6b0b690b46094607120b3103210a087738585b382b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_14_gram349_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0x21a7a187a274a16461b274b1a2b142b1a891b781a6b0a1b091b0b4a0b690b46074ba71baa087a094a164a06480b38153a8b261b260b2b76276527052b732753240b1a6b0b690b46094607120b3103210a087738585b382b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_14_gram349_run0_eq (box21995_14_gram349_run32_eq)

def box21995_14_gram349 : Tree 12 := .close 61 0x21a7a187a274a16461b274b1a2b142b1a891b781a6b0a1b091b0b4a0b690b46074ba71baa087a094a164a06480b38153a8b261b260b2b76276527052b732753240b1a6b0b690b46094607120b3103210a087738585b382b380b390838053a8b265b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_14_gram349_checked : box21995_14_gram349.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram348_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram349_run (by decide +kernel)

private def box21995_14_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram348_right.bind (run row21995Orientation.signs 32 0x21a7a18771a4a164a2b361b2a372a172813274b1a2b1a891b7818271a6b0a1b091b0b4a0b690b46074ba71baa0877385a094a164a06485b38153a8b261b260b2b7627052b73275327621a6b0b690b46094607120b3103210a087738585b382b380b390838053a8b261b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram350_run0 : Option (Grid 12) := box21995_14_gram350_run0Rows.map Grid.ofRows
private theorem box21995_14_gram350_run0_eq : (box21995_14_gram348_right.bind (run row21995Orientation.signs 32 0x21a7a18771a4a164a2b361b2a372a172813274b1a2b1a891b7818271a6b0a1b091b0b4a0b690b46074ba71baa0877385a094a164a06485b38153a8b261b260b2b7627052b73275327621a6b0b690b46094607120b3103210a087738585b382b380b390838053a8b261b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_14_gram350_run0 := by decide +kernel

private def box21995_14_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram350_run0.bind (run row21995Orientation.signs 32 0x21a7a18771a4a164a2b361b2a372a172813274b1a2b1a891b7818271a6b0a1b091b0b4a0b690b46074ba71baa0877385a094a164a06485b38153a8b261b260b2b762))).map Grid.toRows)
private def box21995_14_gram350_run32 : Option (Grid 12) := box21995_14_gram350_run32Rows.map Grid.ofRows
private theorem box21995_14_gram350_run32_eq : (box21995_14_gram350_run0.bind (run row21995Orientation.signs 32 0x21a7a18771a4a164a2b361b2a372a172813274b1a2b1a891b7818271a6b0a1b091b0b4a0b690b46074ba71baa0877385a094a164a06485b38153a8b261b260b2b762)) = box21995_14_gram350_run32 := by decide +kernel

private def box21995_14_gram350_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram350_run32.bind (run row21995Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box21995_14_gram350_run64 : Option (Grid 12) := box21995_14_gram350_run64Rows.map Grid.ofRows
private theorem box21995_14_gram350_run64_eq : (box21995_14_gram350_run32.bind (run row21995Orientation.signs 1 0x21a7)) = box21995_14_gram350_run64 := by decide +kernel

private theorem box21995_14_gram350_run : box21995_14_gram348_right.bind (run row21995Orientation.signs 65 0x21a7a18771a4a164a2b361b2a372a172813274b1a2b1a891b7818271a6b0a1b091b0b4a0b690b46074ba71baa0877385a094a164a06485b38153a8b261b260b2b7627052b73275327621a6b0b690b46094607120b3103210a087738585b382b380b390838053a8b261b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_14_gram350_run64 :=
  run_from_eq row21995Orientation.signs 32 33 0x21a7a18771a4a164a2b361b2a372a172813274b1a2b1a891b7818271a6b0a1b091b0b4a0b690b46074ba71baa0877385a094a164a06485b38153a8b261b260b2b7627052b73275327621a6b0b690b46094607120b3103210a087738585b382b380b390838053a8b261b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_14_gram350_run0_eq (run_from_eq row21995Orientation.signs 32 1 0x21a7a18771a4a164a2b361b2a372a172813274b1a2b1a891b7818271a6b0a1b091b0b4a0b690b46074ba71baa0877385a094a164a06485b38153a8b261b260b2b762 box21995_14_gram350_run32_eq (box21995_14_gram350_run64_eq))

def box21995_14_gram350 : Tree 12 := .close 65 0x21a7a18771a4a164a2b361b2a372a172813274b1a2b1a891b7818271a6b0a1b091b0b4a0b690b46074ba71baa0877385a094a164a06485b38153a8b261b260b2b7627052b73275327621a6b0b690b46094607120b3103210a087738585b382b380b390838053a8b261b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_14_gram350_checked : box21995_14_gram350.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram348_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram350_run (by decide +kernel)

def box21995_14_gram348 : Tree 12 := .split 11 0x40b1b690b46060b2b69082b360b2b690b310b251b051 0 5 (190531298960428) box21995_14_gram349 box21995_14_gram350
private theorem box21995_14_gram348_checked : box21995_14_gram348.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram347_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram348_run box21995_14_gram348_left_eq box21995_14_gram348_right_eq box21995_14_gram349_checked box21995_14_gram350_checked

private def box21995_14_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram347_right.bind (run row21995Orientation.signs 8 0x60b2b69082b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_14_gram351_run0 : Option (Grid 12) := box21995_14_gram351_run0Rows.map Grid.ofRows
private theorem box21995_14_gram351_run0_eq : (box21995_14_gram347_right.bind (run row21995Orientation.signs 8 0x60b2b69082b360b2b690b310b251b051)) = box21995_14_gram351_run0 := by decide +kernel

private theorem box21995_14_gram351_run : box21995_14_gram347_right.bind (run row21995Orientation.signs 8 0x60b2b69082b360b2b690b310b251b051) = box21995_14_gram351_run0 :=
  box21995_14_gram351_run0_eq

private def box21995_14_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram351_run0 0 0 0 5 (190531298960428) false).map Grid.toRows)
private def box21995_14_gram351_left : Option (Grid 12) := box21995_14_gram351_leftRows.map Grid.ofRows
private theorem box21995_14_gram351_left_eq : splitChild? row21995Orientation.signs box21995_14_gram351_run0 0 0 0 5 (190531298960428) false = box21995_14_gram351_left := by decide +kernel

private def box21995_14_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram351_run0 0 0 0 5 (190531298960428) true).map Grid.toRows)
private def box21995_14_gram351_right : Option (Grid 12) := box21995_14_gram351_rightRows.map Grid.ofRows
private theorem box21995_14_gram351_right_eq : splitChild? row21995Orientation.signs box21995_14_gram351_run0 0 0 0 5 (190531298960428) true = box21995_14_gram351_right := by decide +kernel

private def box21995_14_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram351_left.bind (run row21995Orientation.signs 32 0x21a7a18771a4a274a16461b2a172813274b1a2b142b1a891b781b4718271b721a6b0a1b0b690b46074ba71baa197a087a094a164a0648153a8b261b260b27052b732753240b174919781a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b390838053a8b2a0b260b270527532713240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram352_run0 : Option (Grid 12) := box21995_14_gram352_run0Rows.map Grid.ofRows
private theorem box21995_14_gram352_run0_eq : (box21995_14_gram351_left.bind (run row21995Orientation.signs 32 0x21a7a18771a4a274a16461b2a172813274b1a2b142b1a891b781b4718271b721a6b0a1b0b690b46074ba71baa197a087a094a164a0648153a8b261b260b27052b732753240b174919781a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b390838053a8b2a0b260b270527532713240b1b351b251b051b460325021505310)) = box21995_14_gram352_run0 := by decide +kernel

private def box21995_14_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram352_run0.bind (run row21995Orientation.signs 32 0x21a7a18771a4a274a16461b2a172813274b1a2b142b1a891b781b4718271b721a6b0a1b0b690b46074ba71baa197a087a094a164a0648153a8b261b260b27052b732753240b174919781))).map Grid.toRows)
private def box21995_14_gram352_run32 : Option (Grid 12) := box21995_14_gram352_run32Rows.map Grid.ofRows
private theorem box21995_14_gram352_run32_eq : (box21995_14_gram352_run0.bind (run row21995Orientation.signs 32 0x21a7a18771a4a274a16461b2a172813274b1a2b142b1a891b781b4718271b721a6b0a1b0b690b46074ba71baa197a087a094a164a0648153a8b261b260b27052b732753240b174919781)) = box21995_14_gram352_run32 := by decide +kernel

private def box21995_14_gram352_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram352_run32.bind (run row21995Orientation.signs 5 0x21a7a18771a4a274a164))).map Grid.toRows)
private def box21995_14_gram352_run64 : Option (Grid 12) := box21995_14_gram352_run64Rows.map Grid.ofRows
private theorem box21995_14_gram352_run64_eq : (box21995_14_gram352_run32.bind (run row21995Orientation.signs 5 0x21a7a18771a4a274a164)) = box21995_14_gram352_run64 := by decide +kernel

private theorem box21995_14_gram352_run : box21995_14_gram351_left.bind (run row21995Orientation.signs 69 0x21a7a18771a4a274a16461b2a172813274b1a2b142b1a891b781b4718271b721a6b0a1b0b690b46074ba71baa197a087a094a164a0648153a8b261b260b27052b732753240b174919781a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b390838053a8b2a0b260b270527532713240b1b351b251b051b460325021505310) = box21995_14_gram352_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0x21a7a18771a4a274a16461b2a172813274b1a2b142b1a891b781b4718271b721a6b0a1b0b690b46074ba71baa197a087a094a164a0648153a8b261b260b27052b732753240b174919781a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b390838053a8b2a0b260b270527532713240b1b351b251b051b460325021505310 box21995_14_gram352_run0_eq (run_from_eq row21995Orientation.signs 32 5 0x21a7a18771a4a274a16461b2a172813274b1a2b142b1a891b781b4718271b721a6b0a1b0b690b46074ba71baa197a087a094a164a0648153a8b261b260b27052b732753240b174919781 box21995_14_gram352_run32_eq (box21995_14_gram352_run64_eq))

def box21995_14_gram352 : Tree 12 := .close 69 0x21a7a18771a4a274a16461b2a172813274b1a2b142b1a891b781b4718271b721a6b0a1b0b690b46074ba71baa197a087a094a164a0648153a8b261b260b27052b732753240b174919781a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b380b390838053a8b2a0b260b270527532713240b1b351b251b051b460325021505310
private theorem box21995_14_gram352_checked : box21995_14_gram352.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram351_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram352_run (by decide +kernel)

private def box21995_14_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram351_right.bind (run row21995Orientation.signs 32 0x21a7a187a274a16461b274b1a2b142b1a891b781a6b0a1b091b0b4a0b690b46074ba71baa087a094a164a06480b38153a8b261b260b27052b732753240b1a6b0b690b4609460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram353_run0 : Option (Grid 12) := box21995_14_gram353_run0Rows.map Grid.ofRows
private theorem box21995_14_gram353_run0_eq : (box21995_14_gram351_right.bind (run row21995Orientation.signs 32 0x21a7a187a274a16461b274b1a2b142b1a891b781a6b0a1b091b0b4a0b690b46074ba71baa087a094a164a06480b38153a8b261b260b27052b732753240b1a6b0b690b4609460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_14_gram353_run0 := by decide +kernel

private def box21995_14_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram353_run0.bind (run row21995Orientation.signs 27 0x21a7a187a274a16461b274b1a2b142b1a891b781a6b0a1b091b0b4a0b690b46074ba71baa087a094a164a06480b38153a8b261b260b2))).map Grid.toRows)
private def box21995_14_gram353_run32 : Option (Grid 12) := box21995_14_gram353_run32Rows.map Grid.ofRows
private theorem box21995_14_gram353_run32_eq : (box21995_14_gram353_run0.bind (run row21995Orientation.signs 27 0x21a7a187a274a16461b274b1a2b142b1a891b781a6b0a1b091b0b4a0b690b46074ba71baa087a094a164a06480b38153a8b261b260b2)) = box21995_14_gram353_run32 := by decide +kernel

private theorem box21995_14_gram353_run : box21995_14_gram351_right.bind (run row21995Orientation.signs 59 0x21a7a187a274a16461b274b1a2b142b1a891b781a6b0a1b091b0b4a0b690b46074ba71baa087a094a164a06480b38153a8b261b260b27052b732753240b1a6b0b690b4609460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_14_gram353_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0x21a7a187a274a16461b274b1a2b142b1a891b781a6b0a1b091b0b4a0b690b46074ba71baa087a094a164a06480b38153a8b261b260b27052b732753240b1a6b0b690b4609460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_14_gram353_run0_eq (box21995_14_gram353_run32_eq)

def box21995_14_gram353 : Tree 12 := .close 59 0x21a7a187a274a16461b274b1a2b142b1a891b781a6b0a1b091b0b4a0b690b46074ba71baa087a094a164a06480b38153a8b261b260b27052b732753240b1a6b0b690b4609460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_14_gram353_checked : box21995_14_gram353.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram351_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram353_run (by decide +kernel)

def box21995_14_gram351 : Tree 12 := .split 8 0x60b2b69082b360b2b690b310b251b051 0 5 (190531298960428) box21995_14_gram352 box21995_14_gram353
private theorem box21995_14_gram351_checked : box21995_14_gram351.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram347_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram351_run box21995_14_gram351_left_eq box21995_14_gram351_right_eq box21995_14_gram352_checked box21995_14_gram353_checked

def box21995_14_gram347 : Tree 12 := .split 7 0x7032738590838053325021505310 1 11 (112577021793169) box21995_14_gram348 box21995_14_gram351
private theorem box21995_14_gram347_checked : box21995_14_gram347.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram346_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram347_run box21995_14_gram347_left_eq box21995_14_gram347_right_eq box21995_14_gram348_checked box21995_14_gram351_checked

private def box21995_14_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram346_right.bind (run row21995Orientation.signs 6 0x908380537032325021505310))).map Grid.toRows)
private def box21995_14_gram354_run0 : Option (Grid 12) := box21995_14_gram354_run0Rows.map Grid.ofRows
private theorem box21995_14_gram354_run0_eq : (box21995_14_gram346_right.bind (run row21995Orientation.signs 6 0x908380537032325021505310)) = box21995_14_gram354_run0 := by decide +kernel

private theorem box21995_14_gram354_run : box21995_14_gram346_right.bind (run row21995Orientation.signs 6 0x908380537032325021505310) = box21995_14_gram354_run0 :=
  box21995_14_gram354_run0_eq

private def box21995_14_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram354_run0 0 0 1 11 (112577021793169) false).map Grid.toRows)
private def box21995_14_gram354_left : Option (Grid 12) := box21995_14_gram354_leftRows.map Grid.ofRows
private theorem box21995_14_gram354_left_eq : splitChild? row21995Orientation.signs box21995_14_gram354_run0 0 0 1 11 (112577021793169) false = box21995_14_gram354_left := by decide +kernel

private def box21995_14_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram354_run0 0 0 1 11 (112577021793169) true).map Grid.toRows)
private def box21995_14_gram354_right : Option (Grid 12) := box21995_14_gram354_rightRows.map Grid.ofRows
private theorem box21995_14_gram354_right_eq : splitChild? row21995Orientation.signs box21995_14_gram354_run0 0 0 1 11 (112577021793169) true = box21995_14_gram354_right := by decide +kernel

private def box21995_14_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram354_left.bind (run row21995Orientation.signs 14 0x40b1b690b46060b240b1b690b46060b2b69060b2b6907385b251b051))).map Grid.toRows)
private def box21995_14_gram355_run0 : Option (Grid 12) := box21995_14_gram355_run0Rows.map Grid.ofRows
private theorem box21995_14_gram355_run0_eq : (box21995_14_gram354_left.bind (run row21995Orientation.signs 14 0x40b1b690b46060b240b1b690b46060b2b69060b2b6907385b251b051)) = box21995_14_gram355_run0 := by decide +kernel

private theorem box21995_14_gram355_run : box21995_14_gram354_left.bind (run row21995Orientation.signs 14 0x40b1b690b46060b240b1b690b46060b2b69060b2b6907385b251b051) = box21995_14_gram355_run0 :=
  box21995_14_gram355_run0_eq

private def box21995_14_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram355_run0 0 0 0 5 (195902191183878) false).map Grid.toRows)
private def box21995_14_gram355_left : Option (Grid 12) := box21995_14_gram355_leftRows.map Grid.ofRows
private theorem box21995_14_gram355_left_eq : splitChild? row21995Orientation.signs box21995_14_gram355_run0 0 0 0 5 (195902191183878) false = box21995_14_gram355_left := by decide +kernel

private def box21995_14_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram355_run0 0 0 0 5 (195902191183878) true).map Grid.toRows)
private def box21995_14_gram355_right : Option (Grid 12) := box21995_14_gram355_rightRows.map Grid.ofRows
private theorem box21995_14_gram355_right_eq : splitChild? row21995Orientation.signs box21995_14_gram355_run0 0 0 0 5 (195902191183878) true = box21995_14_gram355_right := by decide +kernel

private def box21995_14_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram355_left.bind (run row21995Orientation.signs 32 0x21a7a187a16461b2a2b1a891a271a6b071baa087a1b5a194a094a164a064a5b3a2b380b340b1a6b091b061b0b690b4609460b7207120b310a3b8a08790838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram356_run0 : Option (Grid 12) := box21995_14_gram356_run0Rows.map Grid.ofRows
private theorem box21995_14_gram356_run0_eq : (box21995_14_gram355_left.bind (run row21995Orientation.signs 32 0x21a7a187a16461b2a2b1a891a271a6b071baa087a1b5a194a094a164a064a5b3a2b380b340b1a6b091b061b0b690b4609460b7207120b310a3b8a08790838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram356_run0 := by decide +kernel

private def box21995_14_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram356_run0.bind (run row21995Orientation.signs 11 0x21a7a187a16461b2a2b1a891a271a6b071baa087a1b5))).map Grid.toRows)
private def box21995_14_gram356_run32 : Option (Grid 12) := box21995_14_gram356_run32Rows.map Grid.ofRows
private theorem box21995_14_gram356_run32_eq : (box21995_14_gram356_run0.bind (run row21995Orientation.signs 11 0x21a7a187a16461b2a2b1a891a271a6b071baa087a1b5)) = box21995_14_gram356_run32 := by decide +kernel

private theorem box21995_14_gram356_run : box21995_14_gram355_left.bind (run row21995Orientation.signs 43 0x21a7a187a16461b2a2b1a891a271a6b071baa087a1b5a194a094a164a064a5b3a2b380b340b1a6b091b061b0b690b4609460b7207120b310a3b8a08790838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram356_run32 :=
  run_from_eq row21995Orientation.signs 32 11 0x21a7a187a16461b2a2b1a891a271a6b071baa087a1b5a194a094a164a064a5b3a2b380b340b1a6b091b061b0b690b4609460b7207120b310a3b8a08790838053a8b2a0b260b270527532b351b251b051325021505310 box21995_14_gram356_run0_eq (box21995_14_gram356_run32_eq)

def box21995_14_gram356 : Tree 12 := .close 43 0x21a7a187a16461b2a2b1a891a271a6b071baa087a1b5a194a094a164a064a5b3a2b380b340b1a6b091b061b0b690b4609460b7207120b310a3b8a08790838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram356_checked : box21995_14_gram356.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram355_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram356_run (by decide +kernel)

private def box21995_14_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram355_right.bind (run row21995Orientation.signs 32 0x90a4a072a2b140b1a271a2b0a1b0b4a0b460946071baa087a194a094a164a06480b3a8b260b2b7627052b732753240b17621a6b091b061b0b4a0b690b49094607120b3103210a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram357_run0 : Option (Grid 12) := box21995_14_gram357_run0Rows.map Grid.ofRows
private theorem box21995_14_gram357_run0_eq : (box21995_14_gram355_right.bind (run row21995Orientation.signs 32 0x90a4a072a2b140b1a271a2b0a1b0b4a0b460946071baa087a194a094a164a06480b3a8b260b2b7627052b732753240b17621a6b091b061b0b4a0b690b49094607120b3103210a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_14_gram357_run0 := by decide +kernel

private def box21995_14_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram357_run0.bind (run row21995Orientation.signs 23 0x90a4a072a2b140b1a271a2b0a1b0b4a0b460946071baa087a194a094a164a06480b3a8b260b2b7627052b7327532))).map Grid.toRows)
private def box21995_14_gram357_run32 : Option (Grid 12) := box21995_14_gram357_run32Rows.map Grid.ofRows
private theorem box21995_14_gram357_run32_eq : (box21995_14_gram357_run0.bind (run row21995Orientation.signs 23 0x90a4a072a2b140b1a271a2b0a1b0b4a0b460946071baa087a194a094a164a06480b3a8b260b2b7627052b7327532)) = box21995_14_gram357_run32 := by decide +kernel

private theorem box21995_14_gram357_run : box21995_14_gram355_right.bind (run row21995Orientation.signs 55 0x90a4a072a2b140b1a271a2b0a1b0b4a0b460946071baa087a194a094a164a06480b3a8b260b2b7627052b732753240b17621a6b091b061b0b4a0b690b49094607120b3103210a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_14_gram357_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0x90a4a072a2b140b1a271a2b0a1b0b4a0b460946071baa087a194a094a164a06480b3a8b260b2b7627052b732753240b17621a6b091b061b0b4a0b690b49094607120b3103210a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_14_gram357_run0_eq (box21995_14_gram357_run32_eq)

def box21995_14_gram357 : Tree 12 := .close 55 0x90a4a072a2b140b1a271a2b0a1b0b4a0b460946071baa087a194a094a164a06480b3a8b260b2b7627052b732753240b17621a6b091b061b0b4a0b690b49094607120b3103210a087738585b382b380b390838053a8b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_14_gram357_checked : box21995_14_gram357.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram355_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram357_run (by decide +kernel)

def box21995_14_gram355 : Tree 12 := .split 14 0x40b1b690b46060b240b1b690b46060b2b69060b2b6907385b251b051 0 5 (195902191183878) box21995_14_gram356 box21995_14_gram357
private theorem box21995_14_gram355_checked : box21995_14_gram355.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram354_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram355_run box21995_14_gram355_left_eq box21995_14_gram355_right_eq box21995_14_gram356_checked box21995_14_gram357_checked

private def box21995_14_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram354_right.bind (run row21995Orientation.signs 14 0x40b1b46040b1b690b46060b240b1b690b46060b2b6907385b251b051))).map Grid.toRows)
private def box21995_14_gram358_run0 : Option (Grid 12) := box21995_14_gram358_run0Rows.map Grid.ofRows
private theorem box21995_14_gram358_run0_eq : (box21995_14_gram354_right.bind (run row21995Orientation.signs 14 0x40b1b46040b1b690b46060b240b1b690b46060b2b6907385b251b051)) = box21995_14_gram358_run0 := by decide +kernel

private theorem box21995_14_gram358_run : box21995_14_gram354_right.bind (run row21995Orientation.signs 14 0x40b1b46040b1b690b46060b240b1b690b46060b2b6907385b251b051) = box21995_14_gram358_run0 :=
  box21995_14_gram358_run0_eq

private def box21995_14_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram358_run0 0 0 0 5 (195902191183878) false).map Grid.toRows)
private def box21995_14_gram358_left : Option (Grid 12) := box21995_14_gram358_leftRows.map Grid.ofRows
private theorem box21995_14_gram358_left_eq : splitChild? row21995Orientation.signs box21995_14_gram358_run0 0 0 0 5 (195902191183878) false = box21995_14_gram358_left := by decide +kernel

private def box21995_14_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram358_run0 0 0 0 5 (195902191183878) true).map Grid.toRows)
private def box21995_14_gram358_right : Option (Grid 12) := box21995_14_gram358_rightRows.map Grid.ofRows
private theorem box21995_14_gram358_right_eq : splitChild? row21995Orientation.signs box21995_14_gram358_run0 0 0 0 5 (195902191183878) true = box21995_14_gram358_right := by decide +kernel

private def box21995_14_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram358_left.bind (run row21995Orientation.signs 32 0x90a49083a072a2b140b1b471a271b721a1b0b4a0b460946074ba71baa087a194a094a164a06498b3a2b380b3a8b261b260b2b76276527052b732753240b1a6b091b0b690b490b46094607120b3103210a3b8a087738585b382b380b390838053a8b265b2a0b260b240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram359_run0 : Option (Grid 12) := box21995_14_gram359_run0Rows.map Grid.ofRows
private theorem box21995_14_gram359_run0_eq : (box21995_14_gram358_left.bind (run row21995Orientation.signs 32 0x90a49083a072a2b140b1b471a271b721a1b0b4a0b460946074ba71baa087a194a094a164a06498b3a2b380b3a8b261b260b2b76276527052b732753240b1a6b091b0b690b490b46094607120b3103210a3b8a087738585b382b380b390838053a8b265b2a0b260b240b1b351b251b051b460325021505310)) = box21995_14_gram359_run0 := by decide +kernel

private def box21995_14_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram359_run0.bind (run row21995Orientation.signs 28 0x90a49083a072a2b140b1b471a271b721a1b0b4a0b460946074ba71baa087a194a094a164a06498b3a2b380b3a8b261b260b2b76276527052))).map Grid.toRows)
private def box21995_14_gram359_run32 : Option (Grid 12) := box21995_14_gram359_run32Rows.map Grid.ofRows
private theorem box21995_14_gram359_run32_eq : (box21995_14_gram359_run0.bind (run row21995Orientation.signs 28 0x90a49083a072a2b140b1b471a271b721a1b0b4a0b460946074ba71baa087a194a094a164a06498b3a2b380b3a8b261b260b2b76276527052)) = box21995_14_gram359_run32 := by decide +kernel

private theorem box21995_14_gram359_run : box21995_14_gram358_left.bind (run row21995Orientation.signs 60 0x90a49083a072a2b140b1b471a271b721a1b0b4a0b460946074ba71baa087a194a094a164a06498b3a2b380b3a8b261b260b2b76276527052b732753240b1a6b091b0b690b490b46094607120b3103210a3b8a087738585b382b380b390838053a8b265b2a0b260b240b1b351b251b051b460325021505310) = box21995_14_gram359_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0x90a49083a072a2b140b1b471a271b721a1b0b4a0b460946074ba71baa087a194a094a164a06498b3a2b380b3a8b261b260b2b76276527052b732753240b1a6b091b0b690b490b46094607120b3103210a3b8a087738585b382b380b390838053a8b265b2a0b260b240b1b351b251b051b460325021505310 box21995_14_gram359_run0_eq (box21995_14_gram359_run32_eq)

def box21995_14_gram359 : Tree 12 := .close 60 0x90a49083a072a2b140b1b471a271b721a1b0b4a0b460946074ba71baa087a194a094a164a06498b3a2b380b3a8b261b260b2b76276527052b732753240b1a6b091b0b690b490b46094607120b3103210a3b8a087738585b382b380b390838053a8b265b2a0b260b240b1b351b251b051b460325021505310
private theorem box21995_14_gram359_checked : box21995_14_gram359.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram358_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram359_run (by decide +kernel)

private def box21995_14_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram358_right.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1b471a271b721a2b0a1b0b4a0a690b46074ba71baa187a087a194a094a164a06480b3a8b261b260b27052b7327532713240b1a6b091b0b690b490b4609460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b2753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram360_run0 : Option (Grid 12) := box21995_14_gram360_run0Rows.map Grid.ofRows
private theorem box21995_14_gram360_run0_eq : (box21995_14_gram358_right.bind (run row21995Orientation.signs 32 0xa06460a2a072a642a2b142b1a0b140b1b471a271b721a2b0a1b0b4a0a690b46074ba71baa187a087a194a094a164a06480b3a8b261b260b27052b7327532713240b1a6b091b0b690b490b4609460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b2753240b1b351b251b051b460325021505310)) = box21995_14_gram360_run0 := by decide +kernel

private def box21995_14_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram360_run0.bind (run row21995Orientation.signs 30 0xa06460a2a072a642a2b142b1a0b140b1b471a271b721a2b0a1b0b4a0a690b46074ba71baa187a087a194a094a164a06480b3a8b261b260b27052b732))).map Grid.toRows)
private def box21995_14_gram360_run32 : Option (Grid 12) := box21995_14_gram360_run32Rows.map Grid.ofRows
private theorem box21995_14_gram360_run32_eq : (box21995_14_gram360_run0.bind (run row21995Orientation.signs 30 0xa06460a2a072a642a2b142b1a0b140b1b471a271b721a2b0a1b0b4a0a690b46074ba71baa187a087a194a094a164a06480b3a8b261b260b27052b732)) = box21995_14_gram360_run32 := by decide +kernel

private theorem box21995_14_gram360_run : box21995_14_gram358_right.bind (run row21995Orientation.signs 62 0xa06460a2a072a642a2b142b1a0b140b1b471a271b721a2b0a1b0b4a0a690b46074ba71baa187a087a194a094a164a06480b3a8b261b260b27052b7327532713240b1a6b091b0b690b490b4609460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b2753240b1b351b251b051b460325021505310) = box21995_14_gram360_run32 :=
  run_from_eq row21995Orientation.signs 32 30 0xa06460a2a072a642a2b142b1a0b140b1b471a271b721a2b0a1b0b4a0a690b46074ba71baa187a087a194a094a164a06480b3a8b261b260b27052b7327532713240b1a6b091b0b690b490b4609460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b2753240b1b351b251b051b460325021505310 box21995_14_gram360_run0_eq (box21995_14_gram360_run32_eq)

def box21995_14_gram360 : Tree 12 := .close 62 0xa06460a2a072a642a2b142b1a0b140b1b471a271b721a2b0a1b0b4a0a690b46074ba71baa187a087a194a094a164a06480b3a8b261b260b27052b7327532713240b1a6b091b0b690b490b4609460b7207120b3103210a087738585b382b380b390838053a8b2a0b260b2753240b1b351b251b051b460325021505310
private theorem box21995_14_gram360_checked : box21995_14_gram360.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram358_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram360_run (by decide +kernel)

def box21995_14_gram358 : Tree 12 := .split 14 0x40b1b46040b1b690b46060b240b1b690b46060b2b6907385b251b051 0 5 (195902191183878) box21995_14_gram359 box21995_14_gram360
private theorem box21995_14_gram358_checked : box21995_14_gram358.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram354_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram358_run box21995_14_gram358_left_eq box21995_14_gram358_right_eq box21995_14_gram359_checked box21995_14_gram360_checked

def box21995_14_gram354 : Tree 12 := .split 6 0x908380537032325021505310 1 11 (112577021793169) box21995_14_gram355 box21995_14_gram358
private theorem box21995_14_gram354_checked : box21995_14_gram354.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram346_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram354_run box21995_14_gram354_left_eq box21995_14_gram354_right_eq box21995_14_gram355_checked box21995_14_gram358_checked

def box21995_14_gram346 : Tree 12 := .split 1 0x98b1 0 5 (193216745072153) box21995_14_gram347 box21995_14_gram354
theorem box21995_14_gram346_checked : box21995_14_gram346.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram330_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram346_run box21995_14_gram346_left_eq box21995_14_gram346_right_eq box21995_14_gram347_checked box21995_14_gram354_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
