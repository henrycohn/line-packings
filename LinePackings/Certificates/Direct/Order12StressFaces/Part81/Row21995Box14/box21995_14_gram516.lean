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
private def box21995_14_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram504_right.bind (run row21995Orientation.signs 4 0x7385805332505310))).map Grid.toRows)
private def box21995_14_gram516_run0 : Option (Grid 12) := box21995_14_gram516_run0Rows.map Grid.ofRows
private theorem box21995_14_gram516_run0_eq : (box21995_14_gram504_right.bind (run row21995Orientation.signs 4 0x7385805332505310)) = box21995_14_gram516_run0 := by decide +kernel

private theorem box21995_14_gram516_run : box21995_14_gram504_right.bind (run row21995Orientation.signs 4 0x7385805332505310) = box21995_14_gram516_run0 :=
  box21995_14_gram516_run0_eq

private def box21995_14_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram516_run0 0 0 1 11 (131499299752563) false).map Grid.toRows)
private def box21995_14_gram516_left : Option (Grid 12) := box21995_14_gram516_leftRows.map Grid.ofRows
private theorem box21995_14_gram516_left_eq : splitChild? row21995Orientation.signs box21995_14_gram516_run0 0 0 1 11 (131499299752563) false = box21995_14_gram516_left := by decide +kernel

private def box21995_14_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram516_run0 0 0 1 11 (131499299752563) true).map Grid.toRows)
private def box21995_14_gram516_right : Option (Grid 12) := box21995_14_gram516_rightRows.map Grid.ofRows
private theorem box21995_14_gram516_right_eq : splitChild? row21995Orientation.signs box21995_14_gram516_run0 0 0 1 11 (131499299752563) true = box21995_14_gram516_right := by decide +kernel

private def box21995_14_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram516_left.bind (run row21995Orientation.signs 4 0xa1b9908391b0b051))).map Grid.toRows)
private def box21995_14_gram517_run0 : Option (Grid 12) := box21995_14_gram517_run0Rows.map Grid.ofRows
private theorem box21995_14_gram517_run0_eq : (box21995_14_gram516_left.bind (run row21995Orientation.signs 4 0xa1b9908391b0b051)) = box21995_14_gram517_run0 := by decide +kernel

private theorem box21995_14_gram517_run : box21995_14_gram516_left.bind (run row21995Orientation.signs 4 0xa1b9908391b0b051) = box21995_14_gram517_run0 :=
  box21995_14_gram517_run0_eq

private def box21995_14_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram517_run0 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box21995_14_gram517_left : Option (Grid 12) := box21995_14_gram517_leftRows.map Grid.ofRows
private theorem box21995_14_gram517_left_eq : splitChild? row21995Orientation.signs box21995_14_gram517_run0 0 0 0 5 (203958529519055) false = box21995_14_gram517_left := by decide +kernel

private def box21995_14_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram517_run0 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box21995_14_gram517_right : Option (Grid 12) := box21995_14_gram517_rightRows.map Grid.ofRows
private theorem box21995_14_gram517_right_eq : splitChild? row21995Orientation.signs box21995_14_gram517_run0 0 0 0 5 (203958529519055) true = box21995_14_gram517_right := by decide +kernel

private def box21995_14_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram517_left.bind (run row21995Orientation.signs 32 0x60b27052753271324091b6909460738560b275324091b6909460908360b291b0b6907120321097b880b39083b253805360b27032b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_14_gram518_run0 : Option (Grid 12) := box21995_14_gram518_run0Rows.map Grid.ofRows
private theorem box21995_14_gram518_run0_eq : (box21995_14_gram517_left.bind (run row21995Orientation.signs 32 0x60b27052753271324091b6909460738560b275324091b6909460908360b291b0b6907120321097b880b39083b253805360b27032b351b251b051b690325021505310)) = box21995_14_gram518_run0 := by decide +kernel

private def box21995_14_gram518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram518_run0.bind (run row21995Orientation.signs 1 0x60b2))).map Grid.toRows)
private def box21995_14_gram518_run32 : Option (Grid 12) := box21995_14_gram518_run32Rows.map Grid.ofRows
private theorem box21995_14_gram518_run32_eq : (box21995_14_gram518_run0.bind (run row21995Orientation.signs 1 0x60b2)) = box21995_14_gram518_run32 := by decide +kernel

private theorem box21995_14_gram518_run : box21995_14_gram517_left.bind (run row21995Orientation.signs 33 0x60b27052753271324091b6909460738560b275324091b6909460908360b291b0b6907120321097b880b39083b253805360b27032b351b251b051b690325021505310) = box21995_14_gram518_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x60b27052753271324091b6909460738560b275324091b6909460908360b291b0b6907120321097b880b39083b253805360b27032b351b251b051b690325021505310 box21995_14_gram518_run0_eq (box21995_14_gram518_run32_eq)

private def box21995_14_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram518_run32 0 0 1 11 (128796117186935) false).map Grid.toRows)
private def box21995_14_gram518_left : Option (Grid 12) := box21995_14_gram518_leftRows.map Grid.ofRows
private theorem box21995_14_gram518_left_eq : splitChild? row21995Orientation.signs box21995_14_gram518_run32 0 0 1 11 (128796117186935) false = box21995_14_gram518_left := by decide +kernel

private def box21995_14_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram518_run32 0 0 1 11 (128796117186935) true).map Grid.toRows)
private def box21995_14_gram518_right : Option (Grid 12) := box21995_14_gram518_rightRows.map Grid.ofRows
private theorem box21995_14_gram518_right_eq : splitChild? row21995Orientation.signs box21995_14_gram518_run32 0 0 1 11 (128796117186935) true = box21995_14_gram518_right := by decide +kernel

private def box21995_14_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram518_left.bind (run row21995Orientation.signs 32 0xa471a1b074907190974071a970a990a7a097409797a574a5a194a5b37532a5b154b1a0b140b197a1709197817321a9b0b4a0b460946071baa3b8a097a18771a4a194a094a89340b174919781a9b0a3b0a1b0b4a0b460946074ba7194a09460b2a0b140b1a091b4a0b690b460946074baa097a1b460b24091b7819781b690b4609460815360b24091b6909460b7209510a3b9a1b998b385b3b25360b2a091409191b0b6909460b31060b2b251b051))).map Grid.toRows)
private def box21995_14_gram519_run0 : Option (Grid 12) := box21995_14_gram519_run0Rows.map Grid.ofRows
private theorem box21995_14_gram519_run0_eq : (box21995_14_gram518_left.bind (run row21995Orientation.signs 32 0xa471a1b074907190974071a970a990a7a097409797a574a5a194a5b37532a5b154b1a0b140b197a1709197817321a9b0b4a0b460946071baa3b8a097a18771a4a194a094a89340b174919781a9b0a3b0a1b0b4a0b460946074ba7194a09460b2a0b140b1a091b4a0b690b460946074baa097a1b460b24091b7819781b690b4609460815360b24091b6909460b7209510a3b9a1b998b385b3b25360b2a091409191b0b6909460b31060b2b251b051)) = box21995_14_gram519_run0 := by decide +kernel

private def box21995_14_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram519_run0.bind (run row21995Orientation.signs 32 0xa471a1b074907190974071a970a990a7a097409797a574a5a194a5b37532a5b154b1a0b140b197a1709197817321a9b0b4a0b460946071baa3b8a097a18771a4a194a094a89340b174919781a9b0a3b0a1b0b4a0b460946074ba7194a09460b2a0b140b1a091b4a0b690b4609460))).map Grid.toRows)
private def box21995_14_gram519_run32 : Option (Grid 12) := box21995_14_gram519_run32Rows.map Grid.ofRows
private theorem box21995_14_gram519_run32_eq : (box21995_14_gram519_run0.bind (run row21995Orientation.signs 32 0xa471a1b074907190974071a970a990a7a097409797a574a5a194a5b37532a5b154b1a0b140b197a1709197817321a9b0b4a0b460946071baa3b8a097a18771a4a194a094a89340b174919781a9b0a3b0a1b0b4a0b460946074ba7194a09460b2a0b140b1a091b4a0b690b4609460)) = box21995_14_gram519_run32 := by decide +kernel

private def box21995_14_gram519_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram519_run32.bind (run row21995Orientation.signs 23 0xa471a1b074907190974071a970a990a7a097409797a574a5a194a5b37532a5b154b1a0b140b197a1709197817321))).map Grid.toRows)
private def box21995_14_gram519_run64 : Option (Grid 12) := box21995_14_gram519_run64Rows.map Grid.ofRows
private theorem box21995_14_gram519_run64_eq : (box21995_14_gram519_run32.bind (run row21995Orientation.signs 23 0xa471a1b074907190974071a970a990a7a097409797a574a5a194a5b37532a5b154b1a0b140b197a1709197817321)) = box21995_14_gram519_run64 := by decide +kernel

private theorem box21995_14_gram519_run : box21995_14_gram518_left.bind (run row21995Orientation.signs 87 0xa471a1b074907190974071a970a990a7a097409797a574a5a194a5b37532a5b154b1a0b140b197a1709197817321a9b0b4a0b460946071baa3b8a097a18771a4a194a094a89340b174919781a9b0a3b0a1b0b4a0b460946074ba7194a09460b2a0b140b1a091b4a0b690b460946074baa097a1b460b24091b7819781b690b4609460815360b24091b6909460b7209510a3b9a1b998b385b3b25360b2a091409191b0b6909460b31060b2b251b051) = box21995_14_gram519_run64 :=
  run_from_eq row21995Orientation.signs 32 55 0xa471a1b074907190974071a970a990a7a097409797a574a5a194a5b37532a5b154b1a0b140b197a1709197817321a9b0b4a0b460946071baa3b8a097a18771a4a194a094a89340b174919781a9b0a3b0a1b0b4a0b460946074ba7194a09460b2a0b140b1a091b4a0b690b460946074baa097a1b460b24091b7819781b690b4609460815360b24091b6909460b7209510a3b9a1b998b385b3b25360b2a091409191b0b6909460b31060b2b251b051 box21995_14_gram519_run0_eq (run_from_eq row21995Orientation.signs 32 23 0xa471a1b074907190974071a970a990a7a097409797a574a5a194a5b37532a5b154b1a0b140b197a1709197817321a9b0b4a0b460946071baa3b8a097a18771a4a194a094a89340b174919781a9b0a3b0a1b0b4a0b460946074ba7194a09460b2a0b140b1a091b4a0b690b4609460 box21995_14_gram519_run32_eq (box21995_14_gram519_run64_eq))

def box21995_14_gram519 : Tree 12 := .close 87 0xa471a1b074907190974071a970a990a7a097409797a574a5a194a5b37532a5b154b1a0b140b197a1709197817321a9b0b4a0b460946071baa3b8a097a18771a4a194a094a89340b174919781a9b0a3b0a1b0b4a0b460946074ba7194a09460b2a0b140b1a091b4a0b690b460946074baa097a1b460b24091b7819781b690b4609460815360b24091b6909460b7209510a3b9a1b998b385b3b25360b2a091409191b0b6909460b31060b2b251b051
private theorem box21995_14_gram519_checked : box21995_14_gram519.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram518_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram519_run (by decide +kernel)

private def box21995_14_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram518_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa187b7a471a4a194a89374919781a3b0a1b0b4a0b4609460b72074ba70a9a0977194a094a2b3815360b2a0b1a09140919781b690b4609460b72074baa3b9a1b9a09798b385b3b253815360b24091978191b0b690b4609460b720b31098b385b3b25360b24091b351b251b05191b09460))).map Grid.toRows)
private def box21995_14_gram520_run0 : Option (Grid 12) := box21995_14_gram520_run0Rows.map Grid.ofRows
private theorem box21995_14_gram520_run0_eq : (box21995_14_gram518_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa187b7a471a4a194a89374919781a3b0a1b0b4a0b4609460b72074ba70a9a0977194a094a2b3815360b2a0b1a09140919781b690b4609460b72074baa3b9a1b9a09798b385b3b253815360b24091978191b0b690b4609460b720b31098b385b3b25360b24091b351b251b05191b09460)) = box21995_14_gram520_run0 := by decide +kernel

private def box21995_14_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram520_run0.bind (run row21995Orientation.signs 29 0xa072a2b1a0b1a27171baa187b7a471a4a194a89374919781a3b0a1b0b4a0b4609460b72074ba70a9a0977194a094a2b3815360b2a0b1a0914091))).map Grid.toRows)
private def box21995_14_gram520_run32 : Option (Grid 12) := box21995_14_gram520_run32Rows.map Grid.ofRows
private theorem box21995_14_gram520_run32_eq : (box21995_14_gram520_run0.bind (run row21995Orientation.signs 29 0xa072a2b1a0b1a27171baa187b7a471a4a194a89374919781a3b0a1b0b4a0b4609460b72074ba70a9a0977194a094a2b3815360b2a0b1a0914091)) = box21995_14_gram520_run32 := by decide +kernel

private theorem box21995_14_gram520_run : box21995_14_gram518_right.bind (run row21995Orientation.signs 61 0xa072a2b1a0b1a27171baa187b7a471a4a194a89374919781a3b0a1b0b4a0b4609460b72074ba70a9a0977194a094a2b3815360b2a0b1a09140919781b690b4609460b72074baa3b9a1b9a09798b385b3b253815360b24091978191b0b690b4609460b720b31098b385b3b25360b24091b351b251b05191b09460) = box21995_14_gram520_run32 :=
  run_from_eq row21995Orientation.signs 32 29 0xa072a2b1a0b1a27171baa187b7a471a4a194a89374919781a3b0a1b0b4a0b4609460b72074ba70a9a0977194a094a2b3815360b2a0b1a09140919781b690b4609460b72074baa3b9a1b9a09798b385b3b253815360b24091978191b0b690b4609460b720b31098b385b3b25360b24091b351b251b05191b09460 box21995_14_gram520_run0_eq (box21995_14_gram520_run32_eq)

def box21995_14_gram520 : Tree 12 := .close 61 0xa072a2b1a0b1a27171baa187b7a471a4a194a89374919781a3b0a1b0b4a0b4609460b72074ba70a9a0977194a094a2b3815360b2a0b1a09140919781b690b4609460b72074baa3b9a1b9a09798b385b3b253815360b24091978191b0b690b4609460b720b31098b385b3b25360b24091b351b251b05191b09460
private theorem box21995_14_gram520_checked : box21995_14_gram520.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram518_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram520_run (by decide +kernel)

def box21995_14_gram518 : Tree 12 := .split 33 0x60b27052753271324091b6909460738560b275324091b6909460908360b291b0b6907120321097b880b39083b253805360b27032b351b251b051b690325021505310 1 11 (128796117186935) box21995_14_gram519 box21995_14_gram520
private theorem box21995_14_gram518_checked : box21995_14_gram518.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram517_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram518_run box21995_14_gram518_left_eq box21995_14_gram518_right_eq box21995_14_gram519_checked box21995_14_gram520_checked

private def box21995_14_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram517_right.bind (run row21995Orientation.signs 32 0xa352a5b1a2b1a271a3b071baa18771a4a194a1647491a8609460a640b72074ba86b970a9a097a094b75360b2a0914091978161b0b690b4609460a1b97385a16460b275327132409191b061b0b690a69094607385a2b39083815360b27532a09191b0b69071203210a3b9a0b997b8738598b385b380b39083b2538053a0b260b27032b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_14_gram521_run0 : Option (Grid 12) := box21995_14_gram521_run0Rows.map Grid.ofRows
private theorem box21995_14_gram521_run0_eq : (box21995_14_gram517_right.bind (run row21995Orientation.signs 32 0xa352a5b1a2b1a271a3b071baa18771a4a194a1647491a8609460a640b72074ba86b970a9a097a094b75360b2a0914091978161b0b690b4609460a1b97385a16460b275327132409191b061b0b690a69094607385a2b39083815360b27532a09191b0b69071203210a3b9a0b997b8738598b385b380b39083b2538053a0b260b27032b351b251b051b690325021505310)) = box21995_14_gram521_run0 := by decide +kernel

private def box21995_14_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram521_run0.bind (run row21995Orientation.signs 32 0xa352a5b1a2b1a271a3b071baa18771a4a194a1647491a8609460a640b72074ba86b970a9a097a094b75360b2a0914091978161b0b690b4609460a1b97385a16460b275327132409191b061b0b690a690))).map Grid.toRows)
private def box21995_14_gram521_run32 : Option (Grid 12) := box21995_14_gram521_run32Rows.map Grid.ofRows
private theorem box21995_14_gram521_run32_eq : (box21995_14_gram521_run0.bind (run row21995Orientation.signs 32 0xa352a5b1a2b1a271a3b071baa18771a4a194a1647491a8609460a640b72074ba86b970a9a097a094b75360b2a0914091978161b0b690b4609460a1b97385a16460b275327132409191b061b0b690a690)) = box21995_14_gram521_run32 := by decide +kernel

private def box21995_14_gram521_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram521_run32.bind (run row21995Orientation.signs 8 0xa352a5b1a2b1a271a3b071baa18771a4))).map Grid.toRows)
private def box21995_14_gram521_run64 : Option (Grid 12) := box21995_14_gram521_run64Rows.map Grid.ofRows
private theorem box21995_14_gram521_run64_eq : (box21995_14_gram521_run32.bind (run row21995Orientation.signs 8 0xa352a5b1a2b1a271a3b071baa18771a4)) = box21995_14_gram521_run64 := by decide +kernel

private theorem box21995_14_gram521_run : box21995_14_gram517_right.bind (run row21995Orientation.signs 72 0xa352a5b1a2b1a271a3b071baa18771a4a194a1647491a8609460a640b72074ba86b970a9a097a094b75360b2a0914091978161b0b690b4609460a1b97385a16460b275327132409191b061b0b690a69094607385a2b39083815360b27532a09191b0b69071203210a3b9a0b997b8738598b385b380b39083b2538053a0b260b27032b351b251b051b690325021505310) = box21995_14_gram521_run64 :=
  run_from_eq row21995Orientation.signs 32 40 0xa352a5b1a2b1a271a3b071baa18771a4a194a1647491a8609460a640b72074ba86b970a9a097a094b75360b2a0914091978161b0b690b4609460a1b97385a16460b275327132409191b061b0b690a69094607385a2b39083815360b27532a09191b0b69071203210a3b9a0b997b8738598b385b380b39083b2538053a0b260b27032b351b251b051b690325021505310 box21995_14_gram521_run0_eq (run_from_eq row21995Orientation.signs 32 8 0xa352a5b1a2b1a271a3b071baa18771a4a194a1647491a8609460a640b72074ba86b970a9a097a094b75360b2a0914091978161b0b690b4609460a1b97385a16460b275327132409191b061b0b690a690 box21995_14_gram521_run32_eq (box21995_14_gram521_run64_eq))

def box21995_14_gram521 : Tree 12 := .close 72 0xa352a5b1a2b1a271a3b071baa18771a4a194a1647491a8609460a640b72074ba86b970a9a097a094b75360b2a0914091978161b0b690b4609460a1b97385a16460b275327132409191b061b0b690a69094607385a2b39083815360b27532a09191b0b69071203210a3b9a0b997b8738598b385b380b39083b2538053a0b260b27032b351b251b051b690325021505310
private theorem box21995_14_gram521_checked : box21995_14_gram521.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram517_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram521_run (by decide +kernel)

def box21995_14_gram517 : Tree 12 := .split 4 0xa1b9908391b0b051 0 5 (203958529519055) box21995_14_gram518 box21995_14_gram521
private theorem box21995_14_gram517_checked : box21995_14_gram517.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram516_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram517_run box21995_14_gram517_left_eq box21995_14_gram517_right_eq box21995_14_gram518_checked box21995_14_gram521_checked

private def box21995_14_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram516_right.bind (run row21995Orientation.signs 14 0x60b2b690a1b9908360b291b0b69080b9908398b380b3b253b351b051))).map Grid.toRows)
private def box21995_14_gram522_run0 : Option (Grid 12) := box21995_14_gram522_run0Rows.map Grid.ofRows
private theorem box21995_14_gram522_run0_eq : (box21995_14_gram516_right.bind (run row21995Orientation.signs 14 0x60b2b690a1b9908360b291b0b69080b9908398b380b3b253b351b051)) = box21995_14_gram522_run0 := by decide +kernel

private theorem box21995_14_gram522_run : box21995_14_gram516_right.bind (run row21995Orientation.signs 14 0x60b2b690a1b9908360b291b0b69080b9908398b380b3b253b351b051) = box21995_14_gram522_run0 :=
  box21995_14_gram522_run0_eq

private def box21995_14_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram522_run0 0 0 0 5 (203958529519055) false).map Grid.toRows)
private def box21995_14_gram522_left : Option (Grid 12) := box21995_14_gram522_leftRows.map Grid.ofRows
private theorem box21995_14_gram522_left_eq : splitChild? row21995Orientation.signs box21995_14_gram522_run0 0 0 0 5 (203958529519055) false = box21995_14_gram522_left := by decide +kernel

private def box21995_14_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram522_run0 0 0 0 5 (203958529519055) true).map Grid.toRows)
private def box21995_14_gram522_right : Option (Grid 12) := box21995_14_gram522_rightRows.map Grid.ofRows
private theorem box21995_14_gram522_right_eq : splitChild? row21995Orientation.signs box21995_14_gram522_run0 0 0 0 5 (203958529519055) true = box21995_14_gram522_right := by decide +kernel

private def box21995_14_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram522_left.bind (run row21995Orientation.signs 32 0xa09797a5a9757532a5b1a0b197a19781a1947194a164a9b061b0a690946074baa094a06460b24091b690a690b4609460a6409510a1b9a09760b24091a6b091b0b690946097b8908360b2a0914091b78191b0b6909460b720712098b380b39083b25381538053a0b260b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram523_run0 : Option (Grid 12) := box21995_14_gram523_run0Rows.map Grid.ofRows
private theorem box21995_14_gram523_run0_eq : (box21995_14_gram522_left.bind (run row21995Orientation.signs 32 0xa09797a5a9757532a5b1a0b197a19781a1947194a164a9b061b0a690946074baa094a06460b24091b690a690b4609460a6409510a1b9a09760b24091a6b091b0b690946097b8908360b2a0914091b78191b0b6909460b720712098b380b39083b25381538053a0b260b27032b351b251b051325021505310)) = box21995_14_gram523_run0 := by decide +kernel

private def box21995_14_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram523_run0.bind (run row21995Orientation.signs 28 0xa09797a5a9757532a5b1a0b197a19781a1947194a164a9b061b0a690946074baa094a06460b24091b690a690b4609460a6409510a1b9a097))).map Grid.toRows)
private def box21995_14_gram523_run32 : Option (Grid 12) := box21995_14_gram523_run32Rows.map Grid.ofRows
private theorem box21995_14_gram523_run32_eq : (box21995_14_gram523_run0.bind (run row21995Orientation.signs 28 0xa09797a5a9757532a5b1a0b197a19781a1947194a164a9b061b0a690946074baa094a06460b24091b690a690b4609460a6409510a1b9a097)) = box21995_14_gram523_run32 := by decide +kernel

private theorem box21995_14_gram523_run : box21995_14_gram522_left.bind (run row21995Orientation.signs 60 0xa09797a5a9757532a5b1a0b197a19781a1947194a164a9b061b0a690946074baa094a06460b24091b690a690b4609460a6409510a1b9a09760b24091a6b091b0b690946097b8908360b2a0914091b78191b0b6909460b720712098b380b39083b25381538053a0b260b27032b351b251b051325021505310) = box21995_14_gram523_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0xa09797a5a9757532a5b1a0b197a19781a1947194a164a9b061b0a690946074baa094a06460b24091b690a690b4609460a6409510a1b9a09760b24091a6b091b0b690946097b8908360b2a0914091b78191b0b6909460b720712098b380b39083b25381538053a0b260b27032b351b251b051325021505310 box21995_14_gram523_run0_eq (box21995_14_gram523_run32_eq)

def box21995_14_gram523 : Tree 12 := .close 60 0xa09797a5a9757532a5b1a0b197a19781a1947194a164a9b061b0a690946074baa094a06460b24091b690a690b4609460a6409510a1b9a09760b24091a6b091b0b690946097b8908360b2a0914091b78191b0b6909460b720712098b380b39083b25381538053a0b260b27032b351b251b051325021505310
private theorem box21995_14_gram523_checked : box21995_14_gram523.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram522_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram523_run (by decide +kernel)

private def box21995_14_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram522_right.bind (run row21995Orientation.signs 32 0xa97597a475a4a5b154b174919781a9b091b0b4a094a0b4609460951074baa1b971a9a097a194a094a1649083b75360b24091978191b061b0b690a690b490946098b380b39083b253815360b27132a0b1a091409191b0b69094607120321097b8b398738598b385b380b39083b2538053a0b260b275327032b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_14_gram524_run0 : Option (Grid 12) := box21995_14_gram524_run0Rows.map Grid.ofRows
private theorem box21995_14_gram524_run0_eq : (box21995_14_gram522_right.bind (run row21995Orientation.signs 32 0xa97597a475a4a5b154b174919781a9b091b0b4a094a0b4609460951074baa1b971a9a097a194a094a1649083b75360b24091978191b061b0b690a690b490946098b380b39083b253815360b27132a0b1a091409191b0b69094607120321097b8b398738598b385b380b39083b2538053a0b260b275327032b351b251b051b690325021505310)) = box21995_14_gram524_run0 := by decide +kernel

private def box21995_14_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram524_run0.bind (run row21995Orientation.signs 32 0xa97597a475a4a5b154b174919781a9b091b0b4a094a0b4609460951074baa1b971a9a097a194a094a1649083b75360b24091978191b061b0b690a690b490946098b380b39083))).map Grid.toRows)
private def box21995_14_gram524_run32 : Option (Grid 12) := box21995_14_gram524_run32Rows.map Grid.ofRows
private theorem box21995_14_gram524_run32_eq : (box21995_14_gram524_run0.bind (run row21995Orientation.signs 32 0xa97597a475a4a5b154b174919781a9b091b0b4a094a0b4609460951074baa1b971a9a097a194a094a1649083b75360b24091978191b061b0b690a690b490946098b380b39083)) = box21995_14_gram524_run32 := by decide +kernel

private def box21995_14_gram524_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram524_run32.bind (run row21995Orientation.signs 3 0xa97597a475a4))).map Grid.toRows)
private def box21995_14_gram524_run64 : Option (Grid 12) := box21995_14_gram524_run64Rows.map Grid.ofRows
private theorem box21995_14_gram524_run64_eq : (box21995_14_gram524_run32.bind (run row21995Orientation.signs 3 0xa97597a475a4)) = box21995_14_gram524_run64 := by decide +kernel

private theorem box21995_14_gram524_run : box21995_14_gram522_right.bind (run row21995Orientation.signs 67 0xa97597a475a4a5b154b174919781a9b091b0b4a094a0b4609460951074baa1b971a9a097a194a094a1649083b75360b24091978191b061b0b690a690b490946098b380b39083b253815360b27132a0b1a091409191b0b69094607120321097b8b398738598b385b380b39083b2538053a0b260b275327032b351b251b051b690325021505310) = box21995_14_gram524_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0xa97597a475a4a5b154b174919781a9b091b0b4a094a0b4609460951074baa1b971a9a097a194a094a1649083b75360b24091978191b061b0b690a690b490946098b380b39083b253815360b27132a0b1a091409191b0b69094607120321097b8b398738598b385b380b39083b2538053a0b260b275327032b351b251b051b690325021505310 box21995_14_gram524_run0_eq (run_from_eq row21995Orientation.signs 32 3 0xa97597a475a4a5b154b174919781a9b091b0b4a094a0b4609460951074baa1b971a9a097a194a094a1649083b75360b24091978191b061b0b690a690b490946098b380b39083 box21995_14_gram524_run32_eq (box21995_14_gram524_run64_eq))

def box21995_14_gram524 : Tree 12 := .close 67 0xa97597a475a4a5b154b174919781a9b091b0b4a094a0b4609460951074baa1b971a9a097a194a094a1649083b75360b24091978191b061b0b690a690b490946098b380b39083b253815360b27132a0b1a091409191b0b69094607120321097b8b398738598b385b380b39083b2538053a0b260b275327032b351b251b051b690325021505310
private theorem box21995_14_gram524_checked : box21995_14_gram524.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram522_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram524_run (by decide +kernel)

def box21995_14_gram522 : Tree 12 := .split 14 0x60b2b690a1b9908360b291b0b69080b9908398b380b3b253b351b051 0 5 (203958529519055) box21995_14_gram523 box21995_14_gram524
private theorem box21995_14_gram522_checked : box21995_14_gram522.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram516_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram522_run box21995_14_gram522_left_eq box21995_14_gram522_right_eq box21995_14_gram523_checked box21995_14_gram524_checked

def box21995_14_gram516 : Tree 12 := .split 4 0x7385805332505310 1 11 (131499299752563) box21995_14_gram517 box21995_14_gram522
theorem box21995_14_gram516_checked : box21995_14_gram516.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram504_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram516_run box21995_14_gram516_left_eq box21995_14_gram516_right_eq box21995_14_gram517_checked box21995_14_gram522_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
