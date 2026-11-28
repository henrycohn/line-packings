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
private theorem box21995_14_gram211_run : box21995_14_gram195_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram195_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram195_right

private def box21995_14_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram195_right 0 0 0 5 (182474960625252) false).map Grid.toRows)
private def box21995_14_gram211_left : Option (Grid 12) := box21995_14_gram211_leftRows.map Grid.ofRows
private theorem box21995_14_gram211_left_eq : splitChild? row21995Orientation.signs box21995_14_gram195_right 0 0 0 5 (182474960625252) false = box21995_14_gram211_left := by decide +kernel

private def box21995_14_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram195_right 0 0 0 5 (182474960625252) true).map Grid.toRows)
private def box21995_14_gram211_right : Option (Grid 12) := box21995_14_gram211_rightRows.map Grid.ofRows
private theorem box21995_14_gram211_right_eq : splitChild? row21995Orientation.signs box21995_14_gram195_right 0 0 0 5 (182474960625252) true = box21995_14_gram211_right := by decide +kernel

private def box21995_14_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram211_left.bind (run row21995Orientation.signs 11 0x70527532703271203210738580537032325021505310))).map Grid.toRows)
private def box21995_14_gram212_run0 : Option (Grid 12) := box21995_14_gram212_run0Rows.map Grid.ofRows
private theorem box21995_14_gram212_run0_eq : (box21995_14_gram211_left.bind (run row21995Orientation.signs 11 0x70527532703271203210738580537032325021505310)) = box21995_14_gram212_run0 := by decide +kernel

private theorem box21995_14_gram212_run : box21995_14_gram211_left.bind (run row21995Orientation.signs 11 0x70527532703271203210738580537032325021505310) = box21995_14_gram212_run0 :=
  box21995_14_gram212_run0_eq

private def box21995_14_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram212_run0 0 0 1 11 (101764291530658) false).map Grid.toRows)
private def box21995_14_gram212_left : Option (Grid 12) := box21995_14_gram212_leftRows.map Grid.ofRows
private theorem box21995_14_gram212_left_eq : splitChild? row21995Orientation.signs box21995_14_gram212_run0 0 0 1 11 (101764291530658) false = box21995_14_gram212_left := by decide +kernel

private def box21995_14_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram212_run0 0 0 1 11 (101764291530658) true).map Grid.toRows)
private def box21995_14_gram212_right : Option (Grid 12) := box21995_14_gram212_rightRows.map Grid.ofRows
private theorem box21995_14_gram212_right_eq : splitChild? row21995Orientation.signs box21995_14_gram212_run0 0 0 1 11 (101764291530658) true = box21995_14_gram212_right := by decide +kernel

private def box21995_14_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram212_left.bind (run row21995Orientation.signs 22 0x7385753273857532a6b0b690738560b2b69060b2b690a0879083a8b298b385b382b380b3b310a0b2b251b051))).map Grid.toRows)
private def box21995_14_gram213_run0 : Option (Grid 12) := box21995_14_gram213_run0Rows.map Grid.ofRows
private theorem box21995_14_gram213_run0_eq : (box21995_14_gram212_left.bind (run row21995Orientation.signs 22 0x7385753273857532a6b0b690738560b2b69060b2b690a0879083a8b298b385b382b380b3b310a0b2b251b051)) = box21995_14_gram213_run0 := by decide +kernel

private theorem box21995_14_gram213_run : box21995_14_gram212_left.bind (run row21995Orientation.signs 22 0x7385753273857532a6b0b690738560b2b69060b2b690a0879083a8b298b385b382b380b3b310a0b2b251b051) = box21995_14_gram213_run0 :=
  box21995_14_gram213_run0_eq

private def box21995_14_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram213_run0 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram213_left : Option (Grid 12) := box21995_14_gram213_leftRows.map Grid.ofRows
private theorem box21995_14_gram213_left_eq : splitChild? row21995Orientation.signs box21995_14_gram213_run0 0 0 0 5 (179789514513526) false = box21995_14_gram213_left := by decide +kernel

private def box21995_14_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram213_run0 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram213_right : Option (Grid 12) := box21995_14_gram213_rightRows.map Grid.ofRows
private theorem box21995_14_gram213_right_eq : splitChild? row21995Orientation.signs box21995_14_gram213_run0 0 0 0 5 (179789514513526) true = box21995_14_gram213_right := by decide +kernel

private def box21995_14_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram213_left.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa16461b281328271b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a6b0b6907120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram214_run0 : Option (Grid 12) := box21995_14_gram214_run0Rows.map Grid.ofRows
private theorem box21995_14_gram214_run0_eq : (box21995_14_gram213_left.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa16461b281328271b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a6b0b6907120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310)) = box21995_14_gram214_run0 := by decide +kernel

private def box21995_14_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram214_run0.bind (run row21995Orientation.signs 16 0xb283b253b382827171baa16461b281328271b721a6b0b69071baa087a16480b3))).map Grid.toRows)
private def box21995_14_gram214_run32 : Option (Grid 12) := box21995_14_gram214_run32Rows.map Grid.ofRows
private theorem box21995_14_gram214_run32_eq : (box21995_14_gram214_run0.bind (run row21995Orientation.signs 16 0xb283b253b382827171baa16461b281328271b721a6b0b69071baa087a16480b3)) = box21995_14_gram214_run32 := by decide +kernel

private theorem box21995_14_gram214_run : box21995_14_gram213_left.bind (run row21995Orientation.signs 48 0xb283b253b382827171baa16461b281328271b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a6b0b6907120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310) = box21995_14_gram214_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xb283b253b382827171baa16461b281328271b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a6b0b6907120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310 box21995_14_gram214_run0_eq (box21995_14_gram214_run32_eq)

def box21995_14_gram214 : Tree 12 := .close 48 0xb283b253b382827171baa16461b281328271b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a6b0b6907120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b0517321325021505310
private theorem box21995_14_gram214_checked : box21995_14_gram214.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram213_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram214_run (by decide +kernel)

private def box21995_14_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram213_right.bind (run row21995Orientation.signs 32 0x732171ba73b8a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0b6907120b3103210a187a0877385a16498b385b382b380b390838053a8b261b2a0b260b2705275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram215_run0 : Option (Grid 12) := box21995_14_gram215_run0Rows.map Grid.ofRows
private theorem box21995_14_gram215_run0_eq : (box21995_14_gram213_right.bind (run row21995Orientation.signs 32 0x732171ba73b8a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0b6907120b3103210a187a0877385a16498b385b382b380b390838053a8b261b2a0b260b2705275327132b351b251b051325021505310)) = box21995_14_gram215_run0 := by decide +kernel

private def box21995_14_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram215_run0.bind (run row21995Orientation.signs 16 0x732171ba73b8a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b2))).map Grid.toRows)
private def box21995_14_gram215_run32 : Option (Grid 12) := box21995_14_gram215_run32Rows.map Grid.ofRows
private theorem box21995_14_gram215_run32_eq : (box21995_14_gram215_run0.bind (run row21995Orientation.signs 16 0x732171ba73b8a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b2)) = box21995_14_gram215_run32 := by decide +kernel

private theorem box21995_14_gram215_run : box21995_14_gram213_right.bind (run row21995Orientation.signs 48 0x732171ba73b8a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0b6907120b3103210a187a0877385a16498b385b382b380b390838053a8b261b2a0b260b2705275327132b351b251b051325021505310) = box21995_14_gram215_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0x732171ba73b8a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0b6907120b3103210a187a0877385a16498b385b382b380b390838053a8b261b2a0b260b2705275327132b351b251b051325021505310 box21995_14_gram215_run0_eq (box21995_14_gram215_run32_eq)

def box21995_14_gram215 : Tree 12 := .close 48 0x732171ba73b8a16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0b6907120b3103210a187a0877385a16498b385b382b380b390838053a8b261b2a0b260b2705275327132b351b251b051325021505310
private theorem box21995_14_gram215_checked : box21995_14_gram215.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram213_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram215_run (by decide +kernel)

def box21995_14_gram213 : Tree 12 := .split 22 0x7385753273857532a6b0b690738560b2b69060b2b690a0879083a8b298b385b382b380b3b310a0b2b251b051 0 5 (179789514513526) box21995_14_gram214 box21995_14_gram215
private theorem box21995_14_gram213_checked : box21995_14_gram213.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram212_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram213_run box21995_14_gram213_left_eq box21995_14_gram213_right_eq box21995_14_gram214_checked box21995_14_gram215_checked

private def box21995_14_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram212_right.bind (run row21995Orientation.signs 8 0xb69098b382b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_14_gram216_run0 : Option (Grid 12) := box21995_14_gram216_run0Rows.map Grid.ofRows
private theorem box21995_14_gram216_run0_eq : (box21995_14_gram212_right.bind (run row21995Orientation.signs 8 0xb69098b382b360b2b690b310b251b051)) = box21995_14_gram216_run0 := by decide +kernel

private theorem box21995_14_gram216_run : box21995_14_gram212_right.bind (run row21995Orientation.signs 8 0xb69098b382b360b2b690b310b251b051) = box21995_14_gram216_run0 :=
  box21995_14_gram216_run0_eq

private def box21995_14_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram216_run0 0 0 0 5 (179789514513526) false).map Grid.toRows)
private def box21995_14_gram216_left : Option (Grid 12) := box21995_14_gram216_leftRows.map Grid.ofRows
private theorem box21995_14_gram216_left_eq : splitChild? row21995Orientation.signs box21995_14_gram216_run0 0 0 0 5 (179789514513526) false = box21995_14_gram216_left := by decide +kernel

private def box21995_14_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram216_run0 0 0 0 5 (179789514513526) true).map Grid.toRows)
private def box21995_14_gram216_right : Option (Grid 12) := box21995_14_gram216_rightRows.map Grid.ofRows
private theorem box21995_14_gram216_right_eq : splitChild? row21995Orientation.signs box21995_14_gram216_run0 0 0 0 5 (179789514513526) true = box21995_14_gram216_right := by decide +kernel

private def box21995_14_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram216_left.bind (run row21995Orientation.signs 32 0xa187a875a16485b3b382a8728132a8b1a5b175b1a2b1a891b781a2718271a6b091b071baa287a187a087a1649083a8b261b2b7327532a2b1a0b1a6b0b690813071baa0877385a16498b385b382b380b39083a8b261b260b27052b7327532a0b1a6b0a1b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram217_run0 : Option (Grid 12) := box21995_14_gram217_run0Rows.map Grid.ofRows
private theorem box21995_14_gram217_run0_eq : (box21995_14_gram216_left.bind (run row21995Orientation.signs 32 0xa187a875a16485b3b382a8728132a8b1a5b175b1a2b1a891b781a2718271a6b091b071baa287a187a087a1649083a8b261b2b7327532a2b1a0b1a6b0b690813071baa0877385a16498b385b382b380b39083a8b261b260b27052b7327532a0b1a6b0a1b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310)) = box21995_14_gram217_run0 := by decide +kernel

private def box21995_14_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram217_run0.bind (run row21995Orientation.signs 32 0xa187a875a16485b3b382a8728132a8b1a5b175b1a2b1a891b781a2718271a6b091b071baa287a187a087a1649083a8b261b2b7327532a2b1a0b1a6b0b690813071baa0877385a16498b385b382b380b39083a8b261b260b2))).map Grid.toRows)
private def box21995_14_gram217_run32 : Option (Grid 12) := box21995_14_gram217_run32Rows.map Grid.ofRows
private theorem box21995_14_gram217_run32_eq : (box21995_14_gram217_run0.bind (run row21995Orientation.signs 32 0xa187a875a16485b3b382a8728132a8b1a5b175b1a2b1a891b781a2718271a6b091b071baa287a187a087a1649083a8b261b2b7327532a2b1a0b1a6b0b690813071baa0877385a16498b385b382b380b39083a8b261b260b2)) = box21995_14_gram217_run32 := by decide +kernel

private def box21995_14_gram217_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram217_run32.bind (run row21995Orientation.signs 12 0xa187a875a16485b3b382a8728132a8b1a5b175b1a2b1a891))).map Grid.toRows)
private def box21995_14_gram217_run64 : Option (Grid 12) := box21995_14_gram217_run64Rows.map Grid.ofRows
private theorem box21995_14_gram217_run64_eq : (box21995_14_gram217_run32.bind (run row21995Orientation.signs 12 0xa187a875a16485b3b382a8728132a8b1a5b175b1a2b1a891)) = box21995_14_gram217_run64 := by decide +kernel

private theorem box21995_14_gram217_run : box21995_14_gram216_left.bind (run row21995Orientation.signs 76 0xa187a875a16485b3b382a8728132a8b1a5b175b1a2b1a891b781a2718271a6b091b071baa287a187a087a1649083a8b261b2b7327532a2b1a0b1a6b0b690813071baa0877385a16498b385b382b380b39083a8b261b260b27052b7327532a0b1a6b0a1b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310) = box21995_14_gram217_run64 :=
  run_from_eq row21995Orientation.signs 32 44 0xa187a875a16485b3b382a8728132a8b1a5b175b1a2b1a891b781a2718271a6b091b071baa287a187a087a1649083a8b261b2b7327532a2b1a0b1a6b0b690813071baa0877385a16498b385b382b380b39083a8b261b260b27052b7327532a0b1a6b0a1b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310 box21995_14_gram217_run0_eq (run_from_eq row21995Orientation.signs 32 12 0xa187a875a16485b3b382a8728132a8b1a5b175b1a2b1a891b781a2718271a6b091b071baa287a187a087a1649083a8b261b2b7327532a2b1a0b1a6b0b690813071baa0877385a16498b385b382b380b39083a8b261b260b2 box21995_14_gram217_run32_eq (box21995_14_gram217_run64_eq))

def box21995_14_gram217 : Tree 12 := .close 76 0xa187a875a16485b3b382a8728132a8b1a5b175b1a2b1a891b781a2718271a6b091b071baa287a187a087a1649083a8b261b2b7327532a2b1a0b1a6b0b690813071baa0877385a16498b385b382b380b39083a8b261b260b27052b7327532a0b1a6b0a1b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310
private theorem box21995_14_gram217_checked : box21995_14_gram217.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram216_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram217_run (by decide +kernel)

private def box21995_14_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram216_right.bind (run row21995Orientation.signs 32 0xa273a253a372a5b1a2b1a371a2717321a3b071ba73b8a287a187a16461b2a0b1a891b721a6b0b69071baa087a16498b380b39083a8b261b260b27052b7327532a0b1a6b0a1b091b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram218_run0 : Option (Grid 12) := box21995_14_gram218_run0Rows.map Grid.ofRows
private theorem box21995_14_gram218_run0_eq : (box21995_14_gram216_right.bind (run row21995Orientation.signs 32 0xa273a253a372a5b1a2b1a371a2717321a3b071ba73b8a287a187a16461b2a0b1a891b721a6b0b69071baa087a16498b380b39083a8b261b260b27052b7327532a0b1a6b0a1b091b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310)) = box21995_14_gram218_run0 := by decide +kernel

private def box21995_14_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram218_run0.bind (run row21995Orientation.signs 30 0xa273a253a372a5b1a2b1a371a2717321a3b071ba73b8a287a187a16461b2a0b1a891b721a6b0b69071baa087a16498b380b39083a8b261b260b27052))).map Grid.toRows)
private def box21995_14_gram218_run32 : Option (Grid 12) := box21995_14_gram218_run32Rows.map Grid.ofRows
private theorem box21995_14_gram218_run32_eq : (box21995_14_gram218_run0.bind (run row21995Orientation.signs 30 0xa273a253a372a5b1a2b1a371a2717321a3b071ba73b8a287a187a16461b2a0b1a891b721a6b0b69071baa087a16498b380b39083a8b261b260b27052)) = box21995_14_gram218_run32 := by decide +kernel

private theorem box21995_14_gram218_run : box21995_14_gram216_right.bind (run row21995Orientation.signs 62 0xa273a253a372a5b1a2b1a371a2717321a3b071ba73b8a287a187a16461b2a0b1a891b721a6b0b69071baa087a16498b380b39083a8b261b260b27052b7327532a0b1a6b0a1b091b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310) = box21995_14_gram218_run32 :=
  run_from_eq row21995Orientation.signs 32 30 0xa273a253a372a5b1a2b1a371a2717321a3b071ba73b8a287a187a16461b2a0b1a891b721a6b0b69071baa087a16498b380b39083a8b261b260b27052b7327532a0b1a6b0a1b091b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310 box21995_14_gram218_run0_eq (box21995_14_gram218_run32_eq)

def box21995_14_gram218 : Tree 12 := .close 62 0xa273a253a372a5b1a2b1a371a2717321a3b071ba73b8a287a187a16461b2a0b1a891b721a6b0b69071baa087a16498b380b39083a8b261b260b27052b7327532a0b1a6b0a1b091b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310
private theorem box21995_14_gram218_checked : box21995_14_gram218.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram216_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram218_run (by decide +kernel)

def box21995_14_gram216 : Tree 12 := .split 8 0xb69098b382b360b2b690b310b251b051 0 5 (179789514513526) box21995_14_gram217 box21995_14_gram218
private theorem box21995_14_gram216_checked : box21995_14_gram216.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram212_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram216_run box21995_14_gram216_left_eq box21995_14_gram216_right_eq box21995_14_gram217_checked box21995_14_gram218_checked

def box21995_14_gram212 : Tree 12 := .split 11 0x70527532703271203210738580537032325021505310 1 11 (101764291530658) box21995_14_gram213 box21995_14_gram216
private theorem box21995_14_gram212_checked : box21995_14_gram212.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram211_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram212_run box21995_14_gram212_left_eq box21995_14_gram212_right_eq box21995_14_gram213_checked box21995_14_gram216_checked

private def box21995_14_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram211_right.bind (run row21995Orientation.signs 9 0x703271203210738580537032325021505310))).map Grid.toRows)
private def box21995_14_gram219_run0 : Option (Grid 12) := box21995_14_gram219_run0Rows.map Grid.ofRows
private theorem box21995_14_gram219_run0_eq : (box21995_14_gram211_right.bind (run row21995Orientation.signs 9 0x703271203210738580537032325021505310)) = box21995_14_gram219_run0 := by decide +kernel

private theorem box21995_14_gram219_run : box21995_14_gram211_right.bind (run row21995Orientation.signs 9 0x703271203210738580537032325021505310) = box21995_14_gram219_run0 :=
  box21995_14_gram219_run0_eq

private def box21995_14_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram219_run0 0 0 1 11 (101764291530658) false).map Grid.toRows)
private def box21995_14_gram219_left : Option (Grid 12) := box21995_14_gram219_leftRows.map Grid.ofRows
private theorem box21995_14_gram219_left_eq : splitChild? row21995Orientation.signs box21995_14_gram219_run0 0 0 1 11 (101764291530658) false = box21995_14_gram219_left := by decide +kernel

private def box21995_14_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram219_run0 0 0 1 11 (101764291530658) true).map Grid.toRows)
private def box21995_14_gram219_right : Option (Grid 12) := box21995_14_gram219_rightRows.map Grid.ofRows
private theorem box21995_14_gram219_right_eq : splitChild? row21995Orientation.signs box21995_14_gram219_run0 0 0 1 11 (101764291530658) true = box21995_14_gram219_right := by decide +kernel

private def box21995_14_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram219_left.bind (run row21995Orientation.signs 14 0xa6b0b69060b2b690a0879083a8b298b382b380b3b310a0b2b251b051))).map Grid.toRows)
private def box21995_14_gram220_run0 : Option (Grid 12) := box21995_14_gram220_run0Rows.map Grid.ofRows
private theorem box21995_14_gram220_run0_eq : (box21995_14_gram219_left.bind (run row21995Orientation.signs 14 0xa6b0b69060b2b690a0879083a8b298b382b380b3b310a0b2b251b051)) = box21995_14_gram220_run0 := by decide +kernel

private theorem box21995_14_gram220_run : box21995_14_gram219_left.bind (run row21995Orientation.signs 14 0xa6b0b69060b2b690a0879083a8b298b382b380b3b310a0b2b251b051) = box21995_14_gram220_run0 :=
  box21995_14_gram220_run0_eq

private def box21995_14_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram220_run0 0 0 0 5 (185160406736977) false).map Grid.toRows)
private def box21995_14_gram220_left : Option (Grid 12) := box21995_14_gram220_leftRows.map Grid.ofRows
private theorem box21995_14_gram220_left_eq : splitChild? row21995Orientation.signs box21995_14_gram220_run0 0 0 0 5 (185160406736977) false = box21995_14_gram220_left := by decide +kernel

private def box21995_14_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram220_run0 0 0 0 5 (185160406736977) true).map Grid.toRows)
private def box21995_14_gram220_right : Option (Grid 12) := box21995_14_gram220_rightRows.map Grid.ofRows
private theorem box21995_14_gram220_right_eq : splitChild? row21995Orientation.signs box21995_14_gram220_run0 0 0 0 5 (185160406736977) true = box21995_14_gram220_right := by decide +kernel

private def box21995_14_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram220_left.bind (run row21995Orientation.signs 32 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b690813071baa087a16482b380b39083a8b261b260b2a0b1a6b0b6907120b310a187a087a16498b382b380b390838053a8b261b2a0b260b27052b73275327132b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram221_run0 : Option (Grid 12) := box21995_14_gram221_run0Rows.map Grid.ofRows
private theorem box21995_14_gram221_run0_eq : (box21995_14_gram220_left.bind (run row21995Orientation.signs 32 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b690813071baa087a16482b380b39083a8b261b260b2a0b1a6b0b6907120b310a187a087a16498b382b380b390838053a8b261b2a0b260b27052b73275327132b351b251b0517321325021505310)) = box21995_14_gram221_run0 := by decide +kernel

private def box21995_14_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram221_run0.bind (run row21995Orientation.signs 18 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b690813071baa087a16482b380b3))).map Grid.toRows)
private def box21995_14_gram221_run32 : Option (Grid 12) := box21995_14_gram221_run32Rows.map Grid.ofRows
private theorem box21995_14_gram221_run32_eq : (box21995_14_gram221_run0.bind (run row21995Orientation.signs 18 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b690813071baa087a16482b380b3)) = box21995_14_gram221_run32 := by decide +kernel

private theorem box21995_14_gram221_run : box21995_14_gram220_left.bind (run row21995Orientation.signs 50 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b690813071baa087a16482b380b39083a8b261b260b2a0b1a6b0b6907120b310a187a087a16498b382b380b390838053a8b261b2a0b260b27052b73275327132b351b251b0517321325021505310) = box21995_14_gram221_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b690813071baa087a16482b380b39083a8b261b260b2a0b1a6b0b6907120b310a187a087a16498b382b380b390838053a8b261b2a0b260b27052b73275327132b351b251b0517321325021505310 box21995_14_gram221_run0_eq (box21995_14_gram221_run32_eq)

def box21995_14_gram221 : Tree 12 := .close 50 0x21a7a287a187a16461b2a8b1a2b1a891a6b0a1b091b0b690813071baa087a16482b380b39083a8b261b260b2a0b1a6b0b6907120b310a187a087a16498b382b380b390838053a8b261b2a0b260b27052b73275327132b351b251b0517321325021505310
private theorem box21995_14_gram221_checked : box21995_14_gram221.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram220_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram221_run (by decide +kernel)

private def box21995_14_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram220_right.bind (run row21995Orientation.signs 32 0x21a7a187a16461b28132a2b1a2718271a821a6b0a1b0b69071baa087a164a2b380b390838253a8b261b260b27052b7327532a6b0b6907120b3103210a3b8a187a087738598b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram222_run0 : Option (Grid 12) := box21995_14_gram222_run0Rows.map Grid.ofRows
private theorem box21995_14_gram222_run0_eq : (box21995_14_gram220_right.bind (run row21995Orientation.signs 32 0x21a7a187a16461b28132a2b1a2718271a821a6b0a1b0b69071baa087a164a2b380b390838253a8b261b260b27052b7327532a6b0b6907120b3103210a3b8a187a087738598b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310)) = box21995_14_gram222_run0 := by decide +kernel

private def box21995_14_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram222_run0.bind (run row21995Orientation.signs 20 0x21a7a187a16461b28132a2b1a2718271a821a6b0a1b0b69071baa087a164a2b380b390838253a8b2))).map Grid.toRows)
private def box21995_14_gram222_run32 : Option (Grid 12) := box21995_14_gram222_run32Rows.map Grid.ofRows
private theorem box21995_14_gram222_run32_eq : (box21995_14_gram222_run0.bind (run row21995Orientation.signs 20 0x21a7a187a16461b28132a2b1a2718271a821a6b0a1b0b69071baa087a164a2b380b390838253a8b2)) = box21995_14_gram222_run32 := by decide +kernel

private theorem box21995_14_gram222_run : box21995_14_gram220_right.bind (run row21995Orientation.signs 52 0x21a7a187a16461b28132a2b1a2718271a821a6b0a1b0b69071baa087a164a2b380b390838253a8b261b260b27052b7327532a6b0b6907120b3103210a3b8a187a087738598b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310) = box21995_14_gram222_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0x21a7a187a16461b28132a2b1a2718271a821a6b0a1b0b69071baa087a164a2b380b390838253a8b261b260b27052b7327532a6b0b6907120b3103210a3b8a187a087738598b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310 box21995_14_gram222_run0_eq (box21995_14_gram222_run32_eq)

def box21995_14_gram222 : Tree 12 := .close 52 0x21a7a187a16461b28132a2b1a2718271a821a6b0a1b0b69071baa087a164a2b380b390838253a8b261b260b27052b7327532a6b0b6907120b3103210a3b8a187a087738598b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310
private theorem box21995_14_gram222_checked : box21995_14_gram222.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram220_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram222_run (by decide +kernel)

def box21995_14_gram220 : Tree 12 := .split 14 0xa6b0b69060b2b690a0879083a8b298b382b380b3b310a0b2b251b051 0 5 (185160406736977) box21995_14_gram221 box21995_14_gram222
private theorem box21995_14_gram220_checked : box21995_14_gram220.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram219_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram220_run box21995_14_gram220_left_eq box21995_14_gram220_right_eq box21995_14_gram221_checked box21995_14_gram222_checked

private def box21995_14_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram219_right.bind (run row21995Orientation.signs 9 0xb69060b2b690908398b382b3b310b251b051))).map Grid.toRows)
private def box21995_14_gram223_run0 : Option (Grid 12) := box21995_14_gram223_run0Rows.map Grid.ofRows
private theorem box21995_14_gram223_run0_eq : (box21995_14_gram219_right.bind (run row21995Orientation.signs 9 0xb69060b2b690908398b382b3b310b251b051)) = box21995_14_gram223_run0 := by decide +kernel

private theorem box21995_14_gram223_run : box21995_14_gram219_right.bind (run row21995Orientation.signs 9 0xb69060b2b690908398b382b3b310b251b051) = box21995_14_gram223_run0 :=
  box21995_14_gram223_run0_eq

private def box21995_14_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram223_run0 0 0 0 5 (185160406736977) false).map Grid.toRows)
private def box21995_14_gram223_left : Option (Grid 12) := box21995_14_gram223_leftRows.map Grid.ofRows
private theorem box21995_14_gram223_left_eq : splitChild? row21995Orientation.signs box21995_14_gram223_run0 0 0 0 5 (185160406736977) false = box21995_14_gram223_left := by decide +kernel

private def box21995_14_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram223_run0 0 0 0 5 (185160406736977) true).map Grid.toRows)
private def box21995_14_gram223_right : Option (Grid 12) := box21995_14_gram223_rightRows.map Grid.ofRows
private theorem box21995_14_gram223_right_eq : splitChild? row21995Orientation.signs box21995_14_gram223_run0 0 0 0 5 (185160406736977) true = box21995_14_gram223_right := by decide +kernel

private def box21995_14_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram223_left.bind (run row21995Orientation.signs 32 0x71baa16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0a1b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310))).map Grid.toRows)
private def box21995_14_gram224_run0 : Option (Grid 12) := box21995_14_gram224_run0Rows.map Grid.ofRows
private theorem box21995_14_gram224_run0_eq : (box21995_14_gram223_left.bind (run row21995Orientation.signs 32 0x71baa16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0a1b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310)) = box21995_14_gram224_run0 := by decide +kernel

private def box21995_14_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram224_run0.bind (run row21995Orientation.signs 14 0x71baa16461b2b721a6b0b69071baa087a16480b39083a8b261b260b2))).map Grid.toRows)
private def box21995_14_gram224_run32 : Option (Grid 12) := box21995_14_gram224_run32Rows.map Grid.ofRows
private theorem box21995_14_gram224_run32_eq : (box21995_14_gram224_run0.bind (run row21995Orientation.signs 14 0x71baa16461b2b721a6b0b69071baa087a16480b39083a8b261b260b2)) = box21995_14_gram224_run32 := by decide +kernel

private theorem box21995_14_gram224_run : box21995_14_gram223_left.bind (run row21995Orientation.signs 46 0x71baa16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0a1b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310) = box21995_14_gram224_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0x71baa16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0a1b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310 box21995_14_gram224_run0_eq (box21995_14_gram224_run32_eq)

def box21995_14_gram224 : Tree 12 := .close 46 0x71baa16461b2b721a6b0b69071baa087a16480b39083a8b261b260b27052b7327532a0b1a6b0a1b0b6907120b3103210a187a087738598b385b382b380b390838053a8b2a0b260b2705275327132b351b251b0517321325021505310
private theorem box21995_14_gram224_checked : box21995_14_gram224.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram223_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram224_run (by decide +kernel)

private def box21995_14_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram223_right.bind (run row21995Orientation.signs 32 0x21a7a287a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06498b380b390838153a8b261b260b27052b732753240b1a6b0b690b4607120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_14_gram225_run0 : Option (Grid 12) := box21995_14_gram225_run0Rows.map Grid.ofRows
private theorem box21995_14_gram225_run0_eq : (box21995_14_gram223_right.bind (run row21995Orientation.signs 32 0x21a7a287a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06498b380b390838153a8b261b260b27052b732753240b1a6b0b690b4607120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_14_gram225_run0 := by decide +kernel

private def box21995_14_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram225_run0.bind (run row21995Orientation.signs 19 0x21a7a287a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06498b380b390838153))).map Grid.toRows)
private def box21995_14_gram225_run32 : Option (Grid 12) := box21995_14_gram225_run32Rows.map Grid.ofRows
private theorem box21995_14_gram225_run32_eq : (box21995_14_gram225_run0.bind (run row21995Orientation.signs 19 0x21a7a287a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06498b380b390838153)) = box21995_14_gram225_run32 := by decide +kernel

private theorem box21995_14_gram225_run : box21995_14_gram223_right.bind (run row21995Orientation.signs 51 0x21a7a287a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06498b380b390838153a8b261b260b27052b732753240b1a6b0b690b4607120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_14_gram225_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0x21a7a287a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06498b380b390838153a8b261b260b27052b732753240b1a6b0b690b4607120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_14_gram225_run0_eq (box21995_14_gram225_run32_eq)

def box21995_14_gram225 : Tree 12 := .close 51 0x21a7a287a16461b2a8b1a2b1a891a6b0a1b091b0b69071baa087a164a06498b380b390838153a8b261b260b27052b732753240b1a6b0b690b4607120b3103210a087738598b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_14_gram225_checked : box21995_14_gram225.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram223_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram225_run (by decide +kernel)

def box21995_14_gram223 : Tree 12 := .split 9 0xb69060b2b690908398b382b3b310b251b051 0 5 (185160406736977) box21995_14_gram224 box21995_14_gram225
private theorem box21995_14_gram223_checked : box21995_14_gram223.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram219_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram223_run box21995_14_gram223_left_eq box21995_14_gram223_right_eq box21995_14_gram224_checked box21995_14_gram225_checked

def box21995_14_gram219 : Tree 12 := .split 9 0x703271203210738580537032325021505310 1 11 (101764291530658) box21995_14_gram220 box21995_14_gram223
private theorem box21995_14_gram219_checked : box21995_14_gram219.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram211_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram219_run box21995_14_gram219_left_eq box21995_14_gram219_right_eq box21995_14_gram220_checked box21995_14_gram223_checked

def box21995_14_gram211 : Tree 12 := .split 0 0x0 0 5 (182474960625252) box21995_14_gram212 box21995_14_gram219
theorem box21995_14_gram211_checked : box21995_14_gram211.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram195_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram211_run box21995_14_gram211_left_eq box21995_14_gram211_right_eq box21995_14_gram212_checked box21995_14_gram219_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
