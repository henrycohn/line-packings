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
private def box21995_13_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram198_left.bind (run row21995Orientation.signs 3 0x98b3b310b051))).map Grid.toRows)
private def box21995_13_gram199_run0 : Option (Grid 12) := box21995_13_gram199_run0Rows.map Grid.ofRows
private theorem box21995_13_gram199_run0_eq : (box21995_13_gram198_left.bind (run row21995Orientation.signs 3 0x98b3b310b051)) = box21995_13_gram199_run0 := by decide +kernel

private theorem box21995_13_gram199_run : box21995_13_gram198_left.bind (run row21995Orientation.signs 3 0x98b3b310b051) = box21995_13_gram199_run0 :=
  box21995_13_gram199_run0_eq

private def box21995_13_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram199_run0 0 0 0 5 (182108026146858) false).map Grid.toRows)
private def box21995_13_gram199_left : Option (Grid 12) := box21995_13_gram199_leftRows.map Grid.ofRows
private theorem box21995_13_gram199_left_eq : splitChild? row21995Orientation.signs box21995_13_gram199_run0 0 0 0 5 (182108026146858) false = box21995_13_gram199_left := by decide +kernel

private def box21995_13_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram199_run0 0 0 0 5 (182108026146858) true).map Grid.toRows)
private def box21995_13_gram199_right : Option (Grid 12) := box21995_13_gram199_rightRows.map Grid.ofRows
private theorem box21995_13_gram199_right_eq : splitChild? row21995Orientation.signs box21995_13_gram199_run0 0 0 0 5 (182108026146858) true = box21995_13_gram199_right := by decide +kernel

private def box21995_13_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram199_left.bind (run row21995Orientation.signs 5 0x70327120321021505310))).map Grid.toRows)
private def box21995_13_gram200_run0 : Option (Grid 12) := box21995_13_gram200_run0Rows.map Grid.ofRows
private theorem box21995_13_gram200_run0_eq : (box21995_13_gram199_left.bind (run row21995Orientation.signs 5 0x70327120321021505310)) = box21995_13_gram200_run0 := by decide +kernel

private theorem box21995_13_gram200_run : box21995_13_gram199_left.bind (run row21995Orientation.signs 5 0x70327120321021505310) = box21995_13_gram200_run0 :=
  box21995_13_gram200_run0_eq

private def box21995_13_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram200_run0 0 0 1 11 (107004443824065) false).map Grid.toRows)
private def box21995_13_gram200_left : Option (Grid 12) := box21995_13_gram200_leftRows.map Grid.ofRows
private theorem box21995_13_gram200_left_eq : splitChild? row21995Orientation.signs box21995_13_gram200_run0 0 0 1 11 (107004443824065) false = box21995_13_gram200_left := by decide +kernel

private def box21995_13_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram200_run0 0 0 1 11 (107004443824065) true).map Grid.toRows)
private def box21995_13_gram200_right : Option (Grid 12) := box21995_13_gram200_rightRows.map Grid.ofRows
private theorem box21995_13_gram200_right_eq : splitChild? row21995Orientation.signs box21995_13_gram200_run0 0 0 1 11 (107004443824065) true = box21995_13_gram200_right := by decide +kernel

private def box21995_13_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram200_left.bind (run row21995Orientation.signs 19 0x7385753273857532738575327385b69060b27532b690738560b285b382b3b690b310b251b051))).map Grid.toRows)
private def box21995_13_gram201_run0 : Option (Grid 12) := box21995_13_gram201_run0Rows.map Grid.ofRows
private theorem box21995_13_gram201_run0_eq : (box21995_13_gram200_left.bind (run row21995Orientation.signs 19 0x7385753273857532738575327385b69060b27532b690738560b285b382b3b690b310b251b051)) = box21995_13_gram201_run0 := by decide +kernel

private theorem box21995_13_gram201_run : box21995_13_gram200_left.bind (run row21995Orientation.signs 19 0x7385753273857532738575327385b69060b27532b690738560b285b382b3b690b310b251b051) = box21995_13_gram201_run0 :=
  box21995_13_gram201_run0_eq

private def box21995_13_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram201_run0 0 0 0 5 (179422830177986) false).map Grid.toRows)
private def box21995_13_gram201_left : Option (Grid 12) := box21995_13_gram201_leftRows.map Grid.ofRows
private theorem box21995_13_gram201_left_eq : splitChild? row21995Orientation.signs box21995_13_gram201_run0 0 0 0 5 (179422830177986) false = box21995_13_gram201_left := by decide +kernel

private def box21995_13_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram201_run0 0 0 0 5 (179422830177986) true).map Grid.toRows)
private def box21995_13_gram201_right : Option (Grid 12) := box21995_13_gram201_rightRows.map Grid.ofRows
private theorem box21995_13_gram201_right_eq : splitChild? row21995Orientation.signs box21995_13_gram201_run0 0 0 0 5 (179422830177986) true = box21995_13_gram201_right := by decide +kernel

private def box21995_13_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram201_left.bind (run row21995Orientation.signs 32 0x21a7a287a18771b5a16482b3b783b253a8b261b2b3827532a2b182717321a6b0b69071baa0877385a16485b382b380b39083a8b261b260b27052b73275328132a6b0b690b7207120b3103210a187a087738598b385b382b380b3908382538053a8b2a0b260b2705275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram202_run0 : Option (Grid 12) := box21995_13_gram202_run0Rows.map Grid.ofRows
private theorem box21995_13_gram202_run0_eq : (box21995_13_gram201_left.bind (run row21995Orientation.signs 32 0x21a7a287a18771b5a16482b3b783b253a8b261b2b3827532a2b182717321a6b0b69071baa0877385a16485b382b380b39083a8b261b260b27052b73275328132a6b0b690b7207120b3103210a187a087738598b385b382b380b3908382538053a8b2a0b260b2705275327132b351b251b051325021505310)) = box21995_13_gram202_run0 := by decide +kernel

private def box21995_13_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram202_run0.bind (run row21995Orientation.signs 28 0x21a7a287a18771b5a16482b3b783b253a8b261b2b3827532a2b182717321a6b0b69071baa0877385a16485b382b380b39083a8b261b260b2))).map Grid.toRows)
private def box21995_13_gram202_run32 : Option (Grid 12) := box21995_13_gram202_run32Rows.map Grid.ofRows
private theorem box21995_13_gram202_run32_eq : (box21995_13_gram202_run0.bind (run row21995Orientation.signs 28 0x21a7a287a18771b5a16482b3b783b253a8b261b2b3827532a2b182717321a6b0b69071baa0877385a16485b382b380b39083a8b261b260b2)) = box21995_13_gram202_run32 := by decide +kernel

private theorem box21995_13_gram202_run : box21995_13_gram201_left.bind (run row21995Orientation.signs 60 0x21a7a287a18771b5a16482b3b783b253a8b261b2b3827532a2b182717321a6b0b69071baa0877385a16485b382b380b39083a8b261b260b27052b73275328132a6b0b690b7207120b3103210a187a087738598b385b382b380b3908382538053a8b2a0b260b2705275327132b351b251b051325021505310) = box21995_13_gram202_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0x21a7a287a18771b5a16482b3b783b253a8b261b2b3827532a2b182717321a6b0b69071baa0877385a16485b382b380b39083a8b261b260b27052b73275328132a6b0b690b7207120b3103210a187a087738598b385b382b380b3908382538053a8b2a0b260b2705275327132b351b251b051325021505310 box21995_13_gram202_run0_eq (box21995_13_gram202_run32_eq)

def box21995_13_gram202 : Tree 12 := .close 60 0x21a7a287a18771b5a16482b3b783b253a8b261b2b3827532a2b182717321a6b0b69071baa0877385a16485b382b380b39083a8b261b260b27052b73275328132a6b0b690b7207120b3103210a187a087738598b385b382b380b3908382538053a8b2a0b260b2705275327132b351b251b051325021505310
private theorem box21995_13_gram202_checked : box21995_13_gram202.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram201_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram202_run (by decide +kernel)

private def box21995_13_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram201_right.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa16461b2b7627652b73281327132a6b0b690b3103210a087738585b382b380b3908382538053a8b265b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram203_run0 : Option (Grid 12) := box21995_13_gram203_run0Rows.map Grid.ofRows
private theorem box21995_13_gram203_run0_eq : (box21995_13_gram201_right.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa16461b2b7627652b73281327132a6b0b690b3103210a087738585b382b380b3908382538053a8b265b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram203_run0 := by decide +kernel

private def box21995_13_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram203_run0.bind (run row21995Orientation.signs 4 0xb283b253b3828271))).map Grid.toRows)
private def box21995_13_gram203_run32 : Option (Grid 12) := box21995_13_gram203_run32Rows.map Grid.ofRows
private theorem box21995_13_gram203_run32_eq : (box21995_13_gram203_run0.bind (run row21995Orientation.signs 4 0xb283b253b3828271)) = box21995_13_gram203_run32 := by decide +kernel

private theorem box21995_13_gram203_run : box21995_13_gram201_right.bind (run row21995Orientation.signs 36 0xb283b253b382827171baa16461b2b7627652b73281327132a6b0b690b3103210a087738585b382b380b3908382538053a8b265b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram203_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xb283b253b382827171baa16461b2b7627652b73281327132a6b0b690b3103210a087738585b382b380b3908382538053a8b265b2a0b260b270527532b351b251b051325021505310 box21995_13_gram203_run0_eq (box21995_13_gram203_run32_eq)

def box21995_13_gram203 : Tree 12 := .close 36 0xb283b253b382827171baa16461b2b7627652b73281327132a6b0b690b3103210a087738585b382b380b3908382538053a8b265b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram203_checked : box21995_13_gram203.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram201_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram203_run (by decide +kernel)

def box21995_13_gram201 : Tree 12 := .split 19 0x7385753273857532738575327385b69060b27532b690738560b285b382b3b690b310b251b051 0 5 (179422830177986) box21995_13_gram202 box21995_13_gram203
private theorem box21995_13_gram201_checked : box21995_13_gram201.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram200_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram201_run box21995_13_gram201_left_eq box21995_13_gram201_right_eq box21995_13_gram202_checked box21995_13_gram203_checked

private def box21995_13_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram200_right.bind (run row21995Orientation.signs 11 0xb690738560b27532b690738585b382b3b310b251b051))).map Grid.toRows)
private def box21995_13_gram204_run0 : Option (Grid 12) := box21995_13_gram204_run0Rows.map Grid.ofRows
private theorem box21995_13_gram204_run0_eq : (box21995_13_gram200_right.bind (run row21995Orientation.signs 11 0xb690738560b27532b690738585b382b3b310b251b051)) = box21995_13_gram204_run0 := by decide +kernel

private theorem box21995_13_gram204_run : box21995_13_gram200_right.bind (run row21995Orientation.signs 11 0xb690738560b27532b690738585b382b3b310b251b051) = box21995_13_gram204_run0 :=
  box21995_13_gram204_run0_eq

private def box21995_13_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram204_run0 0 0 0 5 (179422830177986) false).map Grid.toRows)
private def box21995_13_gram204_left : Option (Grid 12) := box21995_13_gram204_leftRows.map Grid.ofRows
private theorem box21995_13_gram204_left_eq : splitChild? row21995Orientation.signs box21995_13_gram204_run0 0 0 0 5 (179422830177986) false = box21995_13_gram204_left := by decide +kernel

private def box21995_13_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram204_run0 0 0 0 5 (179422830177986) true).map Grid.toRows)
private def box21995_13_gram204_right : Option (Grid 12) := box21995_13_gram204_rightRows.map Grid.ofRows
private theorem box21995_13_gram204_right_eq : splitChild? row21995Orientation.signs box21995_13_gram204_run0 0 0 0 5 (179422830177986) true = box21995_13_gram204_right := by decide +kernel

private def box21995_13_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram204_left.bind (run row21995Orientation.signs 32 0x21a7a287a187a16482b3b253a8b261b2b382a872a2b18271a6b0a1b0b69071baa187a087a164a06482b380b3a8b261b260b27052b732753281327132a6b0b690b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram205_run0 : Option (Grid 12) := box21995_13_gram205_run0Rows.map Grid.ofRows
private theorem box21995_13_gram205_run0_eq : (box21995_13_gram204_left.bind (run row21995Orientation.signs 32 0x21a7a287a187a16482b3b253a8b261b2b382a872a2b18271a6b0a1b0b69071baa187a087a164a06482b380b3a8b261b260b27052b732753281327132a6b0b690b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram205_run0 := by decide +kernel

private def box21995_13_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram205_run0.bind (run row21995Orientation.signs 22 0x21a7a287a187a16482b3b253a8b261b2b382a872a2b18271a6b0a1b0b69071baa187a087a164a06482b380b3))).map Grid.toRows)
private def box21995_13_gram205_run32 : Option (Grid 12) := box21995_13_gram205_run32Rows.map Grid.ofRows
private theorem box21995_13_gram205_run32_eq : (box21995_13_gram205_run0.bind (run row21995Orientation.signs 22 0x21a7a287a187a16482b3b253a8b261b2b382a872a2b18271a6b0a1b0b69071baa187a087a164a06482b380b3)) = box21995_13_gram205_run32 := by decide +kernel

private theorem box21995_13_gram205_run : box21995_13_gram204_left.bind (run row21995Orientation.signs 54 0x21a7a287a187a16482b3b253a8b261b2b382a872a2b18271a6b0a1b0b69071baa187a087a164a06482b380b3a8b261b260b27052b732753281327132a6b0b690b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram205_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0x21a7a287a187a16482b3b253a8b261b2b382a872a2b18271a6b0a1b0b69071baa187a087a164a06482b380b3a8b261b260b27052b732753281327132a6b0b690b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_13_gram205_run0_eq (box21995_13_gram205_run32_eq)

def box21995_13_gram205 : Tree 12 := .close 54 0x21a7a287a187a16482b3b253a8b261b2b382a872a2b18271a6b0a1b0b69071baa187a087a164a06482b380b3a8b261b260b27052b732753281327132a6b0b690b7207120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram205_checked : box21995_13_gram205.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram204_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram205_run (by decide +kernel)

private def box21995_13_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram204_right.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa16482b361b2b7627652b7327532a6b0b69081307120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram206_run0 : Option (Grid 12) := box21995_13_gram206_run0Rows.map Grid.ofRows
private theorem box21995_13_gram206_run0_eq : (box21995_13_gram204_right.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa16482b361b2b7627652b7327532a6b0b69081307120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram206_run0 := by decide +kernel

private def box21995_13_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram206_run0.bind (run row21995Orientation.signs 4 0xb283b253b3828271))).map Grid.toRows)
private def box21995_13_gram206_run32 : Option (Grid 12) := box21995_13_gram206_run32Rows.map Grid.ofRows
private theorem box21995_13_gram206_run32_eq : (box21995_13_gram206_run0.bind (run row21995Orientation.signs 4 0xb283b253b3828271)) = box21995_13_gram206_run32 := by decide +kernel

private theorem box21995_13_gram206_run : box21995_13_gram204_right.bind (run row21995Orientation.signs 36 0xb283b253b382827171baa16482b361b2b7627652b7327532a6b0b69081307120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram206_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xb283b253b382827171baa16482b361b2b7627652b7327532a6b0b69081307120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310 box21995_13_gram206_run0_eq (box21995_13_gram206_run32_eq)

def box21995_13_gram206 : Tree 12 := .close 36 0xb283b253b382827171baa16482b361b2b7627652b7327532a6b0b69081307120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram206_checked : box21995_13_gram206.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram204_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram206_run (by decide +kernel)

def box21995_13_gram204 : Tree 12 := .split 11 0xb690738560b27532b690738585b382b3b310b251b051 0 5 (179422830177986) box21995_13_gram205 box21995_13_gram206
private theorem box21995_13_gram204_checked : box21995_13_gram204.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram200_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram204_run box21995_13_gram204_left_eq box21995_13_gram204_right_eq box21995_13_gram205_checked box21995_13_gram206_checked

def box21995_13_gram200 : Tree 12 := .split 5 0x70327120321021505310 1 11 (107004443824065) box21995_13_gram201 box21995_13_gram204
private theorem box21995_13_gram200_checked : box21995_13_gram200.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram199_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram200_run box21995_13_gram200_left_eq box21995_13_gram200_right_eq box21995_13_gram201_checked box21995_13_gram204_checked

private def box21995_13_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram199_right.bind (run row21995Orientation.signs 6 0x703232109083805321505310))).map Grid.toRows)
private def box21995_13_gram207_run0 : Option (Grid 12) := box21995_13_gram207_run0Rows.map Grid.ofRows
private theorem box21995_13_gram207_run0_eq : (box21995_13_gram199_right.bind (run row21995Orientation.signs 6 0x703232109083805321505310)) = box21995_13_gram207_run0 := by decide +kernel

private theorem box21995_13_gram207_run : box21995_13_gram199_right.bind (run row21995Orientation.signs 6 0x703232109083805321505310) = box21995_13_gram207_run0 :=
  box21995_13_gram207_run0_eq

private def box21995_13_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram207_run0 0 0 1 11 (107004443824065) false).map Grid.toRows)
private def box21995_13_gram207_left : Option (Grid 12) := box21995_13_gram207_leftRows.map Grid.ofRows
private theorem box21995_13_gram207_left_eq : splitChild? row21995Orientation.signs box21995_13_gram207_run0 0 0 1 11 (107004443824065) false = box21995_13_gram207_left := by decide +kernel

private def box21995_13_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram207_run0 0 0 1 11 (107004443824065) true).map Grid.toRows)
private def box21995_13_gram207_right : Option (Grid 12) := box21995_13_gram207_rightRows.map Grid.ofRows
private theorem box21995_13_gram207_right_eq : splitChild? row21995Orientation.signs box21995_13_gram207_run0 0 0 1 11 (107004443824065) true = box21995_13_gram207_right := by decide +kernel

private def box21995_13_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram207_left.bind (run row21995Orientation.signs 13 0xb690738560b27532b690738585b382b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_13_gram208_run0 : Option (Grid 12) := box21995_13_gram208_run0Rows.map Grid.ofRows
private theorem box21995_13_gram208_run0_eq : (box21995_13_gram207_left.bind (run row21995Orientation.signs 13 0xb690738560b27532b690738585b382b360b2b690b310b251b051)) = box21995_13_gram208_run0 := by decide +kernel

private theorem box21995_13_gram208_run : box21995_13_gram207_left.bind (run row21995Orientation.signs 13 0xb690738560b27532b690738585b382b360b2b690b310b251b051) = box21995_13_gram208_run0 :=
  box21995_13_gram208_run0_eq

private def box21995_13_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram208_run0 0 0 0 5 (184793222115729) false).map Grid.toRows)
private def box21995_13_gram208_left : Option (Grid 12) := box21995_13_gram208_leftRows.map Grid.ofRows
private theorem box21995_13_gram208_left_eq : splitChild? row21995Orientation.signs box21995_13_gram208_run0 0 0 0 5 (184793222115729) false = box21995_13_gram208_left := by decide +kernel

private def box21995_13_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram208_run0 0 0 0 5 (184793222115729) true).map Grid.toRows)
private def box21995_13_gram208_right : Option (Grid 12) := box21995_13_gram208_rightRows.map Grid.ofRows
private theorem box21995_13_gram208_right_eq : splitChild? row21995Orientation.signs box21995_13_gram208_run0 0 0 0 5 (184793222115729) true = box21995_13_gram208_right := by decide +kernel

private def box21995_13_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram208_left.bind (run row21995Orientation.signs 29 0xb283b253b382827171baa16461b2b732a6b0b690b7207120a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram209_run0 : Option (Grid 12) := box21995_13_gram209_run0Rows.map Grid.ofRows
private theorem box21995_13_gram209_run0_eq : (box21995_13_gram208_left.bind (run row21995Orientation.signs 29 0xb283b253b382827171baa16461b2b732a6b0b690b7207120a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram209_run0 := by decide +kernel

private theorem box21995_13_gram209_run : box21995_13_gram208_left.bind (run row21995Orientation.signs 29 0xb283b253b382827171baa16461b2b732a6b0b690b7207120a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram209_run0 :=
  box21995_13_gram209_run0_eq

def box21995_13_gram209 : Tree 12 := .close 29 0xb283b253b382827171baa16461b2b732a6b0b690b7207120a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram209_checked : box21995_13_gram209.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram208_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram209_run (by decide +kernel)

private def box21995_13_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram208_right.bind (run row21995Orientation.signs 32 0xb0838073b3828271732171ba7385a16485b3815361b2b762b73275327621a6b061b0b6907120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram210_run0 : Option (Grid 12) := box21995_13_gram210_run0Rows.map Grid.ofRows
private theorem box21995_13_gram210_run0_eq : (box21995_13_gram208_right.bind (run row21995Orientation.signs 32 0xb0838073b3828271732171ba7385a16485b3815361b2b762b73275327621a6b061b0b6907120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram210_run0 := by decide +kernel

private def box21995_13_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram210_run0.bind (run row21995Orientation.signs 7 0xb0838073b3828271732171ba7385))).map Grid.toRows)
private def box21995_13_gram210_run32 : Option (Grid 12) := box21995_13_gram210_run32Rows.map Grid.ofRows
private theorem box21995_13_gram210_run32_eq : (box21995_13_gram210_run0.bind (run row21995Orientation.signs 7 0xb0838073b3828271732171ba7385)) = box21995_13_gram210_run32 := by decide +kernel

private theorem box21995_13_gram210_run : box21995_13_gram208_right.bind (run row21995Orientation.signs 39 0xb0838073b3828271732171ba7385a16485b3815361b2b762b73275327621a6b061b0b6907120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram210_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0xb0838073b3828271732171ba7385a16485b3815361b2b762b73275327621a6b061b0b6907120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_13_gram210_run0_eq (box21995_13_gram210_run32_eq)

def box21995_13_gram210 : Tree 12 := .close 39 0xb0838073b3828271732171ba7385a16485b3815361b2b762b73275327621a6b061b0b6907120b3103210a087738585b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram210_checked : box21995_13_gram210.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram208_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram210_run (by decide +kernel)

def box21995_13_gram208 : Tree 12 := .split 13 0xb690738560b27532b690738585b382b360b2b690b310b251b051 0 5 (184793222115729) box21995_13_gram209 box21995_13_gram210
private theorem box21995_13_gram208_checked : box21995_13_gram208.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram207_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram208_run box21995_13_gram208_left_eq box21995_13_gram208_right_eq box21995_13_gram209_checked box21995_13_gram210_checked

private def box21995_13_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram207_right.bind (run row21995Orientation.signs 13 0xb690738560b27532b690738585b382b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_13_gram211_run0 : Option (Grid 12) := box21995_13_gram211_run0Rows.map Grid.ofRows
private theorem box21995_13_gram211_run0_eq : (box21995_13_gram207_right.bind (run row21995Orientation.signs 13 0xb690738560b27532b690738585b382b360b2b690b310b251b051)) = box21995_13_gram211_run0 := by decide +kernel

private theorem box21995_13_gram211_run : box21995_13_gram207_right.bind (run row21995Orientation.signs 13 0xb690738560b27532b690738585b382b360b2b690b310b251b051) = box21995_13_gram211_run0 :=
  box21995_13_gram211_run0_eq

private def box21995_13_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram211_run0 0 0 0 5 (184793222115729) false).map Grid.toRows)
private def box21995_13_gram211_left : Option (Grid 12) := box21995_13_gram211_leftRows.map Grid.ofRows
private theorem box21995_13_gram211_left_eq : splitChild? row21995Orientation.signs box21995_13_gram211_run0 0 0 0 5 (184793222115729) false = box21995_13_gram211_left := by decide +kernel

private def box21995_13_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram211_run0 0 0 0 5 (184793222115729) true).map Grid.toRows)
private def box21995_13_gram211_right : Option (Grid 12) := box21995_13_gram211_rightRows.map Grid.ofRows
private theorem box21995_13_gram211_right_eq : splitChild? row21995Orientation.signs box21995_13_gram211_run0 0 0 0 5 (184793222115729) true = box21995_13_gram211_right := by decide +kernel

private def box21995_13_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram211_left.bind (run row21995Orientation.signs 32 0xb0838073b38282717321813071baa1877385a16485b361b2b7627652b73275327132a6b0b6907120b3103210a087738585b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram212_run0 : Option (Grid 12) := box21995_13_gram212_run0Rows.map Grid.ofRows
private theorem box21995_13_gram212_run0_eq : (box21995_13_gram211_left.bind (run row21995Orientation.signs 32 0xb0838073b38282717321813071baa1877385a16485b361b2b7627652b73275327132a6b0b6907120b3103210a087738585b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram212_run0 := by decide +kernel

private def box21995_13_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram212_run0.bind (run row21995Orientation.signs 9 0xb0838073b38282717321813071baa1877385))).map Grid.toRows)
private def box21995_13_gram212_run32 : Option (Grid 12) := box21995_13_gram212_run32Rows.map Grid.ofRows
private theorem box21995_13_gram212_run32_eq : (box21995_13_gram212_run0.bind (run row21995Orientation.signs 9 0xb0838073b38282717321813071baa1877385)) = box21995_13_gram212_run32 := by decide +kernel

private theorem box21995_13_gram212_run : box21995_13_gram211_left.bind (run row21995Orientation.signs 41 0xb0838073b38282717321813071baa1877385a16485b361b2b7627652b73275327132a6b0b6907120b3103210a087738585b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram212_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xb0838073b38282717321813071baa1877385a16485b361b2b7627652b73275327132a6b0b6907120b3103210a087738585b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310 box21995_13_gram212_run0_eq (box21995_13_gram212_run32_eq)

def box21995_13_gram212 : Tree 12 := .close 41 0xb0838073b38282717321813071baa1877385a16485b361b2b7627652b73275327132a6b0b6907120b3103210a087738585b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram212_checked : box21995_13_gram212.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram211_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram212_run (by decide +kernel)

private def box21995_13_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram211_right.bind (run row21995Orientation.signs 32 0xb0838073b3828271732171ba7385a16461b2b7627652b7327532a6b0b6907120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram213_run0 : Option (Grid 12) := box21995_13_gram213_run0Rows.map Grid.ofRows
private theorem box21995_13_gram213_run0_eq : (box21995_13_gram211_right.bind (run row21995Orientation.signs 32 0xb0838073b3828271732171ba7385a16461b2b7627652b7327532a6b0b6907120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram213_run0 := by decide +kernel

private def box21995_13_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram213_run0.bind (run row21995Orientation.signs 4 0xb0838073b3828271))).map Grid.toRows)
private def box21995_13_gram213_run32 : Option (Grid 12) := box21995_13_gram213_run32Rows.map Grid.ofRows
private theorem box21995_13_gram213_run32_eq : (box21995_13_gram213_run0.bind (run row21995Orientation.signs 4 0xb0838073b3828271)) = box21995_13_gram213_run32 := by decide +kernel

private theorem box21995_13_gram213_run : box21995_13_gram211_right.bind (run row21995Orientation.signs 36 0xb0838073b3828271732171ba7385a16461b2b7627652b7327532a6b0b6907120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram213_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xb0838073b3828271732171ba7385a16461b2b7627652b7327532a6b0b6907120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310 box21995_13_gram213_run0_eq (box21995_13_gram213_run32_eq)

def box21995_13_gram213 : Tree 12 := .close 36 0xb0838073b3828271732171ba7385a16461b2b7627652b7327532a6b0b6907120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram213_checked : box21995_13_gram213.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram211_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram213_run (by decide +kernel)

def box21995_13_gram211 : Tree 12 := .split 13 0xb690738560b27532b690738585b382b360b2b690b310b251b051 0 5 (184793222115729) box21995_13_gram212 box21995_13_gram213
private theorem box21995_13_gram211_checked : box21995_13_gram211.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram207_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram211_run box21995_13_gram211_left_eq box21995_13_gram211_right_eq box21995_13_gram212_checked box21995_13_gram213_checked

def box21995_13_gram207 : Tree 12 := .split 6 0x703232109083805321505310 1 11 (107004443824065) box21995_13_gram208 box21995_13_gram211
private theorem box21995_13_gram207_checked : box21995_13_gram207.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram199_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram207_run box21995_13_gram207_left_eq box21995_13_gram207_right_eq box21995_13_gram208_checked box21995_13_gram211_checked

def box21995_13_gram199 : Tree 12 := .split 3 0x98b3b310b051 0 5 (182108026146858) box21995_13_gram200 box21995_13_gram207
theorem box21995_13_gram199_checked : box21995_13_gram199.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram198_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram199_run box21995_13_gram199_left_eq box21995_13_gram199_right_eq box21995_13_gram200_checked box21995_13_gram207_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
