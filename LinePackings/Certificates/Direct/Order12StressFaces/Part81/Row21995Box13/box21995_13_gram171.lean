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
private theorem box21995_13_gram171_run : box21995_13_gram155_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram155_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram155_right

private def box21995_13_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram155_right 0 0 0 5 (182108026146858) false).map Grid.toRows)
private def box21995_13_gram171_left : Option (Grid 12) := box21995_13_gram171_leftRows.map Grid.ofRows
private theorem box21995_13_gram171_left_eq : splitChild? row21995Orientation.signs box21995_13_gram155_right 0 0 0 5 (182108026146858) false = box21995_13_gram171_left := by decide +kernel

private def box21995_13_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram155_right 0 0 0 5 (182108026146858) true).map Grid.toRows)
private def box21995_13_gram171_right : Option (Grid 12) := box21995_13_gram171_rightRows.map Grid.ofRows
private theorem box21995_13_gram171_right_eq : splitChild? row21995Orientation.signs box21995_13_gram155_right 0 0 0 5 (182108026146858) true = box21995_13_gram171_right := by decide +kernel

private def box21995_13_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram171_left.bind (run row21995Orientation.signs 5 0x70323210805321505310))).map Grid.toRows)
private def box21995_13_gram172_run0 : Option (Grid 12) := box21995_13_gram172_run0Rows.map Grid.ofRows
private theorem box21995_13_gram172_run0_eq : (box21995_13_gram171_left.bind (run row21995Orientation.signs 5 0x70323210805321505310)) = box21995_13_gram172_run0 := by decide +kernel

private theorem box21995_13_gram172_run : box21995_13_gram171_left.bind (run row21995Orientation.signs 5 0x70323210805321505310) = box21995_13_gram172_run0 :=
  box21995_13_gram172_run0_eq

private def box21995_13_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram172_run0 0 0 1 11 (101533950601876) false).map Grid.toRows)
private def box21995_13_gram172_left : Option (Grid 12) := box21995_13_gram172_leftRows.map Grid.ofRows
private theorem box21995_13_gram172_left_eq : splitChild? row21995Orientation.signs box21995_13_gram172_run0 0 0 1 11 (101533950601876) false = box21995_13_gram172_left := by decide +kernel

private def box21995_13_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram172_run0 0 0 1 11 (101533950601876) true).map Grid.toRows)
private def box21995_13_gram172_right : Option (Grid 12) := box21995_13_gram172_rightRows.map Grid.ofRows
private theorem box21995_13_gram172_right_eq : splitChild? row21995Orientation.signs box21995_13_gram172_run0 0 0 1 11 (101533950601876) true = box21995_13_gram172_right := by decide +kernel

private def box21995_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram172_left.bind (run row21995Orientation.signs 19 0x738575327385753273857532b6907385908360b285b1b690813098b382b380b3b310b251b051))).map Grid.toRows)
private def box21995_13_gram173_run0 : Option (Grid 12) := box21995_13_gram173_run0Rows.map Grid.ofRows
private theorem box21995_13_gram173_run0_eq : (box21995_13_gram172_left.bind (run row21995Orientation.signs 19 0x738575327385753273857532b6907385908360b285b1b690813098b382b380b3b310b251b051)) = box21995_13_gram173_run0 := by decide +kernel

private theorem box21995_13_gram173_run : box21995_13_gram172_left.bind (run row21995Orientation.signs 19 0x738575327385753273857532b6907385908360b285b1b690813098b382b380b3b310b251b051) = box21995_13_gram173_run0 :=
  box21995_13_gram173_run0_eq

private def box21995_13_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram173_run0 0 0 0 5 (179422830177986) false).map Grid.toRows)
private def box21995_13_gram173_left : Option (Grid 12) := box21995_13_gram173_leftRows.map Grid.ofRows
private theorem box21995_13_gram173_left_eq : splitChild? row21995Orientation.signs box21995_13_gram173_run0 0 0 0 5 (179422830177986) false = box21995_13_gram173_left := by decide +kernel

private def box21995_13_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram173_run0 0 0 0 5 (179422830177986) true).map Grid.toRows)
private def box21995_13_gram173_right : Option (Grid 12) := box21995_13_gram173_rightRows.map Grid.ofRows
private theorem box21995_13_gram173_right_eq : splitChild? row21995Orientation.signs box21995_13_gram173_run0 0 0 0 5 (179422830177986) true = box21995_13_gram173_right := by decide +kernel

private def box21995_13_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram173_left.bind (run row21995Orientation.signs 32 0xb083b38280328271813071baa16482b361b2b732a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram174_run0 : Option (Grid 12) := box21995_13_gram174_run0Rows.map Grid.ofRows
private theorem box21995_13_gram174_run0_eq : (box21995_13_gram173_left.bind (run row21995Orientation.signs 32 0xb083b38280328271813071baa16482b361b2b732a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram174_run0 := by decide +kernel

private theorem box21995_13_gram174_run : box21995_13_gram173_left.bind (run row21995Orientation.signs 32 0xb083b38280328271813071baa16482b361b2b732a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram174_run0 :=
  box21995_13_gram174_run0_eq

def box21995_13_gram174 : Tree 12 := .close 32 0xb083b38280328271813071baa16482b361b2b732a6b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram174_checked : box21995_13_gram174.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram173_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram174_run (by decide +kernel)

private def box21995_13_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram173_right.bind (run row21995Orientation.signs 32 0xb3828271813071baa16482b380b361b2b762b7327621a6b061b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram175_run0 : Option (Grid 12) := box21995_13_gram175_run0Rows.map Grid.ofRows
private theorem box21995_13_gram175_run0_eq : (box21995_13_gram173_right.bind (run row21995Orientation.signs 32 0xb3828271813071baa16482b380b361b2b762b7327621a6b061b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram175_run0 := by decide +kernel

private def box21995_13_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram175_run0.bind (run row21995Orientation.signs 2 0xb3828271))).map Grid.toRows)
private def box21995_13_gram175_run32 : Option (Grid 12) := box21995_13_gram175_run32Rows.map Grid.ofRows
private theorem box21995_13_gram175_run32_eq : (box21995_13_gram175_run0.bind (run row21995Orientation.signs 2 0xb3828271)) = box21995_13_gram175_run32 := by decide +kernel

private theorem box21995_13_gram175_run : box21995_13_gram173_right.bind (run row21995Orientation.signs 34 0xb3828271813071baa16482b380b361b2b762b7327621a6b061b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram175_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0xb3828271813071baa16482b380b361b2b762b7327621a6b061b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_13_gram175_run0_eq (box21995_13_gram175_run32_eq)

def box21995_13_gram175 : Tree 12 := .close 34 0xb3828271813071baa16482b380b361b2b762b7327621a6b061b0b6907120b3103210a087738585b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram175_checked : box21995_13_gram175.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram173_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram175_run (by decide +kernel)

def box21995_13_gram173 : Tree 12 := .split 19 0x738575327385753273857532b6907385908360b285b1b690813098b382b380b3b310b251b051 0 5 (179422830177986) box21995_13_gram174 box21995_13_gram175
private theorem box21995_13_gram173_checked : box21995_13_gram173.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram172_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram173_run box21995_13_gram173_left_eq box21995_13_gram173_right_eq box21995_13_gram174_checked box21995_13_gram175_checked

private def box21995_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram172_right.bind (run row21995Orientation.signs 14 0x73857532b6908130738598b385b382b380b360b2b690b310b251b051))).map Grid.toRows)
private def box21995_13_gram176_run0 : Option (Grid 12) := box21995_13_gram176_run0Rows.map Grid.ofRows
private theorem box21995_13_gram176_run0_eq : (box21995_13_gram172_right.bind (run row21995Orientation.signs 14 0x73857532b6908130738598b385b382b380b360b2b690b310b251b051)) = box21995_13_gram176_run0 := by decide +kernel

private theorem box21995_13_gram176_run : box21995_13_gram172_right.bind (run row21995Orientation.signs 14 0x73857532b6908130738598b385b382b380b360b2b690b310b251b051) = box21995_13_gram176_run0 :=
  box21995_13_gram176_run0_eq

private def box21995_13_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram176_run0 0 0 0 5 (179422830177986) false).map Grid.toRows)
private def box21995_13_gram176_left : Option (Grid 12) := box21995_13_gram176_leftRows.map Grid.ofRows
private theorem box21995_13_gram176_left_eq : splitChild? row21995Orientation.signs box21995_13_gram176_run0 0 0 0 5 (179422830177986) false = box21995_13_gram176_left := by decide +kernel

private def box21995_13_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram176_run0 0 0 0 5 (179422830177986) true).map Grid.toRows)
private def box21995_13_gram176_right : Option (Grid 12) := box21995_13_gram176_rightRows.map Grid.ofRows
private theorem box21995_13_gram176_right_eq : splitChild? row21995Orientation.signs box21995_13_gram176_run0 0 0 0 5 (179422830177986) true = box21995_13_gram176_right := by decide +kernel

private def box21995_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram176_left.bind (run row21995Orientation.signs 32 0xb18585b3b382853281328271813071baa16482b380b361b2b732a6b0b690b7207120b3103210a087738585b380b390838053a8b2a0b260b27052753282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram177_run0 : Option (Grid 12) := box21995_13_gram177_run0Rows.map Grid.ofRows
private theorem box21995_13_gram177_run0_eq : (box21995_13_gram176_left.bind (run row21995Orientation.signs 32 0xb18585b3b382853281328271813071baa16482b380b361b2b732a6b0b690b7207120b3103210a087738585b380b390838053a8b2a0b260b27052753282b1b351b251b051325021505310)) = box21995_13_gram177_run0 := by decide +kernel

private def box21995_13_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram177_run0.bind (run row21995Orientation.signs 5 0xb18585b3b38285328132))).map Grid.toRows)
private def box21995_13_gram177_run32 : Option (Grid 12) := box21995_13_gram177_run32Rows.map Grid.ofRows
private theorem box21995_13_gram177_run32_eq : (box21995_13_gram177_run0.bind (run row21995Orientation.signs 5 0xb18585b3b38285328132)) = box21995_13_gram177_run32 := by decide +kernel

private theorem box21995_13_gram177_run : box21995_13_gram176_left.bind (run row21995Orientation.signs 37 0xb18585b3b382853281328271813071baa16482b380b361b2b732a6b0b690b7207120b3103210a087738585b380b390838053a8b2a0b260b27052753282b1b351b251b051325021505310) = box21995_13_gram177_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0xb18585b3b382853281328271813071baa16482b380b361b2b732a6b0b690b7207120b3103210a087738585b380b390838053a8b2a0b260b27052753282b1b351b251b051325021505310 box21995_13_gram177_run0_eq (box21995_13_gram177_run32_eq)

def box21995_13_gram177 : Tree 12 := .close 37 0xb18585b3b382853281328271813071baa16482b380b361b2b732a6b0b690b7207120b3103210a087738585b380b390838053a8b2a0b260b27052753282b1b351b251b051325021505310
private theorem box21995_13_gram177_checked : box21995_13_gram177.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram176_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram177_run (by decide +kernel)

private def box21995_13_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram176_right.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa16461b2b7627652b732a6b0b6907120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram178_run0 : Option (Grid 12) := box21995_13_gram178_run0Rows.map Grid.ofRows
private theorem box21995_13_gram178_run0_eq : (box21995_13_gram176_right.bind (run row21995Orientation.signs 32 0xb283b253b382827171baa16461b2b7627652b732a6b0b6907120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram178_run0 := by decide +kernel

private def box21995_13_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram178_run0.bind (run row21995Orientation.signs 1 0xb283))).map Grid.toRows)
private def box21995_13_gram178_run32 : Option (Grid 12) := box21995_13_gram178_run32Rows.map Grid.ofRows
private theorem box21995_13_gram178_run32_eq : (box21995_13_gram178_run0.bind (run row21995Orientation.signs 1 0xb283)) = box21995_13_gram178_run32 := by decide +kernel

private theorem box21995_13_gram178_run : box21995_13_gram176_right.bind (run row21995Orientation.signs 33 0xb283b253b382827171baa16461b2b7627652b732a6b0b6907120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram178_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xb283b253b382827171baa16461b2b7627652b732a6b0b6907120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310 box21995_13_gram178_run0_eq (box21995_13_gram178_run32_eq)

def box21995_13_gram178 : Tree 12 := .close 33 0xb283b253b382827171baa16461b2b7627652b732a6b0b6907120b3103210a087738585b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram178_checked : box21995_13_gram178.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram176_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram178_run (by decide +kernel)

def box21995_13_gram176 : Tree 12 := .split 14 0x73857532b6908130738598b385b382b380b360b2b690b310b251b051 0 5 (179422830177986) box21995_13_gram177 box21995_13_gram178
private theorem box21995_13_gram176_checked : box21995_13_gram176.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram172_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram176_run box21995_13_gram176_left_eq box21995_13_gram176_right_eq box21995_13_gram177_checked box21995_13_gram178_checked

def box21995_13_gram172 : Tree 12 := .split 5 0x70323210805321505310 1 11 (101533950601876) box21995_13_gram173 box21995_13_gram176
private theorem box21995_13_gram172_checked : box21995_13_gram172.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram171_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram172_run box21995_13_gram172_left_eq box21995_13_gram172_right_eq box21995_13_gram173_checked box21995_13_gram176_checked

private def box21995_13_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram171_right.bind (run row21995Orientation.signs 5 0x70323210805321505310))).map Grid.toRows)
private def box21995_13_gram179_run0 : Option (Grid 12) := box21995_13_gram179_run0Rows.map Grid.ofRows
private theorem box21995_13_gram179_run0_eq : (box21995_13_gram171_right.bind (run row21995Orientation.signs 5 0x70323210805321505310)) = box21995_13_gram179_run0 := by decide +kernel

private theorem box21995_13_gram179_run : box21995_13_gram171_right.bind (run row21995Orientation.signs 5 0x70323210805321505310) = box21995_13_gram179_run0 :=
  box21995_13_gram179_run0_eq

private def box21995_13_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram179_run0 0 0 1 11 (101533950601876) false).map Grid.toRows)
private def box21995_13_gram179_left : Option (Grid 12) := box21995_13_gram179_leftRows.map Grid.ofRows
private theorem box21995_13_gram179_left_eq : splitChild? row21995Orientation.signs box21995_13_gram179_run0 0 0 1 11 (101533950601876) false = box21995_13_gram179_left := by decide +kernel

private def box21995_13_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram179_run0 0 0 1 11 (101533950601876) true).map Grid.toRows)
private def box21995_13_gram179_right : Option (Grid 12) := box21995_13_gram179_rightRows.map Grid.ofRows
private theorem box21995_13_gram179_right_eq : splitChild? row21995Orientation.signs box21995_13_gram179_run0 0 0 1 11 (101533950601876) true = box21995_13_gram179_right := by decide +kernel

private def box21995_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram179_left.bind (run row21995Orientation.signs 11 0xb690a3b89083a8b2738598b385b382b3b310b251b051))).map Grid.toRows)
private def box21995_13_gram180_run0 : Option (Grid 12) := box21995_13_gram180_run0Rows.map Grid.ofRows
private theorem box21995_13_gram180_run0_eq : (box21995_13_gram179_left.bind (run row21995Orientation.signs 11 0xb690a3b89083a8b2738598b385b382b3b310b251b051)) = box21995_13_gram180_run0 := by decide +kernel

private theorem box21995_13_gram180_run : box21995_13_gram179_left.bind (run row21995Orientation.signs 11 0xb690a3b89083a8b2738598b385b382b3b310b251b051) = box21995_13_gram180_run0 :=
  box21995_13_gram180_run0_eq

private def box21995_13_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram180_run0 0 0 0 5 (184793222115729) false).map Grid.toRows)
private def box21995_13_gram180_left : Option (Grid 12) := box21995_13_gram180_leftRows.map Grid.ofRows
private theorem box21995_13_gram180_left_eq : splitChild? row21995Orientation.signs box21995_13_gram180_run0 0 0 0 5 (184793222115729) false = box21995_13_gram180_left := by decide +kernel

private def box21995_13_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram180_run0 0 0 0 5 (184793222115729) true).map Grid.toRows)
private def box21995_13_gram180_right : Option (Grid 12) := box21995_13_gram180_rightRows.map Grid.ofRows
private theorem box21995_13_gram180_right_eq : splitChild? row21995Orientation.signs box21995_13_gram180_run0 0 0 0 5 (184793222115729) true = box21995_13_gram180_right := by decide +kernel

private def box21995_13_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram180_left.bind (run row21995Orientation.signs 32 0xa7b1b7a1b751a1b071baa087a164a8b261b27052b7327532a6b0b690b72071203210a087a1b57385a5b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram181_run0 : Option (Grid 12) := box21995_13_gram181_run0Rows.map Grid.ofRows
private theorem box21995_13_gram181_run0_eq : (box21995_13_gram180_left.bind (run row21995Orientation.signs 32 0xa7b1b7a1b751a1b071baa087a164a8b261b27052b7327532a6b0b690b72071203210a087a1b57385a5b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram181_run0 := by decide +kernel

private def box21995_13_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram181_run0.bind (run row21995Orientation.signs 5 0xa7b1b7a1b751a1b071ba))).map Grid.toRows)
private def box21995_13_gram181_run32 : Option (Grid 12) := box21995_13_gram181_run32Rows.map Grid.ofRows
private theorem box21995_13_gram181_run32_eq : (box21995_13_gram181_run0.bind (run row21995Orientation.signs 5 0xa7b1b7a1b751a1b071ba)) = box21995_13_gram181_run32 := by decide +kernel

private theorem box21995_13_gram181_run : box21995_13_gram180_left.bind (run row21995Orientation.signs 37 0xa7b1b7a1b751a1b071baa087a164a8b261b27052b7327532a6b0b690b72071203210a087a1b57385a5b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram181_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0xa7b1b7a1b751a1b071baa087a164a8b261b27052b7327532a6b0b690b72071203210a087a1b57385a5b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_13_gram181_run0_eq (box21995_13_gram181_run32_eq)

def box21995_13_gram181 : Tree 12 := .close 37 0xa7b1b7a1b751a1b071baa087a164a8b261b27052b7327532a6b0b690b72071203210a087a1b57385a5b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram181_checked : box21995_13_gram181.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram180_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram181_run (by decide +kernel)

private def box21995_13_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram180_right.bind (run row21995Orientation.signs 32 0xa7b1b7a1b751a1b071baa087a164a8b261b2b7627052b7327532a6b0b6907120b3103210a087a1b57385a5b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram182_run0 : Option (Grid 12) := box21995_13_gram182_run0Rows.map Grid.ofRows
private theorem box21995_13_gram182_run0_eq : (box21995_13_gram180_right.bind (run row21995Orientation.signs 32 0xa7b1b7a1b751a1b071baa087a164a8b261b2b7627052b7327532a6b0b6907120b3103210a087a1b57385a5b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram182_run0 := by decide +kernel

private def box21995_13_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram182_run0.bind (run row21995Orientation.signs 6 0xa7b1b7a1b751a1b071baa087))).map Grid.toRows)
private def box21995_13_gram182_run32 : Option (Grid 12) := box21995_13_gram182_run32Rows.map Grid.ofRows
private theorem box21995_13_gram182_run32_eq : (box21995_13_gram182_run0.bind (run row21995Orientation.signs 6 0xa7b1b7a1b751a1b071baa087)) = box21995_13_gram182_run32 := by decide +kernel

private theorem box21995_13_gram182_run : box21995_13_gram180_right.bind (run row21995Orientation.signs 38 0xa7b1b7a1b751a1b071baa087a164a8b261b2b7627052b7327532a6b0b6907120b3103210a087a1b57385a5b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram182_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xa7b1b7a1b751a1b071baa087a164a8b261b2b7627052b7327532a6b0b6907120b3103210a087a1b57385a5b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310 box21995_13_gram182_run0_eq (box21995_13_gram182_run32_eq)

def box21995_13_gram182 : Tree 12 := .close 38 0xa7b1b7a1b751a1b071baa087a164a8b261b2b7627052b7327532a6b0b6907120b3103210a087a1b57385a5b385b382b380b390838053a8b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram182_checked : box21995_13_gram182.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram180_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram182_run (by decide +kernel)

def box21995_13_gram180 : Tree 12 := .split 11 0xb690a3b89083a8b2738598b385b382b3b310b251b051 0 5 (184793222115729) box21995_13_gram181 box21995_13_gram182
private theorem box21995_13_gram180_checked : box21995_13_gram180.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram179_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram180_run box21995_13_gram180_left_eq box21995_13_gram180_right_eq box21995_13_gram181_checked box21995_13_gram182_checked

private def box21995_13_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram179_right.bind (run row21995Orientation.signs 17 0x7385b69060b27532b690908360b2a3b8738598b385b382b3a8b2b690b310b251b051))).map Grid.toRows)
private def box21995_13_gram183_run0 : Option (Grid 12) := box21995_13_gram183_run0Rows.map Grid.ofRows
private theorem box21995_13_gram183_run0_eq : (box21995_13_gram179_right.bind (run row21995Orientation.signs 17 0x7385b69060b27532b690908360b2a3b8738598b385b382b3a8b2b690b310b251b051)) = box21995_13_gram183_run0 := by decide +kernel

private theorem box21995_13_gram183_run : box21995_13_gram179_right.bind (run row21995Orientation.signs 17 0x7385b69060b27532b690908360b2a3b8738598b385b382b3a8b2b690b310b251b051) = box21995_13_gram183_run0 :=
  box21995_13_gram183_run0_eq

private def box21995_13_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram183_run0 0 0 0 5 (184793222115729) false).map Grid.toRows)
private def box21995_13_gram183_left : Option (Grid 12) := box21995_13_gram183_leftRows.map Grid.ofRows
private theorem box21995_13_gram183_left_eq : splitChild? row21995Orientation.signs box21995_13_gram183_run0 0 0 0 5 (184793222115729) false = box21995_13_gram183_left := by decide +kernel

private def box21995_13_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram183_run0 0 0 0 5 (184793222115729) true).map Grid.toRows)
private def box21995_13_gram183_right : Option (Grid 12) := box21995_13_gram183_rightRows.map Grid.ofRows
private theorem box21995_13_gram183_right_eq : splitChild? row21995Orientation.signs box21995_13_gram183_run0 0 0 0 5 (184793222115729) true = box21995_13_gram183_right := by decide +kernel

private def box21995_13_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram183_left.bind (run row21995Orientation.signs 32 0xb753b3827352753275b1b7a18271a1b0813071baa0877385a16485b382b380b3a8b261b2b76276527052b7327532a6b0b6907120b3103210a087a1b57385a5b385b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram184_run0 : Option (Grid 12) := box21995_13_gram184_run0Rows.map Grid.ofRows
private theorem box21995_13_gram184_run0_eq : (box21995_13_gram183_left.bind (run row21995Orientation.signs 32 0xb753b3827352753275b1b7a18271a1b0813071baa0877385a16485b382b380b3a8b261b2b76276527052b7327532a6b0b6907120b3103210a087a1b57385a5b385b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310)) = box21995_13_gram184_run0 := by decide +kernel

private def box21995_13_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram184_run0.bind (run row21995Orientation.signs 17 0xb753b3827352753275b1b7a18271a1b0813071baa0877385a16485b382b380b3a8b2))).map Grid.toRows)
private def box21995_13_gram184_run32 : Option (Grid 12) := box21995_13_gram184_run32Rows.map Grid.ofRows
private theorem box21995_13_gram184_run32_eq : (box21995_13_gram184_run0.bind (run row21995Orientation.signs 17 0xb753b3827352753275b1b7a18271a1b0813071baa0877385a16485b382b380b3a8b2)) = box21995_13_gram184_run32 := by decide +kernel

private theorem box21995_13_gram184_run : box21995_13_gram183_left.bind (run row21995Orientation.signs 49 0xb753b3827352753275b1b7a18271a1b0813071baa0877385a16485b382b380b3a8b261b2b76276527052b7327532a6b0b6907120b3103210a087a1b57385a5b385b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310) = box21995_13_gram184_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xb753b3827352753275b1b7a18271a1b0813071baa0877385a16485b382b380b3a8b261b2b76276527052b7327532a6b0b6907120b3103210a087a1b57385a5b385b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310 box21995_13_gram184_run0_eq (box21995_13_gram184_run32_eq)

def box21995_13_gram184 : Tree 12 := .close 49 0xb753b3827352753275b1b7a18271a1b0813071baa0877385a16485b382b380b3a8b261b2b76276527052b7327532a6b0b6907120b3103210a087a1b57385a5b385b382b380b390838053a8b265b2a0b260b270527532b351b251b051325021505310
private theorem box21995_13_gram184_checked : box21995_13_gram184.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram183_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram184_run (by decide +kernel)

private def box21995_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram183_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a1b071baa087a164a8b261b2b7627652a6b0b6907120a087a1b5a5b3a2b382b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram185_run0 : Option (Grid 12) := box21995_13_gram185_run0Rows.map Grid.ofRows
private theorem box21995_13_gram185_run0_eq : (box21995_13_gram183_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a1b071baa087a164a8b261b2b7627652a6b0b6907120a087a1b5a5b3a2b382b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310)) = box21995_13_gram185_run0 := by decide +kernel

private def box21995_13_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram185_run0.bind (run row21995Orientation.signs 4 0xa072a2b1a0b1a271))).map Grid.toRows)
private def box21995_13_gram185_run32 : Option (Grid 12) := box21995_13_gram185_run32Rows.map Grid.ofRows
private theorem box21995_13_gram185_run32_eq : (box21995_13_gram185_run0.bind (run row21995Orientation.signs 4 0xa072a2b1a0b1a271)) = box21995_13_gram185_run32 := by decide +kernel

private theorem box21995_13_gram185_run : box21995_13_gram183_right.bind (run row21995Orientation.signs 36 0xa072a2b1a0b1a271a1b071baa087a164a8b261b2b7627652a6b0b6907120a087a1b5a5b3a2b382b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310) = box21995_13_gram185_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0xa072a2b1a0b1a271a1b071baa087a164a8b261b2b7627652a6b0b6907120a087a1b5a5b3a2b382b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310 box21995_13_gram185_run0_eq (box21995_13_gram185_run32_eq)

def box21995_13_gram185 : Tree 12 := .close 36 0xa072a2b1a0b1a271a1b071baa087a164a8b261b2b7627652a6b0b6907120a087a1b5a5b3a2b382b380b390838053a8b265b2a0b260b27052b7327532b351b251b051325021505310
private theorem box21995_13_gram185_checked : box21995_13_gram185.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram183_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram185_run (by decide +kernel)

def box21995_13_gram183 : Tree 12 := .split 17 0x7385b69060b27532b690908360b2a3b8738598b385b382b3a8b2b690b310b251b051 0 5 (184793222115729) box21995_13_gram184 box21995_13_gram185
private theorem box21995_13_gram183_checked : box21995_13_gram183.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram179_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram183_run box21995_13_gram183_left_eq box21995_13_gram183_right_eq box21995_13_gram184_checked box21995_13_gram185_checked

def box21995_13_gram179 : Tree 12 := .split 5 0x70323210805321505310 1 11 (101533950601876) box21995_13_gram180 box21995_13_gram183
private theorem box21995_13_gram179_checked : box21995_13_gram179.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram171_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram179_run box21995_13_gram179_left_eq box21995_13_gram179_right_eq box21995_13_gram180_checked box21995_13_gram183_checked

def box21995_13_gram171 : Tree 12 := .split 0 0x0 0 5 (182108026146858) box21995_13_gram172 box21995_13_gram179
theorem box21995_13_gram171_checked : box21995_13_gram171.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram155_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram171_run box21995_13_gram171_left_eq box21995_13_gram171_right_eq box21995_13_gram172_checked box21995_13_gram179_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
