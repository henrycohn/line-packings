module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.Bounds

/-! # Gram checks for row 21995 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram59_right.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_5_gram75_run0 : Option (Grid 12) := box21995_5_gram75_run0Rows.map Grid.ofRows
private theorem box21995_5_gram75_run0_eq : (box21995_5_gram59_right.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_5_gram75_run0 := by decide +kernel

private theorem box21995_5_gram75_run : box21995_5_gram59_right.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_5_gram75_run0 :=
  box21995_5_gram75_run0_eq

private def box21995_5_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram75_run0 0 0 0 5 (195238138242054) false).map Grid.toRows)
private def box21995_5_gram75_left : Option (Grid 12) := box21995_5_gram75_leftRows.map Grid.ofRows
private theorem box21995_5_gram75_left_eq : splitChild? row21995Orientation.signs box21995_5_gram75_run0 0 0 0 5 (195238138242054) false = box21995_5_gram75_left := by decide +kernel

private def box21995_5_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram75_run0 0 0 0 5 (195238138242054) true).map Grid.toRows)
private def box21995_5_gram75_right : Option (Grid 12) := box21995_5_gram75_rightRows.map Grid.ofRows
private theorem box21995_5_gram75_right_eq : splitChild? row21995Orientation.signs box21995_5_gram75_run0 0 0 0 5 (195238138242054) true = box21995_5_gram75_right := by decide +kernel

private def box21995_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram75_left.bind (run row21995Orientation.signs 3 0x321021505310))).map Grid.toRows)
private def box21995_5_gram76_run0 : Option (Grid 12) := box21995_5_gram76_run0Rows.map Grid.ofRows
private theorem box21995_5_gram76_run0_eq : (box21995_5_gram75_left.bind (run row21995Orientation.signs 3 0x321021505310)) = box21995_5_gram76_run0 := by decide +kernel

private theorem box21995_5_gram76_run : box21995_5_gram75_left.bind (run row21995Orientation.signs 3 0x321021505310) = box21995_5_gram76_run0 :=
  box21995_5_gram76_run0_eq

private def box21995_5_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram76_run0 0 0 1 11 (106649621898197) false).map Grid.toRows)
private def box21995_5_gram76_left : Option (Grid 12) := box21995_5_gram76_leftRows.map Grid.ofRows
private theorem box21995_5_gram76_left_eq : splitChild? row21995Orientation.signs box21995_5_gram76_run0 0 0 1 11 (106649621898197) false = box21995_5_gram76_left := by decide +kernel

private def box21995_5_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram76_run0 0 0 1 11 (106649621898197) true).map Grid.toRows)
private def box21995_5_gram76_right : Option (Grid 12) := box21995_5_gram76_rightRows.map Grid.ofRows
private theorem box21995_5_gram76_right_eq : splitChild? row21995Orientation.signs box21995_5_gram76_run0 0 0 1 11 (106649621898197) true = box21995_5_gram76_right := by decide +kernel

private def box21995_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram76_left.bind (run row21995Orientation.signs 20 0x7385978371537532713273857532738575327385753254b1b460738598b391b0b690b31085b1b051))).map Grid.toRows)
private def box21995_5_gram77_run0 : Option (Grid 12) := box21995_5_gram77_run0Rows.map Grid.ofRows
private theorem box21995_5_gram77_run0_eq : (box21995_5_gram76_left.bind (run row21995Orientation.signs 20 0x7385978371537532713273857532738575327385753254b1b460738598b391b0b690b31085b1b051)) = box21995_5_gram77_run0 := by decide +kernel

private theorem box21995_5_gram77_run : box21995_5_gram76_left.bind (run row21995Orientation.signs 20 0x7385978371537532713273857532738575327385753254b1b460738598b391b0b690b31085b1b051) = box21995_5_gram77_run0 :=
  box21995_5_gram77_run0_eq

private def box21995_5_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram77_run0 0 0 0 5 (189854958073026) false).map Grid.toRows)
private def box21995_5_gram77_left : Option (Grid 12) := box21995_5_gram77_leftRows.map Grid.ofRows
private theorem box21995_5_gram77_left_eq : splitChild? row21995Orientation.signs box21995_5_gram77_run0 0 0 0 5 (189854958073026) false = box21995_5_gram77_left := by decide +kernel

private def box21995_5_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram77_run0 0 0 0 5 (189854958073026) true).map Grid.toRows)
private def box21995_5_gram77_right : Option (Grid 12) := box21995_5_gram77_rightRows.map Grid.ofRows
private theorem box21995_5_gram77_right_eq : splitChild? row21995Orientation.signs box21995_5_gram77_run0 0 0 0 5 (189854958073026) true = box21995_5_gram77_right := by decide +kernel

private def box21995_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram77_left.bind (run row21995Orientation.signs 32 0x51a4a574a174a16471545473745361b243727532713274b142b17491b78154714351a6b043b0b690b46074baa087738580b37053a8b2a0b260b2b7327532713282b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram78_run0 : Option (Grid 12) := box21995_5_gram78_run0Rows.map Grid.ofRows
private theorem box21995_5_gram78_run0_eq : (box21995_5_gram77_left.bind (run row21995Orientation.signs 32 0x51a4a574a174a16471545473745361b243727532713274b142b17491b78154714351a6b043b0b690b46074baa087738580b37053a8b2a0b260b2b7327532713282b1b351b251b051325021505310)) = box21995_5_gram78_run0 := by decide +kernel

private def box21995_5_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram78_run0.bind (run row21995Orientation.signs 7 0x51a4a574a174a164715454737453))).map Grid.toRows)
private def box21995_5_gram78_run32 : Option (Grid 12) := box21995_5_gram78_run32Rows.map Grid.ofRows
private theorem box21995_5_gram78_run32_eq : (box21995_5_gram78_run0.bind (run row21995Orientation.signs 7 0x51a4a574a174a164715454737453)) = box21995_5_gram78_run32 := by decide +kernel

private theorem box21995_5_gram78_run : box21995_5_gram77_left.bind (run row21995Orientation.signs 39 0x51a4a574a174a16471545473745361b243727532713274b142b17491b78154714351a6b043b0b690b46074baa087738580b37053a8b2a0b260b2b7327532713282b1b351b251b051325021505310) = box21995_5_gram78_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x51a4a574a174a16471545473745361b243727532713274b142b17491b78154714351a6b043b0b690b46074baa087738580b37053a8b2a0b260b2b7327532713282b1b351b251b051325021505310 box21995_5_gram78_run0_eq (box21995_5_gram78_run32_eq)

def box21995_5_gram78 : Tree 12 := .close 39 0x51a4a574a174a16471545473745361b243727532713274b142b17491b78154714351a6b043b0b690b46074baa087738580b37053a8b2a0b260b2b7327532713282b1b351b251b051325021505310
private theorem box21995_5_gram78_checked : box21995_5_gram78.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram77_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram78_run (by decide +kernel)

private def box21995_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram77_right.bind (run row21995Orientation.signs 26 0x74909470974074ba97b89083705374b17491b781b741b46074ba98b3805360b2b732713274919781b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram79_run0 : Option (Grid 12) := box21995_5_gram79_run0Rows.map Grid.ofRows
private theorem box21995_5_gram79_run0_eq : (box21995_5_gram77_right.bind (run row21995Orientation.signs 26 0x74909470974074ba97b89083705374b17491b781b741b46074ba98b3805360b2b732713274919781b351b251b051325021505310)) = box21995_5_gram79_run0 := by decide +kernel

private theorem box21995_5_gram79_run : box21995_5_gram77_right.bind (run row21995Orientation.signs 26 0x74909470974074ba97b89083705374b17491b781b741b46074ba98b3805360b2b732713274919781b351b251b051325021505310) = box21995_5_gram79_run0 :=
  box21995_5_gram79_run0_eq

def box21995_5_gram79 : Tree 12 := .close 26 0x74909470974074ba97b89083705374b17491b781b741b46074ba98b3805360b2b732713274919781b351b251b051325021505310
private theorem box21995_5_gram79_checked : box21995_5_gram79.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram77_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram79_run (by decide +kernel)

def box21995_5_gram77 : Tree 12 := .split 20 0x7385978371537532713273857532738575327385753254b1b460738598b391b0b690b31085b1b051 0 5 (189854958073026) box21995_5_gram78 box21995_5_gram79
private theorem box21995_5_gram77_checked : box21995_5_gram77.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram76_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram77_run box21995_5_gram77_left_eq box21995_5_gram77_right_eq box21995_5_gram78_checked box21995_5_gram79_checked

private def box21995_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram76_right.bind (run row21995Orientation.signs 14 0x738575327385753254b1b46073857532b690b720738585b1b251b051))).map Grid.toRows)
private def box21995_5_gram80_run0 : Option (Grid 12) := box21995_5_gram80_run0Rows.map Grid.ofRows
private theorem box21995_5_gram80_run0_eq : (box21995_5_gram76_right.bind (run row21995Orientation.signs 14 0x738575327385753254b1b46073857532b690b720738585b1b251b051)) = box21995_5_gram80_run0 := by decide +kernel

private theorem box21995_5_gram80_run : box21995_5_gram76_right.bind (run row21995Orientation.signs 14 0x738575327385753254b1b46073857532b690b720738585b1b251b051) = box21995_5_gram80_run0 :=
  box21995_5_gram80_run0_eq

private def box21995_5_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram80_run0 0 0 0 5 (189854958073026) false).map Grid.toRows)
private def box21995_5_gram80_left : Option (Grid 12) := box21995_5_gram80_leftRows.map Grid.ofRows
private theorem box21995_5_gram80_left_eq : splitChild? row21995Orientation.signs box21995_5_gram80_run0 0 0 0 5 (189854958073026) false = box21995_5_gram80_left := by decide +kernel

private def box21995_5_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram80_run0 0 0 0 5 (189854958073026) true).map Grid.toRows)
private def box21995_5_gram80_right : Option (Grid 12) := box21995_5_gram80_rightRows.map Grid.ofRows
private theorem box21995_5_gram80_right_eq : splitChild? row21995Orientation.signs box21995_5_gram80_run0 0 0 0 5 (189854958073026) true = box21995_5_gram80_right := by decide +kernel

private def box21995_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram80_left.bind (run row21995Orientation.signs 28 0x91749164745361b2713294715471435143b091b0b690b4609460321074ba97b8738598b360b2b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram81_run0 : Option (Grid 12) := box21995_5_gram81_run0Rows.map Grid.ofRows
private theorem box21995_5_gram81_run0_eq : (box21995_5_gram80_left.bind (run row21995Orientation.signs 28 0x91749164745361b2713294715471435143b091b0b690b4609460321074ba97b8738598b360b2b73275327132b351b251b051325021505310)) = box21995_5_gram81_run0 := by decide +kernel

private theorem box21995_5_gram81_run : box21995_5_gram80_left.bind (run row21995Orientation.signs 28 0x91749164745361b2713294715471435143b091b0b690b4609460321074ba97b8738598b360b2b73275327132b351b251b051325021505310) = box21995_5_gram81_run0 :=
  box21995_5_gram81_run0_eq

def box21995_5_gram81 : Tree 12 := .close 28 0x91749164745361b2713294715471435143b091b0b690b4609460321074ba97b8738598b360b2b73275327132b351b251b051325021505310
private theorem box21995_5_gram81_checked : box21995_5_gram81.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram80_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram81_run (by decide +kernel)

private def box21995_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram80_right.bind (run row21995Orientation.signs 32 0xa197a1949174a1647164745361b243519741762143b091b061b0b690a690946074ba97b8a08798b3908380537053a8b2a0b260b2b7327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram82_run0 : Option (Grid 12) := box21995_5_gram82_run0Rows.map Grid.ofRows
private theorem box21995_5_gram82_run0_eq : (box21995_5_gram80_right.bind (run row21995Orientation.signs 32 0xa197a1949174a1647164745361b243519741762143b091b061b0b690a690946074ba97b8a08798b3908380537053a8b2a0b260b2b7327132b351b251b051325021505310)) = box21995_5_gram82_run0 := by decide +kernel

private def box21995_5_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram82_run0.bind (run row21995Orientation.signs 2 0xa197a194))).map Grid.toRows)
private def box21995_5_gram82_run32 : Option (Grid 12) := box21995_5_gram82_run32Rows.map Grid.ofRows
private theorem box21995_5_gram82_run32_eq : (box21995_5_gram82_run0.bind (run row21995Orientation.signs 2 0xa197a194)) = box21995_5_gram82_run32 := by decide +kernel

private theorem box21995_5_gram82_run : box21995_5_gram80_right.bind (run row21995Orientation.signs 34 0xa197a1949174a1647164745361b243519741762143b091b061b0b690a690946074ba97b8a08798b3908380537053a8b2a0b260b2b7327132b351b251b051325021505310) = box21995_5_gram82_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0xa197a1949174a1647164745361b243519741762143b091b061b0b690a690946074ba97b8a08798b3908380537053a8b2a0b260b2b7327132b351b251b051325021505310 box21995_5_gram82_run0_eq (box21995_5_gram82_run32_eq)

def box21995_5_gram82 : Tree 12 := .close 34 0xa197a1949174a1647164745361b243519741762143b091b061b0b690a690946074ba97b8a08798b3908380537053a8b2a0b260b2b7327132b351b251b051325021505310
private theorem box21995_5_gram82_checked : box21995_5_gram82.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram80_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram82_run (by decide +kernel)

def box21995_5_gram80 : Tree 12 := .split 14 0x738575327385753254b1b46073857532b690b720738585b1b251b051 0 5 (189854958073026) box21995_5_gram81 box21995_5_gram82
private theorem box21995_5_gram80_checked : box21995_5_gram80.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram76_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram80_run box21995_5_gram80_left_eq box21995_5_gram80_right_eq box21995_5_gram81_checked box21995_5_gram82_checked

def box21995_5_gram76 : Tree 12 := .split 3 0x321021505310 1 11 (106649621898197) box21995_5_gram77 box21995_5_gram80
private theorem box21995_5_gram76_checked : box21995_5_gram76.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram75_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram76_run box21995_5_gram76_left_eq box21995_5_gram76_right_eq box21995_5_gram77_checked box21995_5_gram80_checked

private def box21995_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram75_right.bind (run row21995Orientation.signs 9 0x321021533210908321538053325021505310))).map Grid.toRows)
private def box21995_5_gram83_run0 : Option (Grid 12) := box21995_5_gram83_run0Rows.map Grid.ofRows
private theorem box21995_5_gram83_run0_eq : (box21995_5_gram75_right.bind (run row21995Orientation.signs 9 0x321021533210908321538053325021505310)) = box21995_5_gram83_run0 := by decide +kernel

private theorem box21995_5_gram83_run : box21995_5_gram75_right.bind (run row21995Orientation.signs 9 0x321021533210908321538053325021505310) = box21995_5_gram83_run0 :=
  box21995_5_gram83_run0_eq

private def box21995_5_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram83_run0 0 0 1 11 (106649621898197) false).map Grid.toRows)
private def box21995_5_gram83_left : Option (Grid 12) := box21995_5_gram83_leftRows.map Grid.ofRows
private theorem box21995_5_gram83_left_eq : splitChild? row21995Orientation.signs box21995_5_gram83_run0 0 0 1 11 (106649621898197) false = box21995_5_gram83_left := by decide +kernel

private def box21995_5_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram83_run0 0 0 1 11 (106649621898197) true).map Grid.toRows)
private def box21995_5_gram83_right : Option (Grid 12) := box21995_5_gram83_rightRows.map Grid.ofRows
private theorem box21995_5_gram83_right_eq : splitChild? row21995Orientation.signs box21995_5_gram83_run0 0 0 1 11 (106649621898197) true = box21995_5_gram83_right := by decide +kernel

private def box21995_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram83_left.bind (run row21995Orientation.signs 21 0x7385753273857532738554b1b4607532b690a3b873859083a8b27532738598b3825385b1b351b251b051))).map Grid.toRows)
private def box21995_5_gram84_run0 : Option (Grid 12) := box21995_5_gram84_run0Rows.map Grid.ofRows
private theorem box21995_5_gram84_run0_eq : (box21995_5_gram83_left.bind (run row21995Orientation.signs 21 0x7385753273857532738554b1b4607532b690a3b873859083a8b27532738598b3825385b1b351b251b051)) = box21995_5_gram84_run0 := by decide +kernel

private theorem box21995_5_gram84_run : box21995_5_gram83_left.bind (run row21995Orientation.signs 21 0x7385753273857532738554b1b4607532b690a3b873859083a8b27532738598b3825385b1b351b251b051) = box21995_5_gram84_run0 :=
  box21995_5_gram84_run0_eq

private def box21995_5_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram84_run0 0 0 0 5 (200621318411082) false).map Grid.toRows)
private def box21995_5_gram84_left : Option (Grid 12) := box21995_5_gram84_leftRows.map Grid.ofRows
private theorem box21995_5_gram84_left_eq : splitChild? row21995Orientation.signs box21995_5_gram84_run0 0 0 0 5 (200621318411082) false = box21995_5_gram84_left := by decide +kernel

private def box21995_5_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram84_run0 0 0 0 5 (200621318411082) true).map Grid.toRows)
private def box21995_5_gram84_right : Option (Grid 12) := box21995_5_gram84_rightRows.map Grid.ofRows
private theorem box21995_5_gram84_right_eq : splitChild? row21995Orientation.signs box21995_5_gram84_run0 0 0 0 5 (200621318411082) true = box21995_5_gram84_right := by decide +kernel

private def box21995_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram84_left.bind (run row21995Orientation.signs 32 0xb7a4b45374534372753274b154b142b1b7815471b4514351b741734154314231b490b460946074ba7385437571949783908397627652b7327532713274b154b1409192b091b0b4609460b720321074ba738598b390837453805365b260b2b73275327132b3514351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram85_run0 : Option (Grid 12) := box21995_5_gram85_run0Rows.map Grid.ofRows
private theorem box21995_5_gram85_run0_eq : (box21995_5_gram84_left.bind (run row21995Orientation.signs 32 0xb7a4b45374534372753274b154b142b1b7815471b4514351b741734154314231b490b460946074ba7385437571949783908397627652b7327532713274b154b1409192b091b0b4609460b720321074ba738598b390837453805365b260b2b73275327132b3514351b251b051325021505310)) = box21995_5_gram85_run0 := by decide +kernel

private def box21995_5_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram85_run0.bind (run row21995Orientation.signs 25 0xb7a4b45374534372753274b154b142b1b7815471b4514351b741734154314231b490b460946074ba73854375719497839083))).map Grid.toRows)
private def box21995_5_gram85_run32 : Option (Grid 12) := box21995_5_gram85_run32Rows.map Grid.ofRows
private theorem box21995_5_gram85_run32_eq : (box21995_5_gram85_run0.bind (run row21995Orientation.signs 25 0xb7a4b45374534372753274b154b142b1b7815471b4514351b741734154314231b490b460946074ba73854375719497839083)) = box21995_5_gram85_run32 := by decide +kernel

private theorem box21995_5_gram85_run : box21995_5_gram84_left.bind (run row21995Orientation.signs 57 0xb7a4b45374534372753274b154b142b1b7815471b4514351b741734154314231b490b460946074ba7385437571949783908397627652b7327532713274b154b1409192b091b0b4609460b720321074ba738598b390837453805365b260b2b73275327132b3514351b251b051325021505310) = box21995_5_gram85_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0xb7a4b45374534372753274b154b142b1b7815471b4514351b741734154314231b490b460946074ba7385437571949783908397627652b7327532713274b154b1409192b091b0b4609460b720321074ba738598b390837453805365b260b2b73275327132b3514351b251b051325021505310 box21995_5_gram85_run0_eq (box21995_5_gram85_run32_eq)

def box21995_5_gram85 : Tree 12 := .close 57 0xb7a4b45374534372753274b154b142b1b7815471b4514351b741734154314231b490b460946074ba7385437571949783908397627652b7327532713274b154b1409192b091b0b4609460b720321074ba738598b390837453805365b260b2b73275327132b3514351b251b051325021505310
private theorem box21995_5_gram85_checked : box21995_5_gram85.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram84_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram85_run (by decide +kernel)

private def box21995_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram84_right.bind (run row21995Orientation.signs 32 0x71baa18771a4a194a164b732a132713274b1749191b061b0b690a6909460b720321074ba97b8a3b8738585b3a2b3a0b39083b2538053a8b2a3b2a0b2b73275327132703240b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram86_run0 : Option (Grid 12) := box21995_5_gram86_run0Rows.map Grid.ofRows
private theorem box21995_5_gram86_run0_eq : (box21995_5_gram84_right.bind (run row21995Orientation.signs 32 0x71baa18771a4a194a164b732a132713274b1749191b061b0b690a6909460b720321074ba97b8a3b8738585b3a2b3a0b39083b2538053a8b2a3b2a0b2b73275327132703240b1b351b251b051325021505310)) = box21995_5_gram86_run0 := by decide +kernel

private def box21995_5_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram86_run0.bind (run row21995Orientation.signs 9 0x71baa18771a4a194a164b732a132713274b1))).map Grid.toRows)
private def box21995_5_gram86_run32 : Option (Grid 12) := box21995_5_gram86_run32Rows.map Grid.ofRows
private theorem box21995_5_gram86_run32_eq : (box21995_5_gram86_run0.bind (run row21995Orientation.signs 9 0x71baa18771a4a194a164b732a132713274b1)) = box21995_5_gram86_run32 := by decide +kernel

private theorem box21995_5_gram86_run : box21995_5_gram84_right.bind (run row21995Orientation.signs 41 0x71baa18771a4a194a164b732a132713274b1749191b061b0b690a6909460b720321074ba97b8a3b8738585b3a2b3a0b39083b2538053a8b2a3b2a0b2b73275327132703240b1b351b251b051325021505310) = box21995_5_gram86_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0x71baa18771a4a194a164b732a132713274b1749191b061b0b690a6909460b720321074ba97b8a3b8738585b3a2b3a0b39083b2538053a8b2a3b2a0b2b73275327132703240b1b351b251b051325021505310 box21995_5_gram86_run0_eq (box21995_5_gram86_run32_eq)

def box21995_5_gram86 : Tree 12 := .close 41 0x71baa18771a4a194a164b732a132713274b1749191b061b0b690a6909460b720321074ba97b8a3b8738585b3a2b3a0b39083b2538053a8b2a3b2a0b2b73275327132703240b1b351b251b051325021505310
private theorem box21995_5_gram86_checked : box21995_5_gram86.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram84_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram86_run (by decide +kernel)

def box21995_5_gram84 : Tree 12 := .split 21 0x7385753273857532738554b1b4607532b690a3b873859083a8b27532738598b3825385b1b351b251b051 0 5 (200621318411082) box21995_5_gram85 box21995_5_gram86
private theorem box21995_5_gram84_checked : box21995_5_gram84.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram83_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram84_run box21995_5_gram84_left_eq box21995_5_gram84_right_eq box21995_5_gram85_checked box21995_5_gram86_checked

private def box21995_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram83_right.bind (run row21995Orientation.signs 5 0xb460b690738585b1b051))).map Grid.toRows)
private def box21995_5_gram87_run0 : Option (Grid 12) := box21995_5_gram87_run0Rows.map Grid.ofRows
private theorem box21995_5_gram87_run0_eq : (box21995_5_gram83_right.bind (run row21995Orientation.signs 5 0xb460b690738585b1b051)) = box21995_5_gram87_run0 := by decide +kernel

private theorem box21995_5_gram87_run : box21995_5_gram83_right.bind (run row21995Orientation.signs 5 0xb460b690738585b1b051) = box21995_5_gram87_run0 :=
  box21995_5_gram87_run0_eq

private def box21995_5_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram87_run0 0 0 0 5 (200621318411082) false).map Grid.toRows)
private def box21995_5_gram87_left : Option (Grid 12) := box21995_5_gram87_leftRows.map Grid.ofRows
private theorem box21995_5_gram87_left_eq : splitChild? row21995Orientation.signs box21995_5_gram87_run0 0 0 0 5 (200621318411082) false = box21995_5_gram87_left := by decide +kernel

private def box21995_5_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram87_run0 0 0 0 5 (200621318411082) true).map Grid.toRows)
private def box21995_5_gram87_right : Option (Grid 12) := box21995_5_gram87_rightRows.map Grid.ofRows
private theorem box21995_5_gram87_right_eq : splitChild? row21995Orientation.signs box21995_5_gram87_run0 0 0 0 5 (200621318411082) true = box21995_5_gram87_right := by decide +kernel

private def box21995_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram87_left.bind (run row21995Orientation.signs 32 0x74b1b781b471b4517451b7415431b460b72074ba43757194b7327532713254b1749191b0b690b490b4609460321074ba97b8738598b39083805360b2b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram88_run0 : Option (Grid 12) := box21995_5_gram88_run0Rows.map Grid.ofRows
private theorem box21995_5_gram88_run0_eq : (box21995_5_gram87_left.bind (run row21995Orientation.signs 32 0x74b1b781b471b4517451b7415431b460b72074ba43757194b7327532713254b1749191b0b690b490b4609460321074ba97b8738598b39083805360b2b73275327132b351b251b051325021505310)) = box21995_5_gram88_run0 := by decide +kernel

private def box21995_5_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram88_run0.bind (run row21995Orientation.signs 7 0x74b1b781b471b4517451b7415431))).map Grid.toRows)
private def box21995_5_gram88_run32 : Option (Grid 12) := box21995_5_gram88_run32Rows.map Grid.ofRows
private theorem box21995_5_gram88_run32_eq : (box21995_5_gram88_run0.bind (run row21995Orientation.signs 7 0x74b1b781b471b4517451b7415431)) = box21995_5_gram88_run32 := by decide +kernel

private theorem box21995_5_gram88_run : box21995_5_gram87_left.bind (run row21995Orientation.signs 39 0x74b1b781b471b4517451b7415431b460b72074ba43757194b7327532713254b1749191b0b690b490b4609460321074ba97b8738598b39083805360b2b73275327132b351b251b051325021505310) = box21995_5_gram88_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x74b1b781b471b4517451b7415431b460b72074ba43757194b7327532713254b1749191b0b690b490b4609460321074ba97b8738598b39083805360b2b73275327132b351b251b051325021505310 box21995_5_gram88_run0_eq (box21995_5_gram88_run32_eq)

def box21995_5_gram88 : Tree 12 := .close 39 0x74b1b781b471b4517451b7415431b460b72074ba43757194b7327532713254b1749191b0b690b490b4609460321074ba97b8738598b39083805360b2b73275327132b351b251b051325021505310
private theorem box21995_5_gram88_checked : box21995_5_gram88.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram87_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram88_run (by decide +kernel)

private def box21995_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram87_right.bind (run row21995Orientation.signs 32 0xb1a7a187a1947194a16497838153a8b2b732713291b0a6909460b720321074baa0b9738598b385b382b39083805361b2a0b260b2b732b351b251b051325021505310))).map Grid.toRows)
private def box21995_5_gram89_run0 : Option (Grid 12) := box21995_5_gram89_run0Rows.map Grid.ofRows
private theorem box21995_5_gram89_run0_eq : (box21995_5_gram87_right.bind (run row21995Orientation.signs 32 0xb1a7a187a1947194a16497838153a8b2b732713291b0a6909460b720321074baa0b9738598b385b382b39083805361b2a0b260b2b732b351b251b051325021505310)) = box21995_5_gram89_run0 := by decide +kernel

private def box21995_5_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram89_run0.bind (run row21995Orientation.signs 1 0xb1a7))).map Grid.toRows)
private def box21995_5_gram89_run32 : Option (Grid 12) := box21995_5_gram89_run32Rows.map Grid.ofRows
private theorem box21995_5_gram89_run32_eq : (box21995_5_gram89_run0.bind (run row21995Orientation.signs 1 0xb1a7)) = box21995_5_gram89_run32 := by decide +kernel

private theorem box21995_5_gram89_run : box21995_5_gram87_right.bind (run row21995Orientation.signs 33 0xb1a7a187a1947194a16497838153a8b2b732713291b0a6909460b720321074baa0b9738598b385b382b39083805361b2a0b260b2b732b351b251b051325021505310) = box21995_5_gram89_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xb1a7a187a1947194a16497838153a8b2b732713291b0a6909460b720321074baa0b9738598b385b382b39083805361b2a0b260b2b732b351b251b051325021505310 box21995_5_gram89_run0_eq (box21995_5_gram89_run32_eq)

def box21995_5_gram89 : Tree 12 := .close 33 0xb1a7a187a1947194a16497838153a8b2b732713291b0a6909460b720321074baa0b9738598b385b382b39083805361b2a0b260b2b732b351b251b051325021505310
private theorem box21995_5_gram89_checked : box21995_5_gram89.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram87_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram89_run (by decide +kernel)

def box21995_5_gram87 : Tree 12 := .split 5 0xb460b690738585b1b051 0 5 (200621318411082) box21995_5_gram88 box21995_5_gram89
private theorem box21995_5_gram87_checked : box21995_5_gram87.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram83_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram87_run box21995_5_gram87_left_eq box21995_5_gram87_right_eq box21995_5_gram88_checked box21995_5_gram89_checked

def box21995_5_gram83 : Tree 12 := .split 9 0x321021533210908321538053325021505310 1 11 (106649621898197) box21995_5_gram84 box21995_5_gram87
private theorem box21995_5_gram83_checked : box21995_5_gram83.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram75_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram83_run box21995_5_gram83_left_eq box21995_5_gram83_right_eq box21995_5_gram84_checked box21995_5_gram87_checked

def box21995_5_gram75 : Tree 12 := .split 2 0x98b3b351 0 5 (195238138242054) box21995_5_gram76 box21995_5_gram83
theorem box21995_5_gram75_checked : box21995_5_gram75.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram59_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram75_run box21995_5_gram75_left_eq box21995_5_gram75_right_eq box21995_5_gram76_checked box21995_5_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
