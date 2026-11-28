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
private def box21995_13_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram307_right.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_13_gram319_run0 : Option (Grid 12) := box21995_13_gram319_run0Rows.map Grid.ofRows
private theorem box21995_13_gram319_run0_eq : (box21995_13_gram307_right.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_13_gram319_run0 := by decide +kernel

private theorem box21995_13_gram319_run : box21995_13_gram307_right.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_13_gram319_run0 :=
  box21995_13_gram319_run0_eq

private def box21995_13_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram319_run0 0 0 0 5 (203589593897830) false).map Grid.toRows)
private def box21995_13_gram319_left : Option (Grid 12) := box21995_13_gram319_leftRows.map Grid.ofRows
private theorem box21995_13_gram319_left_eq : splitChild? row21995Orientation.signs box21995_13_gram319_run0 0 0 0 5 (203589593897830) false = box21995_13_gram319_left := by decide +kernel

private def box21995_13_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram319_run0 0 0 0 5 (203589593897830) true).map Grid.toRows)
private def box21995_13_gram319_right : Option (Grid 12) := box21995_13_gram319_rightRows.map Grid.ofRows
private theorem box21995_13_gram319_right_eq : splitChild? row21995Orientation.signs box21995_13_gram319_run0 0 0 0 5 (203589593897830) true = box21995_13_gram319_right := by decide +kernel

private def box21995_13_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram319_left.bind (run row21995Orientation.signs 16 0x8493435154b1b46040b1b4609460b69060b2b69090838053b251b05121505310))).map Grid.toRows)
private def box21995_13_gram320_run0 : Option (Grid 12) := box21995_13_gram320_run0Rows.map Grid.ofRows
private theorem box21995_13_gram320_run0_eq : (box21995_13_gram319_left.bind (run row21995Orientation.signs 16 0x8493435154b1b46040b1b4609460b69060b2b69090838053b251b05121505310)) = box21995_13_gram320_run0 := by decide +kernel

private theorem box21995_13_gram320_run : box21995_13_gram319_left.bind (run row21995Orientation.signs 16 0x8493435154b1b46040b1b4609460b69060b2b69090838053b251b05121505310) = box21995_13_gram320_run0 :=
  box21995_13_gram320_run0_eq

private def box21995_13_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram320_run0 0 0 1 11 (112474937046254) false).map Grid.toRows)
private def box21995_13_gram320_left : Option (Grid 12) := box21995_13_gram320_leftRows.map Grid.ofRows
private theorem box21995_13_gram320_left_eq : splitChild? row21995Orientation.signs box21995_13_gram320_run0 0 0 1 11 (112474937046254) false = box21995_13_gram320_left := by decide +kernel

private def box21995_13_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram320_run0 0 0 1 11 (112474937046254) true).map Grid.toRows)
private def box21995_13_gram320_right : Option (Grid 12) := box21995_13_gram320_rightRows.map Grid.ofRows
private theorem box21995_13_gram320_right_eq : splitChild? row21995Orientation.signs box21995_13_gram320_run0 0 0 1 11 (112474937046254) true = box21995_13_gram320_right := by decide +kernel

private def box21995_13_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram320_left.bind (run row21995Orientation.signs 10 0x60b240b1b690b460a3b880b3a8b260b2b251b051))).map Grid.toRows)
private def box21995_13_gram321_run0 : Option (Grid 12) := box21995_13_gram321_run0Rows.map Grid.ofRows
private theorem box21995_13_gram321_run0_eq : (box21995_13_gram320_left.bind (run row21995Orientation.signs 10 0x60b240b1b690b460a3b880b3a8b260b2b251b051)) = box21995_13_gram321_run0 := by decide +kernel

private theorem box21995_13_gram321_run : box21995_13_gram320_left.bind (run row21995Orientation.signs 10 0x60b240b1b690b460a3b880b3a8b260b2b251b051) = box21995_13_gram321_run0 :=
  box21995_13_gram321_run0_eq

private def box21995_13_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram321_run0 0 0 0 5 (200904397928958) false).map Grid.toRows)
private def box21995_13_gram321_left : Option (Grid 12) := box21995_13_gram321_leftRows.map Grid.ofRows
private theorem box21995_13_gram321_left_eq : splitChild? row21995Orientation.signs box21995_13_gram321_run0 0 0 0 5 (200904397928958) false = box21995_13_gram321_left := by decide +kernel

private def box21995_13_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram321_run0 0 0 0 5 (200904397928958) true).map Grid.toRows)
private def box21995_13_gram321_right : Option (Grid 12) := box21995_13_gram321_rightRows.map Grid.ofRows
private theorem box21995_13_gram321_right_eq : splitChild? row21995Orientation.signs box21995_13_gram321_run0 0 0 0 5 (200904397928958) true = box21995_13_gram321_right := by decide +kernel

private def box21995_13_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram321_left.bind (run row21995Orientation.signs 32 0xa9719741946074ba71baa194a164b73240b1978191b061b0a690b490b4609460b7207120321097b8a087a1b57385a5b385b390838053a0b260b2b76275327132703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram322_run0 : Option (Grid 12) := box21995_13_gram322_run0Rows.map Grid.ofRows
private theorem box21995_13_gram322_run0_eq : (box21995_13_gram321_left.bind (run row21995Orientation.signs 32 0xa9719741946074ba71baa194a164b73240b1978191b061b0a690b490b4609460b7207120321097b8a087a1b57385a5b385b390838053a0b260b2b76275327132703240b1b351b251b051b460325021505310)) = box21995_13_gram322_run0 := by decide +kernel

private def box21995_13_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram322_run0.bind (run row21995Orientation.signs 9 0xa9719741946074ba71baa194a164b73240b1))).map Grid.toRows)
private def box21995_13_gram322_run32 : Option (Grid 12) := box21995_13_gram322_run32Rows.map Grid.ofRows
private theorem box21995_13_gram322_run32_eq : (box21995_13_gram322_run0.bind (run row21995Orientation.signs 9 0xa9719741946074ba71baa194a164b73240b1)) = box21995_13_gram322_run32 := by decide +kernel

private theorem box21995_13_gram322_run : box21995_13_gram321_left.bind (run row21995Orientation.signs 41 0xa9719741946074ba71baa194a164b73240b1978191b061b0a690b490b4609460b7207120321097b8a087a1b57385a5b385b390838053a0b260b2b76275327132703240b1b351b251b051b460325021505310) = box21995_13_gram322_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xa9719741946074ba71baa194a164b73240b1978191b061b0a690b490b4609460b7207120321097b8a087a1b57385a5b385b390838053a0b260b2b76275327132703240b1b351b251b051b460325021505310 box21995_13_gram322_run0_eq (box21995_13_gram322_run32_eq)

def box21995_13_gram322 : Tree 12 := .close 41 0xa9719741946074ba71baa194a164b73240b1978191b061b0a690b490b4609460b7207120321097b8a087a1b57385a5b385b390838053a0b260b2b76275327132703240b1b351b251b051b460325021505310
private theorem box21995_13_gram322_checked : box21995_13_gram322.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram321_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram322_run (by decide +kernel)

private def box21995_13_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram321_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b5a194a164a5b3a842b73242b1849191b061b0b4a0a690b4909460b7207120b310321084baa3b8a087738585b3a2b382b380b39083825381538053a8b2a0b260b270527532703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram323_run0 : Option (Grid 12) := box21995_13_gram323_run0Rows.map Grid.ofRows
private theorem box21995_13_gram323_run0_eq : (box21995_13_gram321_right.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b5a194a164a5b3a842b73242b1849191b061b0b4a0a690b4909460b7207120b310321084baa3b8a087738585b3a2b382b380b39083825381538053a8b2a0b260b270527532703240b1b351b251b051b460325021505310)) = box21995_13_gram323_run0 := by decide +kernel

private def box21995_13_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram323_run0.bind (run row21995Orientation.signs 16 0xa271a23171baa3b8a1b5a194a164a5b3a842b73242b1849191b061b0b4a0a690))).map Grid.toRows)
private def box21995_13_gram323_run32 : Option (Grid 12) := box21995_13_gram323_run32Rows.map Grid.ofRows
private theorem box21995_13_gram323_run32_eq : (box21995_13_gram323_run0.bind (run row21995Orientation.signs 16 0xa271a23171baa3b8a1b5a194a164a5b3a842b73242b1849191b061b0b4a0a690)) = box21995_13_gram323_run32 := by decide +kernel

private theorem box21995_13_gram323_run : box21995_13_gram321_right.bind (run row21995Orientation.signs 48 0xa271a23171baa3b8a1b5a194a164a5b3a842b73242b1849191b061b0b4a0a690b4909460b7207120b310321084baa3b8a087738585b3a2b382b380b39083825381538053a8b2a0b260b270527532703240b1b351b251b051b460325021505310) = box21995_13_gram323_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xa271a23171baa3b8a1b5a194a164a5b3a842b73242b1849191b061b0b4a0a690b4909460b7207120b310321084baa3b8a087738585b3a2b382b380b39083825381538053a8b2a0b260b270527532703240b1b351b251b051b460325021505310 box21995_13_gram323_run0_eq (box21995_13_gram323_run32_eq)

def box21995_13_gram323 : Tree 12 := .close 48 0xa271a23171baa3b8a1b5a194a164a5b3a842b73242b1849191b061b0b4a0a690b4909460b7207120b310321084baa3b8a087738585b3a2b382b380b39083825381538053a8b2a0b260b270527532703240b1b351b251b051b460325021505310
private theorem box21995_13_gram323_checked : box21995_13_gram323.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram321_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram323_run (by decide +kernel)

def box21995_13_gram321 : Tree 12 := .split 10 0x60b240b1b690b460a3b880b3a8b260b2b251b051 0 5 (200904397928958) box21995_13_gram322 box21995_13_gram323
private theorem box21995_13_gram321_checked : box21995_13_gram321.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram320_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram321_run box21995_13_gram321_left_eq box21995_13_gram321_right_eq box21995_13_gram322_checked box21995_13_gram323_checked

private def box21995_13_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram320_right.bind (run row21995Orientation.signs 20 0x40b1b46040b1b460b69060b240b1b690b460a3b8738585b360b2b690b310a8b260b240b1b251b051))).map Grid.toRows)
private def box21995_13_gram324_run0 : Option (Grid 12) := box21995_13_gram324_run0Rows.map Grid.ofRows
private theorem box21995_13_gram324_run0_eq : (box21995_13_gram320_right.bind (run row21995Orientation.signs 20 0x40b1b46040b1b460b69060b240b1b690b460a3b8738585b360b2b690b310a8b260b240b1b251b051)) = box21995_13_gram324_run0 := by decide +kernel

private theorem box21995_13_gram324_run : box21995_13_gram320_right.bind (run row21995Orientation.signs 20 0x40b1b46040b1b460b69060b240b1b690b460a3b8738585b360b2b690b310a8b260b240b1b251b051) = box21995_13_gram324_run0 :=
  box21995_13_gram324_run0_eq

private def box21995_13_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram324_run0 0 0 0 5 (200904397928958) false).map Grid.toRows)
private def box21995_13_gram324_left : Option (Grid 12) := box21995_13_gram324_leftRows.map Grid.ofRows
private theorem box21995_13_gram324_left_eq : splitChild? row21995Orientation.signs box21995_13_gram324_run0 0 0 0 5 (200904397928958) false = box21995_13_gram324_left := by decide +kernel

private def box21995_13_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram324_run0 0 0 0 5 (200904397928958) true).map Grid.toRows)
private def box21995_13_gram324_right : Option (Grid 12) := box21995_13_gram324_rightRows.map Grid.ofRows
private theorem box21995_13_gram324_right_eq : splitChild? row21995Orientation.signs box21995_13_gram324_run0 0 0 0 5 (200904397928958) true = box21995_13_gram324_right := by decide +kernel

private def box21995_13_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram324_left.bind (run row21995Orientation.signs 32 0x20717031732171ba7385a194a16485b361b2b7627652b732a6b091b0b69094607120b3103210a087a1b57385a5b385b380b39083805365b260b275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram325_run0 : Option (Grid 12) := box21995_13_gram325_run0Rows.map Grid.ofRows
private theorem box21995_13_gram325_run0_eq : (box21995_13_gram324_left.bind (run row21995Orientation.signs 32 0x20717031732171ba7385a194a16485b361b2b7627652b732a6b091b0b69094607120b3103210a087a1b57385a5b385b380b39083805365b260b275327032b351b251b051325021505310)) = box21995_13_gram325_run0 := by decide +kernel

private def box21995_13_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram325_run0.bind (run row21995Orientation.signs 5 0x20717031732171ba7385))).map Grid.toRows)
private def box21995_13_gram325_run32 : Option (Grid 12) := box21995_13_gram325_run32Rows.map Grid.ofRows
private theorem box21995_13_gram325_run32_eq : (box21995_13_gram325_run0.bind (run row21995Orientation.signs 5 0x20717031732171ba7385)) = box21995_13_gram325_run32 := by decide +kernel

private theorem box21995_13_gram325_run : box21995_13_gram324_left.bind (run row21995Orientation.signs 37 0x20717031732171ba7385a194a16485b361b2b7627652b732a6b091b0b69094607120b3103210a087a1b57385a5b385b380b39083805365b260b275327032b351b251b051325021505310) = box21995_13_gram325_run32 :=
  run_from_eq row21995Orientation.signs 32 5 0x20717031732171ba7385a194a16485b361b2b7627652b732a6b091b0b69094607120b3103210a087a1b57385a5b385b380b39083805365b260b275327032b351b251b051325021505310 box21995_13_gram325_run0_eq (box21995_13_gram325_run32_eq)

def box21995_13_gram325 : Tree 12 := .close 37 0x20717031732171ba7385a194a16485b361b2b7627652b732a6b091b0b69094607120b3103210a087a1b57385a5b385b380b39083805365b260b275327032b351b251b051325021505310
private theorem box21995_13_gram325_checked : box21995_13_gram325.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram324_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram325_run (by decide +kernel)

private def box21995_13_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram324_right.bind (run row21995Orientation.signs 32 0x974197a09460a94074ba71ba70ba97b8a087a094a16480b3b76276527052a842b732753242b140b1849191b061b0b4a0b690a690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b265b2a0b260b270527532703240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_13_gram326_run0 : Option (Grid 12) := box21995_13_gram326_run0Rows.map Grid.ofRows
private theorem box21995_13_gram326_run0_eq : (box21995_13_gram324_right.bind (run row21995Orientation.signs 32 0x974197a09460a94074ba71ba70ba97b8a087a094a16480b3b76276527052a842b732753242b140b1849191b061b0b4a0b690a690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b265b2a0b260b270527532703240b1b351b251b051b460325021505310)) = box21995_13_gram326_run0 := by decide +kernel

private def box21995_13_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram326_run0.bind (run row21995Orientation.signs 26 0x974197a09460a94074ba71ba70ba97b8a087a094a16480b3b76276527052a842b732753242b140b1849191b061b0b4a0b690a690))).map Grid.toRows)
private def box21995_13_gram326_run32 : Option (Grid 12) := box21995_13_gram326_run32Rows.map Grid.ofRows
private theorem box21995_13_gram326_run32_eq : (box21995_13_gram326_run0.bind (run row21995Orientation.signs 26 0x974197a09460a94074ba71ba70ba97b8a087a094a16480b3b76276527052a842b732753242b140b1849191b061b0b4a0b690a690)) = box21995_13_gram326_run32 := by decide +kernel

private theorem box21995_13_gram326_run : box21995_13_gram324_right.bind (run row21995Orientation.signs 58 0x974197a09460a94074ba71ba70ba97b8a087a094a16480b3b76276527052a842b732753242b140b1849191b061b0b4a0b690a690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b265b2a0b260b270527532703240b1b351b251b051b460325021505310) = box21995_13_gram326_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0x974197a09460a94074ba71ba70ba97b8a087a094a16480b3b76276527052a842b732753242b140b1849191b061b0b4a0b690a690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b265b2a0b260b270527532703240b1b351b251b051b460325021505310 box21995_13_gram326_run0_eq (box21995_13_gram326_run32_eq)

def box21995_13_gram326 : Tree 12 := .close 58 0x974197a09460a94074ba71ba70ba97b8a087a094a16480b3b76276527052a842b732753242b140b1849191b061b0b4a0b690a690b49094607120b310321084baa087738598b385b3a2b382b380b39083825381538053a8b265b2a0b260b270527532703240b1b351b251b051b460325021505310
private theorem box21995_13_gram326_checked : box21995_13_gram326.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram324_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram326_run (by decide +kernel)

def box21995_13_gram324 : Tree 12 := .split 20 0x40b1b46040b1b460b69060b240b1b690b460a3b8738585b360b2b690b310a8b260b240b1b251b051 0 5 (200904397928958) box21995_13_gram325 box21995_13_gram326
private theorem box21995_13_gram324_checked : box21995_13_gram324.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram320_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram324_run box21995_13_gram324_left_eq box21995_13_gram324_right_eq box21995_13_gram325_checked box21995_13_gram326_checked

def box21995_13_gram320 : Tree 12 := .split 16 0x8493435154b1b46040b1b4609460b69060b2b69090838053b251b05121505310 1 11 (112474937046254) box21995_13_gram321 box21995_13_gram324
private theorem box21995_13_gram320_checked : box21995_13_gram320.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram319_left = true :=
  Tree.checkToFrom_split_eq box21995_13_gram320_run box21995_13_gram320_left_eq box21995_13_gram320_right_eq box21995_13_gram321_checked box21995_13_gram324_checked

private def box21995_13_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram319_right.bind (run row21995Orientation.signs 24 0xb69040b1b46060b240b1b690b460908360b2b6907120a3b880b39083b2538053a8b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_13_gram327_run0 : Option (Grid 12) := box21995_13_gram327_run0Rows.map Grid.ofRows
private theorem box21995_13_gram327_run0_eq : (box21995_13_gram319_right.bind (run row21995Orientation.signs 24 0xb69040b1b46060b240b1b690b460908360b2b6907120a3b880b39083b2538053a8b27032b351b251b051325021505310)) = box21995_13_gram327_run0 := by decide +kernel

private theorem box21995_13_gram327_run : box21995_13_gram319_right.bind (run row21995Orientation.signs 24 0xb69040b1b46060b240b1b690b460908360b2b6907120a3b880b39083b2538053a8b27032b351b251b051325021505310) = box21995_13_gram327_run0 :=
  box21995_13_gram327_run0_eq

private def box21995_13_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram327_run0 0 0 1 11 (112474937046254) false).map Grid.toRows)
private def box21995_13_gram327_left : Option (Grid 12) := box21995_13_gram327_leftRows.map Grid.ofRows
private theorem box21995_13_gram327_left_eq : splitChild? row21995Orientation.signs box21995_13_gram327_run0 0 0 1 11 (112474937046254) false = box21995_13_gram327_left := by decide +kernel

private def box21995_13_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram327_run0 0 0 1 11 (112474937046254) true).map Grid.toRows)
private def box21995_13_gram327_right : Option (Grid 12) := box21995_13_gram327_rightRows.map Grid.ofRows
private theorem box21995_13_gram327_right_eq : splitChild? row21995Orientation.signs box21995_13_gram327_run0 0 0 1 11 (112474937046254) true = box21995_13_gram327_right := by decide +kernel

private def box21995_13_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram327_left.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a194a893a253a3b0a1b094a09460a094a0b140b1a091b4a0b4609460a1b440b1b4a0b690b460a1b5a5b3a0b360b240b191b0b4a0b690b460b720a3b8a0b3b2538153a8b2a0b260b240b1b781b351b251b051b460))).map Grid.toRows)
private def box21995_13_gram328_run0 : Option (Grid 12) := box21995_13_gram328_run0Rows.map Grid.ofRows
private theorem box21995_13_gram328_run0_eq : (box21995_13_gram327_left.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a1b8a194a893a253a3b0a1b094a09460a094a0b140b1a091b4a0b4609460a1b440b1b4a0b690b460a1b5a5b3a0b360b240b191b0b4a0b690b460b720a3b8a0b3b2538153a8b2a0b260b240b1b781b351b251b051b460)) = box21995_13_gram328_run0 := by decide +kernel

private def box21995_13_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram328_run0.bind (run row21995Orientation.signs 17 0xa072a0b1a271a23171baa3b8a1b8a194a893a253a3b0a1b094a09460a094a0b140b1))).map Grid.toRows)
private def box21995_13_gram328_run32 : Option (Grid 12) := box21995_13_gram328_run32Rows.map Grid.ofRows
private theorem box21995_13_gram328_run32_eq : (box21995_13_gram328_run0.bind (run row21995Orientation.signs 17 0xa072a0b1a271a23171baa3b8a1b8a194a893a253a3b0a1b094a09460a094a0b140b1)) = box21995_13_gram328_run32 := by decide +kernel

private theorem box21995_13_gram328_run : box21995_13_gram327_left.bind (run row21995Orientation.signs 49 0xa072a0b1a271a23171baa3b8a1b8a194a893a253a3b0a1b094a09460a094a0b140b1a091b4a0b4609460a1b440b1b4a0b690b460a1b5a5b3a0b360b240b191b0b4a0b690b460b720a3b8a0b3b2538153a8b2a0b260b240b1b781b351b251b051b460) = box21995_13_gram328_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xa072a0b1a271a23171baa3b8a1b8a194a893a253a3b0a1b094a09460a094a0b140b1a091b4a0b4609460a1b440b1b4a0b690b460a1b5a5b3a0b360b240b191b0b4a0b690b460b720a3b8a0b3b2538153a8b2a0b260b240b1b781b351b251b051b460 box21995_13_gram328_run0_eq (box21995_13_gram328_run32_eq)

def box21995_13_gram328 : Tree 12 := .close 49 0xa072a0b1a271a23171baa3b8a1b8a194a893a253a3b0a1b094a09460a094a0b140b1a091b4a0b4609460a1b440b1b4a0b690b460a1b5a5b3a0b360b240b191b0b4a0b690b460b720a3b8a0b3b2538153a8b2a0b260b240b1b781b351b251b051b460
private theorem box21995_13_gram328_checked : box21995_13_gram328.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram327_left = true :=
  Tree.checkToFrom_close_eq box21995_13_gram328_run (by decide +kernel)

private def box21995_13_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram327_right.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a18771a4a19474b1a8b0a1b0946074baa09440b1a091b4a0b4609460a16460b240b161b0b4a0b690a690b460a2b3a0b3b7538153a0b260b240b191b0b690b460b720a3b8738585b3b253a8b260b240b1b351b251b051b460))).map Grid.toRows)
private def box21995_13_gram329_run0 : Option (Grid 12) := box21995_13_gram329_run0Rows.map Grid.ofRows
private theorem box21995_13_gram329_run0_eq : (box21995_13_gram327_right.bind (run row21995Orientation.signs 32 0xa072a0b1a271a23171baa3b8a18771a4a19474b1a8b0a1b0946074baa09440b1a091b4a0b4609460a16460b240b161b0b4a0b690a690b460a2b3a0b3b7538153a0b260b240b191b0b690b460b720a3b8738585b3b253a8b260b240b1b351b251b051b460)) = box21995_13_gram329_run0 := by decide +kernel

private def box21995_13_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram329_run0.bind (run row21995Orientation.signs 18 0xa072a0b1a271a23171baa3b8a18771a4a19474b1a8b0a1b0946074baa09440b1a091b4a0))).map Grid.toRows)
private def box21995_13_gram329_run32 : Option (Grid 12) := box21995_13_gram329_run32Rows.map Grid.ofRows
private theorem box21995_13_gram329_run32_eq : (box21995_13_gram329_run0.bind (run row21995Orientation.signs 18 0xa072a0b1a271a23171baa3b8a18771a4a19474b1a8b0a1b0946074baa09440b1a091b4a0)) = box21995_13_gram329_run32 := by decide +kernel

private theorem box21995_13_gram329_run : box21995_13_gram327_right.bind (run row21995Orientation.signs 50 0xa072a0b1a271a23171baa3b8a18771a4a19474b1a8b0a1b0946074baa09440b1a091b4a0b4609460a16460b240b161b0b4a0b690a690b460a2b3a0b3b7538153a0b260b240b191b0b690b460b720a3b8738585b3b253a8b260b240b1b351b251b051b460) = box21995_13_gram329_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xa072a0b1a271a23171baa3b8a18771a4a19474b1a8b0a1b0946074baa09440b1a091b4a0b4609460a16460b240b161b0b4a0b690a690b460a2b3a0b3b7538153a0b260b240b191b0b690b460b720a3b8738585b3b253a8b260b240b1b351b251b051b460 box21995_13_gram329_run0_eq (box21995_13_gram329_run32_eq)

def box21995_13_gram329 : Tree 12 := .close 50 0xa072a0b1a271a23171baa3b8a18771a4a19474b1a8b0a1b0946074baa09440b1a091b4a0b4609460a16460b240b161b0b4a0b690a690b460a2b3a0b3b7538153a0b260b240b191b0b690b460b720a3b8738585b3b253a8b260b240b1b351b251b051b460
private theorem box21995_13_gram329_checked : box21995_13_gram329.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram327_right = true :=
  Tree.checkToFrom_close_eq box21995_13_gram329_run (by decide +kernel)

def box21995_13_gram327 : Tree 12 := .split 24 0xb69040b1b46060b240b1b690b460908360b2b6907120a3b880b39083b2538053a8b27032b351b251b051325021505310 1 11 (112474937046254) box21995_13_gram328 box21995_13_gram329
private theorem box21995_13_gram327_checked : box21995_13_gram327.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram319_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram327_run box21995_13_gram327_left_eq box21995_13_gram327_right_eq box21995_13_gram328_checked box21995_13_gram329_checked

def box21995_13_gram319 : Tree 12 := .split 2 0x98b3b351 0 5 (203589593897830) box21995_13_gram320 box21995_13_gram327
theorem box21995_13_gram319_checked : box21995_13_gram319.checkToFrom row21995Orientation.signs (fun _ => false) box21995_13_gram307_right = true :=
  Tree.checkToFrom_split_eq box21995_13_gram319_run box21995_13_gram319_left_eq box21995_13_gram319_right_eq box21995_13_gram320_checked box21995_13_gram327_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
