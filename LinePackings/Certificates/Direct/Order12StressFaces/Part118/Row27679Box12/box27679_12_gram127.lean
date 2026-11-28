module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

/-! # Gram checks for row 27679 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram53_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_12_gram127_run0 : Option (Grid 12) := box27679_12_gram127_run0Rows.map Grid.ofRows
private theorem box27679_12_gram127_run0_eq : (box27679_12_gram53_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_12_gram127_run0 := by decide +kernel

private theorem box27679_12_gram127_run : box27679_12_gram53_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_12_gram127_run0 :=
  box27679_12_gram127_run0_eq

private def box27679_12_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram127_run0 0 0 1 7 (-127539723574755) false).map Grid.toRows)
private def box27679_12_gram127_left : Option (Grid 12) := box27679_12_gram127_leftRows.map Grid.ofRows
private theorem box27679_12_gram127_left_eq : splitChild? row27679Orientation.signs box27679_12_gram127_run0 0 0 1 7 (-127539723574755) false = box27679_12_gram127_left := by decide +kernel

private def box27679_12_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram127_run0 0 0 1 7 (-127539723574755) true).map Grid.toRows)
private def box27679_12_gram127_right : Option (Grid 12) := box27679_12_gram127_rightRows.map Grid.ofRows
private theorem box27679_12_gram127_right_eq : splitChild? row27679Orientation.signs box27679_12_gram127_run0 0 0 1 7 (-127539723574755) true = box27679_12_gram127_right := by decide +kernel

private def box27679_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram127_left.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_12_gram128_run0 : Option (Grid 12) := box27679_12_gram128_run0Rows.map Grid.ofRows
private theorem box27679_12_gram128_run0_eq : (box27679_12_gram127_left.bind (run row27679Orientation.signs 1 0x7341)) = box27679_12_gram128_run0 := by decide +kernel

private theorem box27679_12_gram128_run : box27679_12_gram127_left.bind (run row27679Orientation.signs 1 0x7341) = box27679_12_gram128_run0 :=
  box27679_12_gram128_run0_eq

def box27679_12_gram128 : Tree 12 := .close 1 0x7341
private theorem box27679_12_gram128_checked : box27679_12_gram128.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram127_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram128_run (by decide +kernel)

private theorem box27679_12_gram129_run : box27679_12_gram127_right.bind (run row27679Orientation.signs 0 0x0) = box27679_12_gram127_right :=
  run_from_zero row27679Orientation.signs 0 box27679_12_gram127_right

private def box27679_12_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram127_right 0 0 1 7 (-112570697333015) false).map Grid.toRows)
private def box27679_12_gram129_left : Option (Grid 12) := box27679_12_gram129_leftRows.map Grid.ofRows
private theorem box27679_12_gram129_left_eq : splitChild? row27679Orientation.signs box27679_12_gram127_right 0 0 1 7 (-112570697333015) false = box27679_12_gram129_left := by decide +kernel

private def box27679_12_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram127_right 0 0 1 7 (-112570697333015) true).map Grid.toRows)
private def box27679_12_gram129_right : Option (Grid 12) := box27679_12_gram129_rightRows.map Grid.ofRows
private theorem box27679_12_gram129_right_eq : splitChild? row27679Orientation.signs box27679_12_gram127_right 0 0 1 7 (-112570697333015) true = box27679_12_gram129_right := by decide +kernel

private def box27679_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram129_left.bind (run row27679Orientation.signs 1 0x4173))).map Grid.toRows)
private def box27679_12_gram130_run0 : Option (Grid 12) := box27679_12_gram130_run0Rows.map Grid.ofRows
private theorem box27679_12_gram130_run0_eq : (box27679_12_gram129_left.bind (run row27679Orientation.signs 1 0x4173)) = box27679_12_gram130_run0 := by decide +kernel

private theorem box27679_12_gram130_run : box27679_12_gram129_left.bind (run row27679Orientation.signs 1 0x4173) = box27679_12_gram130_run0 :=
  box27679_12_gram130_run0_eq

def box27679_12_gram130 : Tree 12 := .close 1 0x4173
private theorem box27679_12_gram130_checked : box27679_12_gram130.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram129_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram130_run (by decide +kernel)

private def box27679_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram129_right.bind (run row27679Orientation.signs 4 0x7031b78354717341))).map Grid.toRows)
private def box27679_12_gram131_run0 : Option (Grid 12) := box27679_12_gram131_run0Rows.map Grid.ofRows
private theorem box27679_12_gram131_run0_eq : (box27679_12_gram129_right.bind (run row27679Orientation.signs 4 0x7031b78354717341)) = box27679_12_gram131_run0 := by decide +kernel

private theorem box27679_12_gram131_run : box27679_12_gram129_right.bind (run row27679Orientation.signs 4 0x7031b78354717341) = box27679_12_gram131_run0 :=
  box27679_12_gram131_run0_eq

private def box27679_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram131_run0 0 0 3 4 (173301970832734) false).map Grid.toRows)
private def box27679_12_gram131_left : Option (Grid 12) := box27679_12_gram131_leftRows.map Grid.ofRows
private theorem box27679_12_gram131_left_eq : splitChild? row27679Orientation.signs box27679_12_gram131_run0 0 0 3 4 (173301970832734) false = box27679_12_gram131_left := by decide +kernel

private def box27679_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram131_run0 0 0 3 4 (173301970832734) true).map Grid.toRows)
private def box27679_12_gram131_right : Option (Grid 12) := box27679_12_gram131_rightRows.map Grid.ofRows
private theorem box27679_12_gram131_right_eq : splitChild? row27679Orientation.signs box27679_12_gram131_run0 0 0 3 4 (173301970832734) true = box27679_12_gram131_right := by decide +kernel

private def box27679_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram131_left.bind (run row27679Orientation.signs 32 0x75bab084b790b490b510b0845041547175bab790b490b51050415471b19075bab084b790b490b510b084b490b190b084b490b084b490b184b084b49097409140b084b193819384739843914390438043704350414031))).map Grid.toRows)
private def box27679_12_gram132_run0 : Option (Grid 12) := box27679_12_gram132_run0Rows.map Grid.ofRows
private theorem box27679_12_gram132_run0_eq : (box27679_12_gram131_left.bind (run row27679Orientation.signs 32 0x75bab084b790b490b510b0845041547175bab790b490b51050415471b19075bab084b790b490b510b084b490b190b084b490b084b490b184b084b49097409140b084b193819384739843914390438043704350414031)) = box27679_12_gram132_run0 := by decide +kernel

private def box27679_12_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram132_run0.bind (run row27679Orientation.signs 11 0x75bab084b790b490b510b0845041547175bab790b490))).map Grid.toRows)
private def box27679_12_gram132_run32 : Option (Grid 12) := box27679_12_gram132_run32Rows.map Grid.ofRows
private theorem box27679_12_gram132_run32_eq : (box27679_12_gram132_run0.bind (run row27679Orientation.signs 11 0x75bab084b790b490b510b0845041547175bab790b490)) = box27679_12_gram132_run32 := by decide +kernel

private theorem box27679_12_gram132_run : box27679_12_gram131_left.bind (run row27679Orientation.signs 43 0x75bab084b790b490b510b0845041547175bab790b490b51050415471b19075bab084b790b490b510b084b490b190b084b490b084b490b184b084b49097409140b084b193819384739843914390438043704350414031) = box27679_12_gram132_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x75bab084b790b490b510b0845041547175bab790b490b51050415471b19075bab084b790b490b510b084b490b190b084b490b084b490b184b084b49097409140b084b193819384739843914390438043704350414031 box27679_12_gram132_run0_eq (box27679_12_gram132_run32_eq)

private def box27679_12_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram132_run32 0 0 1 7 (-105086184212145) false).map Grid.toRows)
private def box27679_12_gram132_left : Option (Grid 12) := box27679_12_gram132_leftRows.map Grid.ofRows
private theorem box27679_12_gram132_left_eq : splitChild? row27679Orientation.signs box27679_12_gram132_run32 0 0 1 7 (-105086184212145) false = box27679_12_gram132_left := by decide +kernel

private def box27679_12_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram132_run32 0 0 1 7 (-105086184212145) true).map Grid.toRows)
private def box27679_12_gram132_right : Option (Grid 12) := box27679_12_gram132_rightRows.map Grid.ofRows
private theorem box27679_12_gram132_right_eq : splitChild? row27679Orientation.signs box27679_12_gram132_run32 0 0 1 7 (-105086184212145) true = box27679_12_gram132_right := by decide +kernel

private def box27679_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram132_left.bind (run row27679Orientation.signs 32 0x7352537175bab5a775965296b584927352737632957185715471b7903270974075bab584857154717031b790b490974075bab584b084b7938473547185417341973175317031))).map Grid.toRows)
private def box27679_12_gram133_run0 : Option (Grid 12) := box27679_12_gram133_run0Rows.map Grid.ofRows
private theorem box27679_12_gram133_run0_eq : (box27679_12_gram132_left.bind (run row27679Orientation.signs 32 0x7352537175bab5a775965296b584927352737632957185715471b7903270974075bab584857154717031b790b490974075bab584b084b7938473547185417341973175317031)) = box27679_12_gram133_run0 := by decide +kernel

private def box27679_12_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram133_run0.bind (run row27679Orientation.signs 3 0x7352537175ba))).map Grid.toRows)
private def box27679_12_gram133_run32 : Option (Grid 12) := box27679_12_gram133_run32Rows.map Grid.ofRows
private theorem box27679_12_gram133_run32_eq : (box27679_12_gram133_run0.bind (run row27679Orientation.signs 3 0x7352537175ba)) = box27679_12_gram133_run32 := by decide +kernel

private theorem box27679_12_gram133_run : box27679_12_gram132_left.bind (run row27679Orientation.signs 35 0x7352537175bab5a775965296b584927352737632957185715471b7903270974075bab584857154717031b790b490974075bab584b084b7938473547185417341973175317031) = box27679_12_gram133_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x7352537175bab5a775965296b584927352737632957185715471b7903270974075bab584857154717031b790b490974075bab584b084b7938473547185417341973175317031 box27679_12_gram133_run0_eq (box27679_12_gram133_run32_eq)

def box27679_12_gram133 : Tree 12 := .close 35 0x7352537175bab5a775965296b584927352737632957185715471b7903270974075bab584857154717031b790b490974075bab584b084b7938473547185417341973175317031
private theorem box27679_12_gram133_checked : box27679_12_gram133.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram132_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram133_run (by decide +kernel)

private def box27679_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram132_right.bind (run row27679Orientation.signs 32 0xa8b4a8b1a471a1b8b1a7b7a5a175b584b184a85475328571a47154715371b49075bab5a75296b584527375329571857154715371b79075bab5a75296a175b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b49075ba75965296b584b084927352737632957185715471b790b4903270974075bab084b5717031b790b490974075bab184b084b7838473b571974173417031b190))).map Grid.toRows)
private def box27679_12_gram134_run0 : Option (Grid 12) := box27679_12_gram134_run0Rows.map Grid.ofRows
private theorem box27679_12_gram134_run0_eq : (box27679_12_gram132_right.bind (run row27679Orientation.signs 32 0xa8b4a8b1a471a1b8b1a7b7a5a175b584b184a85475328571a47154715371b49075bab5a75296b584527375329571857154715371b79075bab5a75296a175b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b49075ba75965296b584b084927352737632957185715471b790b4903270974075bab084b5717031b790b490974075bab184b084b7838473b571974173417031b190)) = box27679_12_gram134_run0 := by decide +kernel

private def box27679_12_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram134_run0.bind (run row27679Orientation.signs 32 0xa8b4a8b1a471a1b8b1a7b7a5a175b584b184a85475328571a47154715371b49075bab5a75296b584527375329571857154715371b79075bab5a75296a175b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b490))).map Grid.toRows)
private def box27679_12_gram134_run32 : Option (Grid 12) := box27679_12_gram134_run32Rows.map Grid.ofRows
private theorem box27679_12_gram134_run32_eq : (box27679_12_gram134_run0.bind (run row27679Orientation.signs 32 0xa8b4a8b1a471a1b8b1a7b7a5a175b584b184a85475328571a47154715371b49075bab5a75296b584527375329571857154715371b79075bab5a75296a175b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b490)) = box27679_12_gram134_run32 := by decide +kernel

private def box27679_12_gram134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram134_run32.bind (run row27679Orientation.signs 32 0xa8b4a8b1a471a1b8b1a7b7a5a175b584b184a85475328571a47154715371b49075bab5a75296b584527375329571857154715371b79075bab5a75296a175b584b084))).map Grid.toRows)
private def box27679_12_gram134_run64 : Option (Grid 12) := box27679_12_gram134_run64Rows.map Grid.ofRows
private theorem box27679_12_gram134_run64_eq : (box27679_12_gram134_run32.bind (run row27679Orientation.signs 32 0xa8b4a8b1a471a1b8b1a7b7a5a175b584b184a85475328571a47154715371b49075bab5a75296b584527375329571857154715371b79075bab5a75296a175b584b084)) = box27679_12_gram134_run64 := by decide +kernel

private def box27679_12_gram134_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram134_run64.bind (run row27679Orientation.signs 1 0xa8b4))).map Grid.toRows)
private def box27679_12_gram134_run96 : Option (Grid 12) := box27679_12_gram134_run96Rows.map Grid.ofRows
private theorem box27679_12_gram134_run96_eq : (box27679_12_gram134_run64.bind (run row27679Orientation.signs 1 0xa8b4)) = box27679_12_gram134_run96 := by decide +kernel

private theorem box27679_12_gram134_run : box27679_12_gram132_right.bind (run row27679Orientation.signs 97 0xa8b4a8b1a471a1b8b1a7b7a5a175b584b184a85475328571a47154715371b49075bab5a75296b584527375329571857154715371b79075bab5a75296a175b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b49075ba75965296b584b084927352737632957185715471b790b4903270974075bab084b5717031b790b490974075bab184b084b7838473b571974173417031b190) = box27679_12_gram134_run96 :=
  run_from_eq row27679Orientation.signs 32 65 0xa8b4a8b1a471a1b8b1a7b7a5a175b584b184a85475328571a47154715371b49075bab5a75296b584527375329571857154715371b79075bab5a75296a175b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b49075ba75965296b584b084927352737632957185715471b790b4903270974075bab084b5717031b790b490974075bab184b084b7838473b571974173417031b190 box27679_12_gram134_run0_eq (run_from_eq row27679Orientation.signs 32 33 0xa8b4a8b1a471a1b8b1a7b7a5a175b584b184a85475328571a47154715371b49075bab5a75296b584527375329571857154715371b79075bab5a75296a175b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b490 box27679_12_gram134_run32_eq (run_from_eq row27679Orientation.signs 32 1 0xa8b4a8b1a471a1b8b1a7b7a5a175b584b184a85475328571a47154715371b49075bab5a75296b584527375329571857154715371b79075bab5a75296a175b584b084 box27679_12_gram134_run64_eq (box27679_12_gram134_run96_eq)))

def box27679_12_gram134 : Tree 12 := .close 97 0xa8b4a8b1a471a1b8b1a7b7a5a175b584b184a85475328571a47154715371b49075bab5a75296b584527375329571857154715371b79075bab5a75296a175b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b49075ba5296b584b084527375329571857154715371b790b49075ba75965296b584b084927352737632957185715471b790b4903270974075bab084b5717031b790b490974075bab184b084b7838473b571974173417031b190
private theorem box27679_12_gram134_checked : box27679_12_gram134.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram132_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram134_run (by decide +kernel)

def box27679_12_gram132 : Tree 12 := .split 43 0x75bab084b790b490b510b0845041547175bab790b490b51050415471b19075bab084b790b490b510b084b490b190b084b490b084b490b184b084b49097409140b084b193819384739843914390438043704350414031 1 7 (-105086184212145) box27679_12_gram133 box27679_12_gram134
private theorem box27679_12_gram132_checked : box27679_12_gram132.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram131_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram132_run box27679_12_gram132_left_eq box27679_12_gram132_right_eq box27679_12_gram133_checked box27679_12_gram134_checked

private def box27679_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram131_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_12_gram135_run0 : Option (Grid 12) := box27679_12_gram135_run0Rows.map Grid.ofRows
private theorem box27679_12_gram135_run0_eq : (box27679_12_gram131_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_12_gram135_run0 := by decide +kernel

private theorem box27679_12_gram135_run : box27679_12_gram131_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_12_gram135_run0 :=
  box27679_12_gram135_run0_eq

def box27679_12_gram135 : Tree 12 := .close 1 0x7043
private theorem box27679_12_gram135_checked : box27679_12_gram135.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram131_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram135_run (by decide +kernel)

def box27679_12_gram131 : Tree 12 := .split 4 0x7031b78354717341 3 4 (173301970832734) box27679_12_gram132 box27679_12_gram135
private theorem box27679_12_gram131_checked : box27679_12_gram131.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram129_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram131_run box27679_12_gram131_left_eq box27679_12_gram131_right_eq box27679_12_gram132_checked box27679_12_gram135_checked

def box27679_12_gram129 : Tree 12 := .split 0 0x0 1 7 (-112570697333015) box27679_12_gram130 box27679_12_gram131
private theorem box27679_12_gram129_checked : box27679_12_gram129.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram127_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram129_run box27679_12_gram129_left_eq box27679_12_gram129_right_eq box27679_12_gram130_checked box27679_12_gram131_checked

def box27679_12_gram127 : Tree 12 := .split 1 0xb384 1 7 (-127539723574755) box27679_12_gram128 box27679_12_gram129
theorem box27679_12_gram127_checked : box27679_12_gram127.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram53_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram127_run box27679_12_gram127_left_eq box27679_12_gram127_right_eq box27679_12_gram128_checked box27679_12_gram129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
