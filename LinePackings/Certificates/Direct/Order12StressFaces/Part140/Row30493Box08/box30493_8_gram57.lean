module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

/-! # Gram checks for row 30493 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_8_gram57_run : box30493_8_gram27_right.bind (run row30493Orientation.signs 0 0x0) = box30493_8_gram27_right :=
  run_from_zero row30493Orientation.signs 0 box30493_8_gram27_right

private def box30493_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram27_right 0 0 2 3 (80006588117722) false).map Grid.toRows)
private def box30493_8_gram57_left : Option (Grid 12) := box30493_8_gram57_leftRows.map Grid.ofRows
private theorem box30493_8_gram57_left_eq : splitChild? row30493Orientation.signs box30493_8_gram27_right 0 0 2 3 (80006588117722) false = box30493_8_gram57_left := by decide +kernel

private def box30493_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram27_right 0 0 2 3 (80006588117722) true).map Grid.toRows)
private def box30493_8_gram57_right : Option (Grid 12) := box30493_8_gram57_rightRows.map Grid.ofRows
private theorem box30493_8_gram57_right_eq : splitChild? row30493Orientation.signs box30493_8_gram27_right 0 0 2 3 (80006588117722) true = box30493_8_gram57_right := by decide +kernel

private def box30493_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram57_left.bind (run row30493Orientation.signs 1 0x8720))).map Grid.toRows)
private def box30493_8_gram58_run0 : Option (Grid 12) := box30493_8_gram58_run0Rows.map Grid.ofRows
private theorem box30493_8_gram58_run0_eq : (box30493_8_gram57_left.bind (run row30493Orientation.signs 1 0x8720)) = box30493_8_gram58_run0 := by decide +kernel

private theorem box30493_8_gram58_run : box30493_8_gram57_left.bind (run row30493Orientation.signs 1 0x8720) = box30493_8_gram58_run0 :=
  box30493_8_gram58_run0_eq

private def box30493_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram58_run0 0 0 3 5 (-80006588117722) false).map Grid.toRows)
private def box30493_8_gram58_left : Option (Grid 12) := box30493_8_gram58_leftRows.map Grid.ofRows
private theorem box30493_8_gram58_left_eq : splitChild? row30493Orientation.signs box30493_8_gram58_run0 0 0 3 5 (-80006588117722) false = box30493_8_gram58_left := by decide +kernel

private def box30493_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram58_run0 0 0 3 5 (-80006588117722) true).map Grid.toRows)
private def box30493_8_gram58_right : Option (Grid 12) := box30493_8_gram58_rightRows.map Grid.ofRows
private theorem box30493_8_gram58_right_eq : splitChild? row30493Orientation.signs box30493_8_gram58_run0 0 0 3 5 (-80006588117722) true = box30493_8_gram58_right := by decide +kernel

private theorem box30493_8_gram59_run : box30493_8_gram58_left.bind (run row30493Orientation.signs 0 0x0) = box30493_8_gram58_left :=
  run_from_zero row30493Orientation.signs 0 box30493_8_gram58_left

private def box30493_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram58_left 0 0 2 3 (74229032745759) false).map Grid.toRows)
private def box30493_8_gram59_left : Option (Grid 12) := box30493_8_gram59_leftRows.map Grid.ofRows
private theorem box30493_8_gram59_left_eq : splitChild? row30493Orientation.signs box30493_8_gram58_left 0 0 2 3 (74229032745759) false = box30493_8_gram59_left := by decide +kernel

private def box30493_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram58_left 0 0 2 3 (74229032745759) true).map Grid.toRows)
private def box30493_8_gram59_right : Option (Grid 12) := box30493_8_gram59_rightRows.map Grid.ofRows
private theorem box30493_8_gram59_right_eq : splitChild? row30493Orientation.signs box30493_8_gram58_left 0 0 2 3 (74229032745759) true = box30493_8_gram59_right := by decide +kernel

private def box30493_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram59_left.bind (run row30493Orientation.signs 32 0x861081bab1a8a194a1b3a982a382a2b3a3828160b17591756175a2b3a2838173973271203120a3b892b6b8968073b953b8539853983287327632b1602150b375b0759563b263875386538253635260529532753270325032))).map Grid.toRows)
private def box30493_8_gram60_run0 : Option (Grid 12) := box30493_8_gram60_run0Rows.map Grid.ofRows
private theorem box30493_8_gram60_run0_eq : (box30493_8_gram59_left.bind (run row30493Orientation.signs 32 0x861081bab1a8a194a1b3a982a382a2b3a3828160b17591756175a2b3a2838173973271203120a3b892b6b8968073b953b8539853983287327632b1602150b375b0759563b263875386538253635260529532753270325032)) = box30493_8_gram60_run0 := by decide +kernel

private def box30493_8_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram60_run0.bind (run row30493Orientation.signs 12 0x861081bab1a8a194a1b3a982a382a2b3a3828160b1759175))).map Grid.toRows)
private def box30493_8_gram60_run32 : Option (Grid 12) := box30493_8_gram60_run32Rows.map Grid.ofRows
private theorem box30493_8_gram60_run32_eq : (box30493_8_gram60_run0.bind (run row30493Orientation.signs 12 0x861081bab1a8a194a1b3a982a382a2b3a3828160b1759175)) = box30493_8_gram60_run32 := by decide +kernel

private theorem box30493_8_gram60_run : box30493_8_gram59_left.bind (run row30493Orientation.signs 44 0x861081bab1a8a194a1b3a982a382a2b3a3828160b17591756175a2b3a2838173973271203120a3b892b6b8968073b953b8539853983287327632b1602150b375b0759563b263875386538253635260529532753270325032) = box30493_8_gram60_run32 :=
  run_from_eq row30493Orientation.signs 32 12 0x861081bab1a8a194a1b3a982a382a2b3a3828160b17591756175a2b3a2838173973271203120a3b892b6b8968073b953b8539853983287327632b1602150b375b0759563b263875386538253635260529532753270325032 box30493_8_gram60_run0_eq (box30493_8_gram60_run32_eq)

def box30493_8_gram60 : Tree 12 := .close 44 0x861081bab1a8a194a1b3a982a382a2b3a3828160b17591756175a2b3a2838173973271203120a3b892b6b8968073b953b8539853983287327632b1602150b375b0759563b263875386538253635260529532753270325032
private theorem box30493_8_gram60_checked : box30493_8_gram60.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram59_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram60_run (by decide +kernel)

private def box30493_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram59_right.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982a382b431a280b1a4a194a2b3a0b3a982a3824391a051b431a5b791a4a194a5b3a2b3a1b3a982a382439191a4a7b3a2b3a1b3a982a382a2b3a382a2b3a083a382a2b3a382a2b3a382b194a2b3a3828160b17591756175a2b3a28371203120a3b892b68073b953b85398538732b8602150b375b075978380739563b26387538653765382536352605298329532753270325032))).map Grid.toRows)
private def box30493_8_gram61_run0 : Option (Grid 12) := box30493_8_gram61_run0Rows.map Grid.ofRows
private theorem box30493_8_gram61_run0_eq : (box30493_8_gram59_right.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982a382b431a280b1a4a194a2b3a0b3a982a3824391a051b431a5b791a4a194a5b3a2b3a1b3a982a382439191a4a7b3a2b3a1b3a982a382a2b3a382a2b3a083a382a2b3a382a2b3a382b194a2b3a3828160b17591756175a2b3a28371203120a3b892b68073b953b85398538732b8602150b375b075978380739563b26387538653765382536352605298329532753270325032)) = box30493_8_gram61_run0 := by decide +kernel

private def box30493_8_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram61_run0.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982a382b431a280b1a4a194a2b3a0b3a982a3824391a051b431a5b791a4a194a5b3a2b3a1b3a982a382439191a4a7b3a2b3a1b3a982a382a2b3a382a2b3a083a382a2b3a382a2b3a382b194a2b3a3828160b175))).map Grid.toRows)
private def box30493_8_gram61_run32 : Option (Grid 12) := box30493_8_gram61_run32Rows.map Grid.ofRows
private theorem box30493_8_gram61_run32_eq : (box30493_8_gram61_run0.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982a382b431a280b1a4a194a2b3a0b3a982a3824391a051b431a5b791a4a194a5b3a2b3a1b3a982a382439191a4a7b3a2b3a1b3a982a382a2b3a382a2b3a083a382a2b3a382a2b3a382b194a2b3a3828160b175)) = box30493_8_gram61_run32 := by decide +kernel

private def box30493_8_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram61_run32.bind (run row30493Orientation.signs 14 0x81bab1a4a194a1b3a982a382b431a280b1a4a194a2b3a0b3a982a382))).map Grid.toRows)
private def box30493_8_gram61_run64 : Option (Grid 12) := box30493_8_gram61_run64Rows.map Grid.ofRows
private theorem box30493_8_gram61_run64_eq : (box30493_8_gram61_run32.bind (run row30493Orientation.signs 14 0x81bab1a4a194a1b3a982a382b431a280b1a4a194a2b3a0b3a982a382)) = box30493_8_gram61_run64 := by decide +kernel

private theorem box30493_8_gram61_run : box30493_8_gram59_right.bind (run row30493Orientation.signs 78 0x81bab1a4a194a1b3a982a382b431a280b1a4a194a2b3a0b3a982a3824391a051b431a5b791a4a194a5b3a2b3a1b3a982a382439191a4a7b3a2b3a1b3a982a382a2b3a382a2b3a083a382a2b3a382a2b3a382b194a2b3a3828160b17591756175a2b3a28371203120a3b892b68073b953b85398538732b8602150b375b075978380739563b26387538653765382536352605298329532753270325032) = box30493_8_gram61_run64 :=
  run_from_eq row30493Orientation.signs 32 46 0x81bab1a4a194a1b3a982a382b431a280b1a4a194a2b3a0b3a982a3824391a051b431a5b791a4a194a5b3a2b3a1b3a982a382439191a4a7b3a2b3a1b3a982a382a2b3a382a2b3a083a382a2b3a382a2b3a382b194a2b3a3828160b17591756175a2b3a28371203120a3b892b68073b953b85398538732b8602150b375b075978380739563b26387538653765382536352605298329532753270325032 box30493_8_gram61_run0_eq (run_from_eq row30493Orientation.signs 32 14 0x81bab1a4a194a1b3a982a382b431a280b1a4a194a2b3a0b3a982a3824391a051b431a5b791a4a194a5b3a2b3a1b3a982a382439191a4a7b3a2b3a1b3a982a382a2b3a382a2b3a083a382a2b3a382a2b3a382b194a2b3a3828160b175 box30493_8_gram61_run32_eq (box30493_8_gram61_run64_eq))

def box30493_8_gram61 : Tree 12 := .close 78 0x81bab1a4a194a1b3a982a382b431a280b1a4a194a2b3a0b3a982a3824391a051b431a5b791a4a194a5b3a2b3a1b3a982a382439191a4a7b3a2b3a1b3a982a382a2b3a382a2b3a083a382a2b3a382a2b3a382b194a2b3a3828160b17591756175a2b3a28371203120a3b892b68073b953b85398538732b8602150b375b075978380739563b26387538653765382536352605298329532753270325032
private theorem box30493_8_gram61_checked : box30493_8_gram61.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram59_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram61_run (by decide +kernel)

def box30493_8_gram59 : Tree 12 := .split 0 0x0 2 3 (74229032745759) box30493_8_gram60 box30493_8_gram61
private theorem box30493_8_gram59_checked : box30493_8_gram59.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram58_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram59_run box30493_8_gram59_left_eq box30493_8_gram59_right_eq box30493_8_gram60_checked box30493_8_gram61_checked

private def box30493_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram58_right.bind (run row30493Orientation.signs 16 0xa2b7a7b3712092b6b953b8539853b25371602150b37595636352605275325032))).map Grid.toRows)
private def box30493_8_gram62_run0 : Option (Grid 12) := box30493_8_gram62_run0Rows.map Grid.ofRows
private theorem box30493_8_gram62_run0_eq : (box30493_8_gram58_right.bind (run row30493Orientation.signs 16 0xa2b7a7b3712092b6b953b8539853b25371602150b37595636352605275325032)) = box30493_8_gram62_run0 := by decide +kernel

private theorem box30493_8_gram62_run : box30493_8_gram58_right.bind (run row30493Orientation.signs 16 0xa2b7a7b3712092b6b953b8539853b25371602150b37595636352605275325032) = box30493_8_gram62_run0 :=
  box30493_8_gram62_run0_eq

private def box30493_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram62_run0 0 0 2 3 (74229032745759) false).map Grid.toRows)
private def box30493_8_gram62_left : Option (Grid 12) := box30493_8_gram62_leftRows.map Grid.ofRows
private theorem box30493_8_gram62_left_eq : splitChild? row30493Orientation.signs box30493_8_gram62_run0 0 0 2 3 (74229032745759) false = box30493_8_gram62_left := by decide +kernel

private def box30493_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram62_run0 0 0 2 3 (74229032745759) true).map Grid.toRows)
private def box30493_8_gram62_right : Option (Grid 12) := box30493_8_gram62_rightRows.map Grid.ofRows
private theorem box30493_8_gram62_right_eq : splitChild? row30493Orientation.signs box30493_8_gram62_run0 0 0 2 3 (74229032745759) true = box30493_8_gram62_right := by decide +kernel

private def box30493_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram62_left.bind (run row30493Orientation.signs 32 0x71b57195b1a491a4a194a1b3a982a382b431a231b175a194a2b3a1b3a982a382983243917120312092b69175a2b3b9539753b16071602150a3b8b89676b5b375b17561757683b5639563b263b063b9538753865382536352605298329532753270325032))).map Grid.toRows)
private def box30493_8_gram63_run0 : Option (Grid 12) := box30493_8_gram63_run0Rows.map Grid.ofRows
private theorem box30493_8_gram63_run0_eq : (box30493_8_gram62_left.bind (run row30493Orientation.signs 32 0x71b57195b1a491a4a194a1b3a982a382b431a231b175a194a2b3a1b3a982a382983243917120312092b69175a2b3b9539753b16071602150a3b8b89676b5b375b17561757683b5639563b263b063b9538753865382536352605298329532753270325032)) = box30493_8_gram63_run0 := by decide +kernel

private def box30493_8_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram63_run0.bind (run row30493Orientation.signs 18 0x71b57195b1a491a4a194a1b3a982a382b431a231b175a194a2b3a1b3a982a38298324391))).map Grid.toRows)
private def box30493_8_gram63_run32 : Option (Grid 12) := box30493_8_gram63_run32Rows.map Grid.ofRows
private theorem box30493_8_gram63_run32_eq : (box30493_8_gram63_run0.bind (run row30493Orientation.signs 18 0x71b57195b1a491a4a194a1b3a982a382b431a231b175a194a2b3a1b3a982a38298324391)) = box30493_8_gram63_run32 := by decide +kernel

private theorem box30493_8_gram63_run : box30493_8_gram62_left.bind (run row30493Orientation.signs 50 0x71b57195b1a491a4a194a1b3a982a382b431a231b175a194a2b3a1b3a982a382983243917120312092b69175a2b3b9539753b16071602150a3b8b89676b5b375b17561757683b5639563b263b063b9538753865382536352605298329532753270325032) = box30493_8_gram63_run32 :=
  run_from_eq row30493Orientation.signs 32 18 0x71b57195b1a491a4a194a1b3a982a382b431a231b175a194a2b3a1b3a982a382983243917120312092b69175a2b3b9539753b16071602150a3b8b89676b5b375b17561757683b5639563b263b063b9538753865382536352605298329532753270325032 box30493_8_gram63_run0_eq (box30493_8_gram63_run32_eq)

def box30493_8_gram63 : Tree 12 := .close 50 0x71b57195b1a491a4a194a1b3a982a382b431a231b175a194a2b3a1b3a982a382983243917120312092b69175a2b3b9539753b16071602150a3b8b89676b5b375b17561757683b5639563b263b063b9538753865382536352605298329532753270325032
private theorem box30493_8_gram63_checked : box30493_8_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram62_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram63_run (by decide +kernel)

private def box30493_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram62_right.bind (run row30493Orientation.signs 32 0x821081bab1a8a194a1b3b853a982a382a281a28092b6b194a194a2b3b953a982a382a061a051a680a5b3a2b3a1b3a0b3a083a3828160a5b7b17591756175b075a2b3a382a2b37160812071203120a3b892b6b89676b5b3758073b563b953b85398539753983287322150b37576839563b263b063875386538253635260529532753270325032))).map Grid.toRows)
private def box30493_8_gram64_run0 : Option (Grid 12) := box30493_8_gram64_run0Rows.map Grid.ofRows
private theorem box30493_8_gram64_run0_eq : (box30493_8_gram62_right.bind (run row30493Orientation.signs 32 0x821081bab1a8a194a1b3b853a982a382a281a28092b6b194a194a2b3b953a982a382a061a051a680a5b3a2b3a1b3a0b3a083a3828160a5b7b17591756175b075a2b3a382a2b37160812071203120a3b892b6b89676b5b3758073b563b953b85398539753983287322150b37576839563b263b063875386538253635260529532753270325032)) = box30493_8_gram64_run0 := by decide +kernel

private def box30493_8_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram64_run0.bind (run row30493Orientation.signs 32 0x821081bab1a8a194a1b3b853a982a382a281a28092b6b194a194a2b3b953a982a382a061a051a680a5b3a2b3a1b3a0b3a083a3828160a5b7b17591756175b075a2b3a382a2b3))).map Grid.toRows)
private def box30493_8_gram64_run32 : Option (Grid 12) := box30493_8_gram64_run32Rows.map Grid.ofRows
private theorem box30493_8_gram64_run32_eq : (box30493_8_gram64_run0.bind (run row30493Orientation.signs 32 0x821081bab1a8a194a1b3b853a982a382a281a28092b6b194a194a2b3b953a982a382a061a051a680a5b3a2b3a1b3a0b3a083a3828160a5b7b17591756175b075a2b3a382a2b3)) = box30493_8_gram64_run32 := by decide +kernel

private def box30493_8_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram64_run32.bind (run row30493Orientation.signs 3 0x821081bab1a8))).map Grid.toRows)
private def box30493_8_gram64_run64 : Option (Grid 12) := box30493_8_gram64_run64Rows.map Grid.ofRows
private theorem box30493_8_gram64_run64_eq : (box30493_8_gram64_run32.bind (run row30493Orientation.signs 3 0x821081bab1a8)) = box30493_8_gram64_run64 := by decide +kernel

private theorem box30493_8_gram64_run : box30493_8_gram62_right.bind (run row30493Orientation.signs 67 0x821081bab1a8a194a1b3b853a982a382a281a28092b6b194a194a2b3b953a982a382a061a051a680a5b3a2b3a1b3a0b3a083a3828160a5b7b17591756175b075a2b3a382a2b37160812071203120a3b892b6b89676b5b3758073b563b953b85398539753983287322150b37576839563b263b063875386538253635260529532753270325032) = box30493_8_gram64_run64 :=
  run_from_eq row30493Orientation.signs 32 35 0x821081bab1a8a194a1b3b853a982a382a281a28092b6b194a194a2b3b953a982a382a061a051a680a5b3a2b3a1b3a0b3a083a3828160a5b7b17591756175b075a2b3a382a2b37160812071203120a3b892b6b89676b5b3758073b563b953b85398539753983287322150b37576839563b263b063875386538253635260529532753270325032 box30493_8_gram64_run0_eq (run_from_eq row30493Orientation.signs 32 3 0x821081bab1a8a194a1b3b853a982a382a281a28092b6b194a194a2b3b953a982a382a061a051a680a5b3a2b3a1b3a0b3a083a3828160a5b7b17591756175b075a2b3a382a2b3 box30493_8_gram64_run32_eq (box30493_8_gram64_run64_eq))

def box30493_8_gram64 : Tree 12 := .close 67 0x821081bab1a8a194a1b3b853a982a382a281a28092b6b194a194a2b3b953a982a382a061a051a680a5b3a2b3a1b3a0b3a083a3828160a5b7b17591756175b075a2b3a382a2b37160812071203120a3b892b6b89676b5b3758073b563b953b85398539753983287322150b37576839563b263b063875386538253635260529532753270325032
private theorem box30493_8_gram64_checked : box30493_8_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram62_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram64_run (by decide +kernel)

def box30493_8_gram62 : Tree 12 := .split 16 0xa2b7a7b3712092b6b953b8539853b25371602150b37595636352605275325032 2 3 (74229032745759) box30493_8_gram63 box30493_8_gram64
private theorem box30493_8_gram62_checked : box30493_8_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram58_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram62_run box30493_8_gram62_left_eq box30493_8_gram62_right_eq box30493_8_gram63_checked box30493_8_gram64_checked

def box30493_8_gram58 : Tree 12 := .split 1 0x8720 3 5 (-80006588117722) box30493_8_gram59 box30493_8_gram62
private theorem box30493_8_gram58_checked : box30493_8_gram58.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram57_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram58_run box30493_8_gram58_left_eq box30493_8_gram58_right_eq box30493_8_gram59_checked box30493_8_gram62_checked

private def box30493_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram57_right.bind (run row30493Orientation.signs 1 0x8720))).map Grid.toRows)
private def box30493_8_gram65_run0 : Option (Grid 12) := box30493_8_gram65_run0Rows.map Grid.ofRows
private theorem box30493_8_gram65_run0_eq : (box30493_8_gram57_right.bind (run row30493Orientation.signs 1 0x8720)) = box30493_8_gram65_run0 := by decide +kernel

private theorem box30493_8_gram65_run : box30493_8_gram57_right.bind (run row30493Orientation.signs 1 0x8720) = box30493_8_gram65_run0 :=
  box30493_8_gram65_run0_eq

private def box30493_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram65_run0 0 0 3 5 (-80006588117722) false).map Grid.toRows)
private def box30493_8_gram65_left : Option (Grid 12) := box30493_8_gram65_leftRows.map Grid.ofRows
private theorem box30493_8_gram65_left_eq : splitChild? row30493Orientation.signs box30493_8_gram65_run0 0 0 3 5 (-80006588117722) false = box30493_8_gram65_left := by decide +kernel

private def box30493_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram65_run0 0 0 3 5 (-80006588117722) true).map Grid.toRows)
private def box30493_8_gram65_right : Option (Grid 12) := box30493_8_gram65_rightRows.map Grid.ofRows
private theorem box30493_8_gram65_right_eq : splitChild? row30493Orientation.signs box30493_8_gram65_run0 0 0 3 5 (-80006588117722) true = box30493_8_gram65_right := by decide +kernel

private theorem box30493_8_gram66_run : box30493_8_gram65_left.bind (run row30493Orientation.signs 0 0x0) = box30493_8_gram65_left :=
  run_from_zero row30493Orientation.signs 0 box30493_8_gram65_left

private def box30493_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram65_left 0 0 2 3 (85784143489685) false).map Grid.toRows)
private def box30493_8_gram66_left : Option (Grid 12) := box30493_8_gram66_leftRows.map Grid.ofRows
private theorem box30493_8_gram66_left_eq : splitChild? row30493Orientation.signs box30493_8_gram65_left 0 0 2 3 (85784143489685) false = box30493_8_gram66_left := by decide +kernel

private def box30493_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram65_left 0 0 2 3 (85784143489685) true).map Grid.toRows)
private def box30493_8_gram66_right : Option (Grid 12) := box30493_8_gram66_rightRows.map Grid.ofRows
private theorem box30493_8_gram66_right_eq : splitChild? row30493Orientation.signs box30493_8_gram65_left 0 0 2 3 (85784143489685) true = box30493_8_gram66_right := by decide +kernel

private def box30493_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram66_left.bind (run row30493Orientation.signs 8 0x21507120b37521539532753270325032))).map Grid.toRows)
private def box30493_8_gram67_run0 : Option (Grid 12) := box30493_8_gram67_run0Rows.map Grid.ofRows
private theorem box30493_8_gram67_run0_eq : (box30493_8_gram66_left.bind (run row30493Orientation.signs 8 0x21507120b37521539532753270325032)) = box30493_8_gram67_run0 := by decide +kernel

private theorem box30493_8_gram67_run : box30493_8_gram66_left.bind (run row30493Orientation.signs 8 0x21507120b37521539532753270325032) = box30493_8_gram67_run0 :=
  box30493_8_gram67_run0_eq

private def box30493_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram67_run0 0 0 3 5 (-85784143489685) false).map Grid.toRows)
private def box30493_8_gram67_left : Option (Grid 12) := box30493_8_gram67_leftRows.map Grid.ofRows
private theorem box30493_8_gram67_left_eq : splitChild? row30493Orientation.signs box30493_8_gram67_run0 0 0 3 5 (-85784143489685) false = box30493_8_gram67_left := by decide +kernel

private def box30493_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram67_run0 0 0 3 5 (-85784143489685) true).map Grid.toRows)
private def box30493_8_gram67_right : Option (Grid 12) := box30493_8_gram67_rightRows.map Grid.ofRows
private theorem box30493_8_gram67_right_eq : splitChild? row30493Orientation.signs box30493_8_gram67_run0 0 0 3 5 (-85784143489685) true = box30493_8_gram67_right := by decide +kernel

private def box30493_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram67_left.bind (run row30493Orientation.signs 32 0x81bab194a194a1b3a9828120a3b89286b1759175b194a2b39783a283b9539853b86071203120a3b8b3759175b07580739563b263a263b853875386538253215363526052953275325032))).map Grid.toRows)
private def box30493_8_gram68_run0 : Option (Grid 12) := box30493_8_gram68_run0Rows.map Grid.ofRows
private theorem box30493_8_gram68_run0_eq : (box30493_8_gram67_left.bind (run row30493Orientation.signs 32 0x81bab194a194a1b3a9828120a3b89286b1759175b194a2b39783a283b9539853b86071203120a3b8b3759175b07580739563b263a263b853875386538253215363526052953275325032)) = box30493_8_gram68_run0 := by decide +kernel

private def box30493_8_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram68_run0.bind (run row30493Orientation.signs 5 0x81bab194a194a1b3a982))).map Grid.toRows)
private def box30493_8_gram68_run32 : Option (Grid 12) := box30493_8_gram68_run32Rows.map Grid.ofRows
private theorem box30493_8_gram68_run32_eq : (box30493_8_gram68_run0.bind (run row30493Orientation.signs 5 0x81bab194a194a1b3a982)) = box30493_8_gram68_run32 := by decide +kernel

private theorem box30493_8_gram68_run : box30493_8_gram67_left.bind (run row30493Orientation.signs 37 0x81bab194a194a1b3a9828120a3b89286b1759175b194a2b39783a283b9539853b86071203120a3b8b3759175b07580739563b263a263b853875386538253215363526052953275325032) = box30493_8_gram68_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x81bab194a194a1b3a9828120a3b89286b1759175b194a2b39783a283b9539853b86071203120a3b8b3759175b07580739563b263a263b853875386538253215363526052953275325032 box30493_8_gram68_run0_eq (box30493_8_gram68_run32_eq)

def box30493_8_gram68 : Tree 12 := .close 37 0x81bab194a194a1b3a9828120a3b89286b1759175b194a2b39783a283b9539853b86071203120a3b8b3759175b07580739563b263a263b853875386538253215363526052953275325032
private theorem box30493_8_gram68_checked : box30493_8_gram68.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram67_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram68_run (by decide +kernel)

private def box30493_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram67_right.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982b43131209286b1759175b194a2b3a283b9539853975398324391215071203120a3b8b896b975b3759175978398639563b263b8539853875386538253635275325032))).map Grid.toRows)
private def box30493_8_gram69_run0 : Option (Grid 12) := box30493_8_gram69_run0Rows.map Grid.ofRows
private theorem box30493_8_gram69_run0_eq : (box30493_8_gram67_right.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3a982b43131209286b1759175b194a2b3a283b9539853975398324391215071203120a3b8b896b975b3759175978398639563b263b8539853875386538253635275325032)) = box30493_8_gram69_run0 := by decide +kernel

private def box30493_8_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram69_run0.bind (run row30493Orientation.signs 5 0xb1a4a194a1b3a982b431))).map Grid.toRows)
private def box30493_8_gram69_run32 : Option (Grid 12) := box30493_8_gram69_run32Rows.map Grid.ofRows
private theorem box30493_8_gram69_run32_eq : (box30493_8_gram69_run0.bind (run row30493Orientation.signs 5 0xb1a4a194a1b3a982b431)) = box30493_8_gram69_run32 := by decide +kernel

private theorem box30493_8_gram69_run : box30493_8_gram67_right.bind (run row30493Orientation.signs 37 0xb1a4a194a1b3a982b43131209286b1759175b194a2b3a283b9539853975398324391215071203120a3b8b896b975b3759175978398639563b263b8539853875386538253635275325032) = box30493_8_gram69_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0xb1a4a194a1b3a982b43131209286b1759175b194a2b3a283b9539853975398324391215071203120a3b8b896b975b3759175978398639563b263b8539853875386538253635275325032 box30493_8_gram69_run0_eq (box30493_8_gram69_run32_eq)

def box30493_8_gram69 : Tree 12 := .close 37 0xb1a4a194a1b3a982b43131209286b1759175b194a2b3a283b9539853975398324391215071203120a3b8b896b975b3759175978398639563b263b8539853875386538253635275325032
private theorem box30493_8_gram69_checked : box30493_8_gram69.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram67_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram69_run (by decide +kernel)

def box30493_8_gram67 : Tree 12 := .split 8 0x21507120b37521539532753270325032 3 5 (-85784143489685) box30493_8_gram68 box30493_8_gram69
private theorem box30493_8_gram67_checked : box30493_8_gram67.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram66_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram67_run box30493_8_gram67_left_eq box30493_8_gram67_right_eq box30493_8_gram68_checked box30493_8_gram69_checked

private def box30493_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram66_right.bind (run row30493Orientation.signs 8 0x21507120b37521539532753270325032))).map Grid.toRows)
private def box30493_8_gram70_run0 : Option (Grid 12) := box30493_8_gram70_run0Rows.map Grid.ofRows
private theorem box30493_8_gram70_run0_eq : (box30493_8_gram66_right.bind (run row30493Orientation.signs 8 0x21507120b37521539532753270325032)) = box30493_8_gram70_run0 := by decide +kernel

private theorem box30493_8_gram70_run : box30493_8_gram66_right.bind (run row30493Orientation.signs 8 0x21507120b37521539532753270325032) = box30493_8_gram70_run0 :=
  box30493_8_gram70_run0_eq

private def box30493_8_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram70_run0 0 0 3 5 (-85784143489685) false).map Grid.toRows)
private def box30493_8_gram70_left : Option (Grid 12) := box30493_8_gram70_leftRows.map Grid.ofRows
private theorem box30493_8_gram70_left_eq : splitChild? row30493Orientation.signs box30493_8_gram70_run0 0 0 3 5 (-85784143489685) false = box30493_8_gram70_left := by decide +kernel

private def box30493_8_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram70_run0 0 0 3 5 (-85784143489685) true).map Grid.toRows)
private def box30493_8_gram70_right : Option (Grid 12) := box30493_8_gram70_rightRows.map Grid.ofRows
private theorem box30493_8_gram70_right_eq : splitChild? row30493Orientation.signs box30493_8_gram70_run0 0 0 3 5 (-85784143489685) true = box30493_8_gram70_right := by decide +kernel

private def box30493_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram70_left.bind (run row30493Orientation.signs 32 0x81baa185b175b194a5b3b560712081baa3b8a185b975b1759175b075b194a5b397838173b9539853b860b5608160215071203120a3b8b3759175b07580739563b85387538653215363526052953275325032))).map Grid.toRows)
private def box30493_8_gram71_run0 : Option (Grid 12) := box30493_8_gram71_run0Rows.map Grid.ofRows
private theorem box30493_8_gram71_run0_eq : (box30493_8_gram70_left.bind (run row30493Orientation.signs 32 0x81baa185b175b194a5b3b560712081baa3b8a185b975b1759175b075b194a5b397838173b9539853b860b5608160215071203120a3b8b3759175b07580739563b85387538653215363526052953275325032)) = box30493_8_gram71_run0 := by decide +kernel

private def box30493_8_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram71_run0.bind (run row30493Orientation.signs 9 0x81baa185b175b194a5b3b560712081baa3b8))).map Grid.toRows)
private def box30493_8_gram71_run32 : Option (Grid 12) := box30493_8_gram71_run32Rows.map Grid.ofRows
private theorem box30493_8_gram71_run32_eq : (box30493_8_gram71_run0.bind (run row30493Orientation.signs 9 0x81baa185b175b194a5b3b560712081baa3b8)) = box30493_8_gram71_run32 := by decide +kernel

private theorem box30493_8_gram71_run : box30493_8_gram70_left.bind (run row30493Orientation.signs 41 0x81baa185b175b194a5b3b560712081baa3b8a185b975b1759175b075b194a5b397838173b9539853b860b5608160215071203120a3b8b3759175b07580739563b85387538653215363526052953275325032) = box30493_8_gram71_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x81baa185b175b194a5b3b560712081baa3b8a185b975b1759175b075b194a5b397838173b9539853b860b5608160215071203120a3b8b3759175b07580739563b85387538653215363526052953275325032 box30493_8_gram71_run0_eq (box30493_8_gram71_run32_eq)

def box30493_8_gram71 : Tree 12 := .close 41 0x81baa185b175b194a5b3b560712081baa3b8a185b975b1759175b075b194a5b397838173b9539853b860b5608160215071203120a3b8b3759175b07580739563b85387538653215363526052953275325032
private theorem box30493_8_gram71_checked : box30493_8_gram71.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram70_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram71_run (by decide +kernel)

private def box30493_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram70_right.bind (run row30493Orientation.signs 32 0x861081bab1756175b194a1b3b431812071203120a3b8b1759175b1949783b95398324391b860215071203120b3759175b0757683807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_8_gram72_run0 : Option (Grid 12) := box30493_8_gram72_run0Rows.map Grid.ofRows
private theorem box30493_8_gram72_run0_eq : (box30493_8_gram70_right.bind (run row30493Orientation.signs 32 0x861081bab1756175b194a1b3b431812071203120a3b8b1759175b1949783b95398324391b860215071203120b3759175b0757683807395638753865382536352605275325032)) = box30493_8_gram72_run0 := by decide +kernel

private def box30493_8_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram72_run0.bind (run row30493Orientation.signs 3 0x861081bab175))).map Grid.toRows)
private def box30493_8_gram72_run32 : Option (Grid 12) := box30493_8_gram72_run32Rows.map Grid.ofRows
private theorem box30493_8_gram72_run32_eq : (box30493_8_gram72_run0.bind (run row30493Orientation.signs 3 0x861081bab175)) = box30493_8_gram72_run32 := by decide +kernel

private theorem box30493_8_gram72_run : box30493_8_gram70_right.bind (run row30493Orientation.signs 35 0x861081bab1756175b194a1b3b431812071203120a3b8b1759175b1949783b95398324391b860215071203120b3759175b0757683807395638753865382536352605275325032) = box30493_8_gram72_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x861081bab1756175b194a1b3b431812071203120a3b8b1759175b1949783b95398324391b860215071203120b3759175b0757683807395638753865382536352605275325032 box30493_8_gram72_run0_eq (box30493_8_gram72_run32_eq)

def box30493_8_gram72 : Tree 12 := .close 35 0x861081bab1756175b194a1b3b431812071203120a3b8b1759175b1949783b95398324391b860215071203120b3759175b0757683807395638753865382536352605275325032
private theorem box30493_8_gram72_checked : box30493_8_gram72.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram70_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram72_run (by decide +kernel)

def box30493_8_gram70 : Tree 12 := .split 8 0x21507120b37521539532753270325032 3 5 (-85784143489685) box30493_8_gram71 box30493_8_gram72
private theorem box30493_8_gram70_checked : box30493_8_gram70.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram66_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram70_run box30493_8_gram70_left_eq box30493_8_gram70_right_eq box30493_8_gram71_checked box30493_8_gram72_checked

def box30493_8_gram66 : Tree 12 := .split 0 0x0 2 3 (85784143489685) box30493_8_gram67 box30493_8_gram70
private theorem box30493_8_gram66_checked : box30493_8_gram66.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram65_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram66_run box30493_8_gram66_left_eq box30493_8_gram66_right_eq box30493_8_gram67_checked box30493_8_gram70_checked

private theorem box30493_8_gram73_run : box30493_8_gram65_right.bind (run row30493Orientation.signs 0 0x0) = box30493_8_gram65_right :=
  run_from_zero row30493Orientation.signs 0 box30493_8_gram65_right

private def box30493_8_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram65_right 0 0 2 3 (85784143489685) false).map Grid.toRows)
private def box30493_8_gram73_left : Option (Grid 12) := box30493_8_gram73_leftRows.map Grid.ofRows
private theorem box30493_8_gram73_left_eq : splitChild? row30493Orientation.signs box30493_8_gram65_right 0 0 2 3 (85784143489685) false = box30493_8_gram73_left := by decide +kernel

private def box30493_8_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram65_right 0 0 2 3 (85784143489685) true).map Grid.toRows)
private def box30493_8_gram73_right : Option (Grid 12) := box30493_8_gram73_rightRows.map Grid.ofRows
private theorem box30493_8_gram73_right_eq : splitChild? row30493Orientation.signs box30493_8_gram65_right 0 0 2 3 (85784143489685) true = box30493_8_gram73_right := by decide +kernel

private def box30493_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram73_left.bind (run row30493Orientation.signs 9 0x7120a2b7a7b3b3759563b263635275327032))).map Grid.toRows)
private def box30493_8_gram74_run0 : Option (Grid 12) := box30493_8_gram74_run0Rows.map Grid.ofRows
private theorem box30493_8_gram74_run0_eq : (box30493_8_gram73_left.bind (run row30493Orientation.signs 9 0x7120a2b7a7b3b3759563b263635275327032)) = box30493_8_gram74_run0 := by decide +kernel

private theorem box30493_8_gram74_run : box30493_8_gram73_left.bind (run row30493Orientation.signs 9 0x7120a2b7a7b3b3759563b263635275327032) = box30493_8_gram74_run0 :=
  box30493_8_gram74_run0_eq

private def box30493_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram74_run0 0 0 3 5 (-74229032745759) false).map Grid.toRows)
private def box30493_8_gram74_left : Option (Grid 12) := box30493_8_gram74_leftRows.map Grid.ofRows
private theorem box30493_8_gram74_left_eq : splitChild? row30493Orientation.signs box30493_8_gram74_run0 0 0 3 5 (-74229032745759) false = box30493_8_gram74_left := by decide +kernel

private def box30493_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram74_run0 0 0 3 5 (-74229032745759) true).map Grid.toRows)
private def box30493_8_gram74_right : Option (Grid 12) := box30493_8_gram74_rightRows.map Grid.ofRows
private theorem box30493_8_gram74_right_eq : splitChild? row30493Orientation.signs box30493_8_gram74_run0 0 0 3 5 (-74229032745759) true = box30493_8_gram74_right := by decide +kernel

private def box30493_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram74_left.bind (run row30493Orientation.signs 32 0xa194a1b3a982a382312092b6b1759175b194a2b3b953985371602150a3b8b896b975b37591759563b263b8539853975386537653825363526052953275325032))).map Grid.toRows)
private def box30493_8_gram75_run0 : Option (Grid 12) := box30493_8_gram75_run0Rows.map Grid.ofRows
private theorem box30493_8_gram75_run0_eq : (box30493_8_gram74_left.bind (run row30493Orientation.signs 32 0xa194a1b3a982a382312092b6b1759175b194a2b3b953985371602150a3b8b896b975b37591759563b263b8539853975386537653825363526052953275325032)) = box30493_8_gram75_run0 := by decide +kernel

private theorem box30493_8_gram75_run : box30493_8_gram74_left.bind (run row30493Orientation.signs 32 0xa194a1b3a982a382312092b6b1759175b194a2b3b953985371602150a3b8b896b975b37591759563b263b8539853975386537653825363526052953275325032) = box30493_8_gram75_run0 :=
  box30493_8_gram75_run0_eq

def box30493_8_gram75 : Tree 12 := .close 32 0xa194a1b3a982a382312092b6b1759175b194a2b3b953985371602150a3b8b896b975b37591759563b263b8539853975386537653825363526052953275325032
private theorem box30493_8_gram75_checked : box30493_8_gram75.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram74_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram75_run (by decide +kernel)

private def box30493_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram74_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a382b1759175b194a2b3b9539853975371603160a3b892b6b896b37591756175b5639563b263b953b853985397538653765382536352605275325032))).map Grid.toRows)
private def box30493_8_gram76_run0 : Option (Grid 12) := box30493_8_gram76_run0Rows.map Grid.ofRows
private theorem box30493_8_gram76_run0_eq : (box30493_8_gram74_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a382b1759175b194a2b3b9539853975371603160a3b892b6b896b37591756175b5639563b263b953b853985397538653765382536352605275325032)) = box30493_8_gram76_run0 := by decide +kernel

private def box30493_8_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram76_run0.bind (run row30493Orientation.signs 1 0xa194))).map Grid.toRows)
private def box30493_8_gram76_run32 : Option (Grid 12) := box30493_8_gram76_run32Rows.map Grid.ofRows
private theorem box30493_8_gram76_run32_eq : (box30493_8_gram76_run0.bind (run row30493Orientation.signs 1 0xa194)) = box30493_8_gram76_run32 := by decide +kernel

private theorem box30493_8_gram76_run : box30493_8_gram74_right.bind (run row30493Orientation.signs 33 0xa194a1b3a982a382b1759175b194a2b3b9539853975371603160a3b892b6b896b37591756175b5639563b263b953b853985397538653765382536352605275325032) = box30493_8_gram76_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0xa194a1b3a982a382b1759175b194a2b3b9539853975371603160a3b892b6b896b37591756175b5639563b263b953b853985397538653765382536352605275325032 box30493_8_gram76_run0_eq (box30493_8_gram76_run32_eq)

def box30493_8_gram76 : Tree 12 := .close 33 0xa194a1b3a982a382b1759175b194a2b3b9539853975371603160a3b892b6b896b37591756175b5639563b263b953b853985397538653765382536352605275325032
private theorem box30493_8_gram76_checked : box30493_8_gram76.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram74_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram76_run (by decide +kernel)

def box30493_8_gram74 : Tree 12 := .split 9 0x7120a2b7a7b3b3759563b263635275327032 3 5 (-74229032745759) box30493_8_gram75 box30493_8_gram76
private theorem box30493_8_gram74_checked : box30493_8_gram74.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram73_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram74_run box30493_8_gram74_left_eq box30493_8_gram74_right_eq box30493_8_gram75_checked box30493_8_gram76_checked

private def box30493_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram73_right.bind (run row30493Orientation.signs 32 0xa1b3748254818120712031204210a3b8b175b853849240514031b860b16081607160215071203120b375b075807395638753865376538253215363526052983295327532703250323120))).map Grid.toRows)
private def box30493_8_gram77_run0 : Option (Grid 12) := box30493_8_gram77_run0Rows.map Grid.ofRows
private theorem box30493_8_gram77_run0_eq : (box30493_8_gram73_right.bind (run row30493Orientation.signs 32 0xa1b3748254818120712031204210a3b8b175b853849240514031b860b16081607160215071203120b375b075807395638753865376538253215363526052983295327532703250323120)) = box30493_8_gram77_run0 := by decide +kernel

private def box30493_8_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram77_run0.bind (run row30493Orientation.signs 5 0xa1b37482548181207120))).map Grid.toRows)
private def box30493_8_gram77_run32 : Option (Grid 12) := box30493_8_gram77_run32Rows.map Grid.ofRows
private theorem box30493_8_gram77_run32_eq : (box30493_8_gram77_run0.bind (run row30493Orientation.signs 5 0xa1b37482548181207120)) = box30493_8_gram77_run32 := by decide +kernel

private theorem box30493_8_gram77_run : box30493_8_gram73_right.bind (run row30493Orientation.signs 37 0xa1b3748254818120712031204210a3b8b175b853849240514031b860b16081607160215071203120b375b075807395638753865376538253215363526052983295327532703250323120) = box30493_8_gram77_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0xa1b3748254818120712031204210a3b8b175b853849240514031b860b16081607160215071203120b375b075807395638753865376538253215363526052983295327532703250323120 box30493_8_gram77_run0_eq (box30493_8_gram77_run32_eq)

private def box30493_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram77_run32 0 0 3 5 (-74229032745759) false).map Grid.toRows)
private def box30493_8_gram77_left : Option (Grid 12) := box30493_8_gram77_leftRows.map Grid.ofRows
private theorem box30493_8_gram77_left_eq : splitChild? row30493Orientation.signs box30493_8_gram77_run32 0 0 3 5 (-74229032745759) false = box30493_8_gram77_left := by decide +kernel

private def box30493_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram77_run32 0 0 3 5 (-74229032745759) true).map Grid.toRows)
private def box30493_8_gram77_right : Option (Grid 12) := box30493_8_gram77_rightRows.map Grid.ofRows
private theorem box30493_8_gram77_right_eq : splitChild? row30493Orientation.signs box30493_8_gram77_run32 0 0 3 5 (-74229032745759) true = box30493_8_gram77_right := by decide +kernel

private def box30493_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram77_left.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3b4534392a98254314231a2803120a3b8a0b89286b1759175a2b3a0b3a0839853975343915471a0414031b860215071203120a3b89175b07580739563b263b85397538753865374538253215363526052953275325032))).map Grid.toRows)
private def box30493_8_gram78_run0 : Option (Grid 12) := box30493_8_gram78_run0Rows.map Grid.ofRows
private theorem box30493_8_gram78_run0_eq : (box30493_8_gram77_left.bind (run row30493Orientation.signs 32 0xb1a4a194a1b3b4534392a98254314231a2803120a3b8a0b89286b1759175a2b3a0b3a0839853975343915471a0414031b860215071203120a3b89175b07580739563b263b85397538753865374538253215363526052953275325032)) = box30493_8_gram78_run0 := by decide +kernel

private def box30493_8_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram78_run0.bind (run row30493Orientation.signs 14 0xb1a4a194a1b3b4534392a98254314231a2803120a3b8a0b89286b175))).map Grid.toRows)
private def box30493_8_gram78_run32 : Option (Grid 12) := box30493_8_gram78_run32Rows.map Grid.ofRows
private theorem box30493_8_gram78_run32_eq : (box30493_8_gram78_run0.bind (run row30493Orientation.signs 14 0xb1a4a194a1b3b4534392a98254314231a2803120a3b8a0b89286b175)) = box30493_8_gram78_run32 := by decide +kernel

private theorem box30493_8_gram78_run : box30493_8_gram77_left.bind (run row30493Orientation.signs 46 0xb1a4a194a1b3b4534392a98254314231a2803120a3b8a0b89286b1759175a2b3a0b3a0839853975343915471a0414031b860215071203120a3b89175b07580739563b263b85397538753865374538253215363526052953275325032) = box30493_8_gram78_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0xb1a4a194a1b3b4534392a98254314231a2803120a3b8a0b89286b1759175a2b3a0b3a0839853975343915471a0414031b860215071203120a3b89175b07580739563b263b85397538753865374538253215363526052953275325032 box30493_8_gram78_run0_eq (box30493_8_gram78_run32_eq)

def box30493_8_gram78 : Tree 12 := .close 46 0xb1a4a194a1b3b4534392a98254314231a2803120a3b8a0b89286b1759175a2b3a0b3a0839853975343915471a0414031b860215071203120a3b89175b07580739563b263b85397538753865374538253215363526052953275325032
private theorem box30493_8_gram78_checked : box30493_8_gram78.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram77_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram78_run (by decide +kernel)

private def box30493_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram77_right.bind (run row30493Orientation.signs 32 0xb194b9545493b953b453439243b1b5715471423174507120312074baa7b892b6b89671b5b1759175b194b953b85398539753b4537453439274824391428154718160716021508120712092b6b975b375917561759783807395638753865376537453b2538253425321536352605275325032))).map Grid.toRows)
private def box30493_8_gram79_run0 : Option (Grid 12) := box30493_8_gram79_run0Rows.map Grid.ofRows
private theorem box30493_8_gram79_run0_eq : (box30493_8_gram77_right.bind (run row30493Orientation.signs 32 0xb194b9545493b953b453439243b1b5715471423174507120312074baa7b892b6b89671b5b1759175b194b953b85398539753b4537453439274824391428154718160716021508120712092b6b975b375917561759783807395638753865376537453b2538253425321536352605275325032)) = box30493_8_gram79_run0 := by decide +kernel

private def box30493_8_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram79_run0.bind (run row30493Orientation.signs 25 0xb194b9545493b953b453439243b1b5715471423174507120312074baa7b892b6b89671b5b1759175b194b953b85398539753))).map Grid.toRows)
private def box30493_8_gram79_run32 : Option (Grid 12) := box30493_8_gram79_run32Rows.map Grid.ofRows
private theorem box30493_8_gram79_run32_eq : (box30493_8_gram79_run0.bind (run row30493Orientation.signs 25 0xb194b9545493b953b453439243b1b5715471423174507120312074baa7b892b6b89671b5b1759175b194b953b85398539753)) = box30493_8_gram79_run32 := by decide +kernel

private theorem box30493_8_gram79_run : box30493_8_gram77_right.bind (run row30493Orientation.signs 57 0xb194b9545493b953b453439243b1b5715471423174507120312074baa7b892b6b89671b5b1759175b194b953b85398539753b4537453439274824391428154718160716021508120712092b6b975b375917561759783807395638753865376537453b2538253425321536352605275325032) = box30493_8_gram79_run32 :=
  run_from_eq row30493Orientation.signs 32 25 0xb194b9545493b953b453439243b1b5715471423174507120312074baa7b892b6b89671b5b1759175b194b953b85398539753b4537453439274824391428154718160716021508120712092b6b975b375917561759783807395638753865376537453b2538253425321536352605275325032 box30493_8_gram79_run0_eq (box30493_8_gram79_run32_eq)

def box30493_8_gram79 : Tree 12 := .close 57 0xb194b9545493b953b453439243b1b5715471423174507120312074baa7b892b6b89671b5b1759175b194b953b85398539753b4537453439274824391428154718160716021508120712092b6b975b375917561759783807395638753865376537453b2538253425321536352605275325032
private theorem box30493_8_gram79_checked : box30493_8_gram79.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram77_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram79_run (by decide +kernel)

def box30493_8_gram77 : Tree 12 := .split 37 0xa1b3748254818120712031204210a3b8b175b853849240514031b860b16081607160215071203120b375b075807395638753865376538253215363526052983295327532703250323120 3 5 (-74229032745759) box30493_8_gram78 box30493_8_gram79
private theorem box30493_8_gram77_checked : box30493_8_gram77.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram73_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram77_run box30493_8_gram77_left_eq box30493_8_gram77_right_eq box30493_8_gram78_checked box30493_8_gram79_checked

def box30493_8_gram73 : Tree 12 := .split 0 0x0 2 3 (85784143489685) box30493_8_gram74 box30493_8_gram77
private theorem box30493_8_gram73_checked : box30493_8_gram73.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram65_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram73_run box30493_8_gram73_left_eq box30493_8_gram73_right_eq box30493_8_gram74_checked box30493_8_gram77_checked

def box30493_8_gram65 : Tree 12 := .split 1 0x8720 3 5 (-80006588117722) box30493_8_gram66 box30493_8_gram73
private theorem box30493_8_gram65_checked : box30493_8_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram57_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram65_run box30493_8_gram65_left_eq box30493_8_gram65_right_eq box30493_8_gram66_checked box30493_8_gram73_checked

def box30493_8_gram57 : Tree 12 := .split 0 0x0 2 3 (80006588117722) box30493_8_gram58 box30493_8_gram65
theorem box30493_8_gram57_checked : box30493_8_gram57.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram57_run box30493_8_gram57_left_eq box30493_8_gram57_right_eq box30493_8_gram58_checked box30493_8_gram65_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
