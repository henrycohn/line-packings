module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box07.Bounds

/-! # Gram checks for row 30493 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram31_right.bind (run row30493Orientation.signs 1 0x8720))).map Grid.toRows)
private def box30493_7_gram57_run0 : Option (Grid 12) := box30493_7_gram57_run0Rows.map Grid.ofRows
private theorem box30493_7_gram57_run0_eq : (box30493_7_gram31_right.bind (run row30493Orientation.signs 1 0x8720)) = box30493_7_gram57_run0 := by decide +kernel

private theorem box30493_7_gram57_run : box30493_7_gram31_right.bind (run row30493Orientation.signs 1 0x8720) = box30493_7_gram57_run0 :=
  box30493_7_gram57_run0_eq

private def box30493_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram57_run0 0 0 3 5 (-79145591760654) false).map Grid.toRows)
private def box30493_7_gram57_left : Option (Grid 12) := box30493_7_gram57_leftRows.map Grid.ofRows
private theorem box30493_7_gram57_left_eq : splitChild? row30493Orientation.signs box30493_7_gram57_run0 0 0 3 5 (-79145591760654) false = box30493_7_gram57_left := by decide +kernel

private def box30493_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram57_run0 0 0 3 5 (-79145591760654) true).map Grid.toRows)
private def box30493_7_gram57_right : Option (Grid 12) := box30493_7_gram57_rightRows.map Grid.ofRows
private theorem box30493_7_gram57_right_eq : splitChild? row30493Orientation.signs box30493_7_gram57_run0 0 0 3 5 (-79145591760654) true = box30493_7_gram57_right := by decide +kernel

private theorem box30493_7_gram58_run : box30493_7_gram57_left.bind (run row30493Orientation.signs 0 0x0) = box30493_7_gram57_left :=
  run_from_zero row30493Orientation.signs 0 box30493_7_gram57_left

private def box30493_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram57_left 0 0 2 3 (79145591760653) false).map Grid.toRows)
private def box30493_7_gram58_left : Option (Grid 12) := box30493_7_gram58_leftRows.map Grid.ofRows
private theorem box30493_7_gram58_left_eq : splitChild? row30493Orientation.signs box30493_7_gram57_left 0 0 2 3 (79145591760653) false = box30493_7_gram58_left := by decide +kernel

private def box30493_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram57_left 0 0 2 3 (79145591760653) true).map Grid.toRows)
private def box30493_7_gram58_right : Option (Grid 12) := box30493_7_gram58_rightRows.map Grid.ofRows
private theorem box30493_7_gram58_right_eq : splitChild? row30493Orientation.signs box30493_7_gram57_left 0 0 2 3 (79145591760653) true = box30493_7_gram58_right := by decide +kernel

private def box30493_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram58_left.bind (run row30493Orientation.signs 5 0xb3759563635275327032))).map Grid.toRows)
private def box30493_7_gram59_run0 : Option (Grid 12) := box30493_7_gram59_run0Rows.map Grid.ofRows
private theorem box30493_7_gram59_run0_eq : (box30493_7_gram58_left.bind (run row30493Orientation.signs 5 0xb3759563635275327032)) = box30493_7_gram59_run0 := by decide +kernel

private theorem box30493_7_gram59_run : box30493_7_gram58_left.bind (run row30493Orientation.signs 5 0xb3759563635275327032) = box30493_7_gram59_run0 :=
  box30493_7_gram59_run0_eq

private def box30493_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram59_run0 0 0 3 5 (-84945490789442) false).map Grid.toRows)
private def box30493_7_gram59_left : Option (Grid 12) := box30493_7_gram59_leftRows.map Grid.ofRows
private theorem box30493_7_gram59_left_eq : splitChild? row30493Orientation.signs box30493_7_gram59_run0 0 0 3 5 (-84945490789442) false = box30493_7_gram59_left := by decide +kernel

private def box30493_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram59_run0 0 0 3 5 (-84945490789442) true).map Grid.toRows)
private def box30493_7_gram59_right : Option (Grid 12) := box30493_7_gram59_rightRows.map Grid.ofRows
private theorem box30493_7_gram59_right_eq : splitChild? row30493Orientation.signs box30493_7_gram59_run0 0 0 3 5 (-84945490789442) true = box30493_7_gram59_right := by decide +kernel

private def box30493_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram59_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a382a2313180218081bab1a8a185b1759175a194a5b3a2b3a982a38281608120712092b6b89691756175a2b3a283b953b85398539753b25371602150a3b8b896b375768380739563b953b8539853875386537653825363526052953275325032))).map Grid.toRows)
private def box30493_7_gram60_run0 : Option (Grid 12) := box30493_7_gram60_run0Rows.map Grid.ofRows
private theorem box30493_7_gram60_run0_eq : (box30493_7_gram59_left.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a382a2313180218081bab1a8a185b1759175a194a5b3a2b3a982a38281608120712092b6b89691756175a2b3a283b953b85398539753b25371602150a3b8b896b375768380739563b953b8539853875386537653825363526052953275325032)) = box30493_7_gram60_run0 := by decide +kernel

private def box30493_7_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram60_run0.bind (run row30493Orientation.signs 20 0xa194a1b3b1a3a982a382a2313180218081bab1a8a185b1759175a194a5b3a2b3a982a38281608120))).map Grid.toRows)
private def box30493_7_gram60_run32 : Option (Grid 12) := box30493_7_gram60_run32Rows.map Grid.ofRows
private theorem box30493_7_gram60_run32_eq : (box30493_7_gram60_run0.bind (run row30493Orientation.signs 20 0xa194a1b3b1a3a982a382a2313180218081bab1a8a185b1759175a194a5b3a2b3a982a38281608120)) = box30493_7_gram60_run32 := by decide +kernel

private theorem box30493_7_gram60_run : box30493_7_gram59_left.bind (run row30493Orientation.signs 52 0xa194a1b3b1a3a982a382a2313180218081bab1a8a185b1759175a194a5b3a2b3a982a38281608120712092b6b89691756175a2b3a283b953b85398539753b25371602150a3b8b896b375768380739563b953b8539853875386537653825363526052953275325032) = box30493_7_gram60_run32 :=
  run_from_eq row30493Orientation.signs 32 20 0xa194a1b3b1a3a982a382a2313180218081bab1a8a185b1759175a194a5b3a2b3a982a38281608120712092b6b89691756175a2b3a283b953b85398539753b25371602150a3b8b896b375768380739563b953b8539853875386537653825363526052953275325032 box30493_7_gram60_run0_eq (box30493_7_gram60_run32_eq)

def box30493_7_gram60 : Tree 12 := .close 52 0xa194a1b3b1a3a982a382a2313180218081bab1a8a185b1759175a194a5b3a2b3a982a38281608120712092b6b89691756175a2b3a283b953b85398539753b25371602150a3b8b896b375768380739563b953b8539853875386537653825363526052953275325032
private theorem box30493_7_gram60_checked : box30493_7_gram60.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram59_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram60_run (by decide +kernel)

private def box30493_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram59_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b3a982a38281608120712091756175a2b3a283b85398539753b25371602150a3b892b6b896b37580739563b953b8539853875386537653b253825363526052953275325032))).map Grid.toRows)
private def box30493_7_gram61_run0 : Option (Grid 12) := box30493_7_gram61_run0Rows.map Grid.ofRows
private theorem box30493_7_gram61_run0_eq : (box30493_7_gram59_right.bind (run row30493Orientation.signs 32 0x81bab1a8a185b175a194a5b3a982a38281608120712091756175a2b3a283b85398539753b25371602150a3b892b6b896b37580739563b953b8539853875386537653b253825363526052953275325032)) = box30493_7_gram61_run0 := by decide +kernel

private def box30493_7_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram61_run0.bind (run row30493Orientation.signs 8 0x81bab1a8a185b175a194a5b3a982a382))).map Grid.toRows)
private def box30493_7_gram61_run32 : Option (Grid 12) := box30493_7_gram61_run32Rows.map Grid.ofRows
private theorem box30493_7_gram61_run32_eq : (box30493_7_gram61_run0.bind (run row30493Orientation.signs 8 0x81bab1a8a185b175a194a5b3a982a382)) = box30493_7_gram61_run32 := by decide +kernel

private theorem box30493_7_gram61_run : box30493_7_gram59_right.bind (run row30493Orientation.signs 40 0x81bab1a8a185b175a194a5b3a982a38281608120712091756175a2b3a283b85398539753b25371602150a3b892b6b896b37580739563b953b8539853875386537653b253825363526052953275325032) = box30493_7_gram61_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x81bab1a8a185b175a194a5b3a982a38281608120712091756175a2b3a283b85398539753b25371602150a3b892b6b896b37580739563b953b8539853875386537653b253825363526052953275325032 box30493_7_gram61_run0_eq (box30493_7_gram61_run32_eq)

def box30493_7_gram61 : Tree 12 := .close 40 0x81bab1a8a185b175a194a5b3a982a38281608120712091756175a2b3a283b85398539753b25371602150a3b892b6b896b37580739563b953b8539853875386537653b253825363526052953275325032
private theorem box30493_7_gram61_checked : box30493_7_gram61.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram59_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram61_run (by decide +kernel)

def box30493_7_gram59 : Tree 12 := .split 5 0xb3759563635275327032 3 5 (-84945490789442) box30493_7_gram60 box30493_7_gram61
private theorem box30493_7_gram59_checked : box30493_7_gram59.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram58_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram59_run box30493_7_gram59_left_eq box30493_7_gram59_right_eq box30493_7_gram60_checked box30493_7_gram61_checked

private def box30493_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram58_right.bind (run row30493Orientation.signs 3 0x215021535032))).map Grid.toRows)
private def box30493_7_gram62_run0 : Option (Grid 12) := box30493_7_gram62_run0Rows.map Grid.ofRows
private theorem box30493_7_gram62_run0_eq : (box30493_7_gram58_right.bind (run row30493Orientation.signs 3 0x215021535032)) = box30493_7_gram62_run0 := by decide +kernel

private theorem box30493_7_gram62_run : box30493_7_gram58_right.bind (run row30493Orientation.signs 3 0x215021535032) = box30493_7_gram62_run0 :=
  box30493_7_gram62_run0_eq

private def box30493_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram62_run0 0 0 2 3 (84945490789440) false).map Grid.toRows)
private def box30493_7_gram62_left : Option (Grid 12) := box30493_7_gram62_leftRows.map Grid.ofRows
private theorem box30493_7_gram62_left_eq : splitChild? row30493Orientation.signs box30493_7_gram62_run0 0 0 2 3 (84945490789440) false = box30493_7_gram62_left := by decide +kernel

private def box30493_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram62_run0 0 0 2 3 (84945490789440) true).map Grid.toRows)
private def box30493_7_gram62_right : Option (Grid 12) := box30493_7_gram62_rightRows.map Grid.ofRows
private theorem box30493_7_gram62_right_eq : splitChild? row30493Orientation.signs box30493_7_gram62_run0 0 0 2 3 (84945490789440) true = box30493_7_gram62_right := by decide +kernel

private def box30493_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram62_left.bind (run row30493Orientation.signs 32 0xa076a061a6b0a760a061a6b0a061a6b3a2b3a083a382a2b3a382a6b0a2b3a083a382a051a5b7a7b3a5b3a2b3a1b3a382b194a2b3a382b496a2b3a382a6806410b17591756175a2b3a283403171203120a3b897838073b953b853b253983287327632b8602150b375b07580739563875386537653825363526052753270325032))).map Grid.toRows)
private def box30493_7_gram63_run0 : Option (Grid 12) := box30493_7_gram63_run0Rows.map Grid.ofRows
private theorem box30493_7_gram63_run0_eq : (box30493_7_gram62_left.bind (run row30493Orientation.signs 32 0xa076a061a6b0a760a061a6b0a061a6b3a2b3a083a382a2b3a382a6b0a2b3a083a382a051a5b7a7b3a5b3a2b3a1b3a382b194a2b3a382b496a2b3a382a6806410b17591756175a2b3a283403171203120a3b897838073b953b853b253983287327632b8602150b375b07580739563875386537653825363526052753270325032)) = box30493_7_gram63_run0 := by decide +kernel

private def box30493_7_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram63_run0.bind (run row30493Orientation.signs 32 0xa076a061a6b0a760a061a6b0a061a6b3a2b3a083a382a2b3a382a6b0a2b3a083a382a051a5b7a7b3a5b3a2b3a1b3a382b194a2b3a382b496a2b3a382a6806410))).map Grid.toRows)
private def box30493_7_gram63_run32 : Option (Grid 12) := box30493_7_gram63_run32Rows.map Grid.ofRows
private theorem box30493_7_gram63_run32_eq : (box30493_7_gram63_run0.bind (run row30493Orientation.signs 32 0xa076a061a6b0a760a061a6b0a061a6b3a2b3a083a382a2b3a382a6b0a2b3a083a382a051a5b7a7b3a5b3a2b3a1b3a382b194a2b3a382b496a2b3a382a6806410)) = box30493_7_gram63_run32 := by decide +kernel

private theorem box30493_7_gram63_run : box30493_7_gram62_left.bind (run row30493Orientation.signs 64 0xa076a061a6b0a760a061a6b0a061a6b3a2b3a083a382a2b3a382a6b0a2b3a083a382a051a5b7a7b3a5b3a2b3a1b3a382b194a2b3a382b496a2b3a382a6806410b17591756175a2b3a283403171203120a3b897838073b953b853b253983287327632b8602150b375b07580739563875386537653825363526052753270325032) = box30493_7_gram63_run32 :=
  run_from_eq row30493Orientation.signs 32 32 0xa076a061a6b0a760a061a6b0a061a6b3a2b3a083a382a2b3a382a6b0a2b3a083a382a051a5b7a7b3a5b3a2b3a1b3a382b194a2b3a382b496a2b3a382a6806410b17591756175a2b3a283403171203120a3b897838073b953b853b253983287327632b8602150b375b07580739563875386537653825363526052753270325032 box30493_7_gram63_run0_eq (box30493_7_gram63_run32_eq)

private def box30493_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram63_run32 0 0 3 5 (-84945490789442) false).map Grid.toRows)
private def box30493_7_gram63_left : Option (Grid 12) := box30493_7_gram63_leftRows.map Grid.ofRows
private theorem box30493_7_gram63_left_eq : splitChild? row30493Orientation.signs box30493_7_gram63_run32 0 0 3 5 (-84945490789442) false = box30493_7_gram63_left := by decide +kernel

private def box30493_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram63_run32 0 0 3 5 (-84945490789442) true).map Grid.toRows)
private def box30493_7_gram63_right : Option (Grid 12) := box30493_7_gram63_rightRows.map Grid.ofRows
private theorem box30493_7_gram63_right_eq : splitChild? row30493Orientation.signs box30493_7_gram63_run32 0 0 3 5 (-84945490789442) true = box30493_7_gram63_right := by decide +kernel

private def box30493_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram63_left.bind (run row30493Orientation.signs 24 0xa194a982a280a160a0b892869175b075a0b3978380739563a063b8539853875382536352605275325032a061a6b0b8a0))).map Grid.toRows)
private def box30493_7_gram64_run0 : Option (Grid 12) := box30493_7_gram64_run0Rows.map Grid.ofRows
private theorem box30493_7_gram64_run0_eq : (box30493_7_gram63_left.bind (run row30493Orientation.signs 24 0xa194a982a280a160a0b892869175b075a0b3978380739563a063b8539853875382536352605275325032a061a6b0b8a0)) = box30493_7_gram64_run0 := by decide +kernel

private theorem box30493_7_gram64_run : box30493_7_gram63_left.bind (run row30493Orientation.signs 24 0xa194a982a280a160a0b892869175b075a0b3978380739563a063b8539853875382536352605275325032a061a6b0b8a0) = box30493_7_gram64_run0 :=
  box30493_7_gram64_run0_eq

def box30493_7_gram64 : Tree 12 := .close 24 0xa194a982a280a160a0b892869175b075a0b3978380739563a063b8539853875382536352605275325032a061a6b0b8a0
private theorem box30493_7_gram64_checked : box30493_7_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram63_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram64_run (by decide +kernel)

private def box30493_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram63_right.bind (run row30493Orientation.signs 27 0xa194a9829832a280a160a0b8928691756175b075a0b3768380739563b063b8539853875386538253a382635275325032a061a6b0b8a0))).map Grid.toRows)
private def box30493_7_gram65_run0 : Option (Grid 12) := box30493_7_gram65_run0Rows.map Grid.ofRows
private theorem box30493_7_gram65_run0_eq : (box30493_7_gram63_right.bind (run row30493Orientation.signs 27 0xa194a9829832a280a160a0b8928691756175b075a0b3768380739563b063b8539853875386538253a382635275325032a061a6b0b8a0)) = box30493_7_gram65_run0 := by decide +kernel

private theorem box30493_7_gram65_run : box30493_7_gram63_right.bind (run row30493Orientation.signs 27 0xa194a9829832a280a160a0b8928691756175b075a0b3768380739563b063b8539853875386538253a382635275325032a061a6b0b8a0) = box30493_7_gram65_run0 :=
  box30493_7_gram65_run0_eq

def box30493_7_gram65 : Tree 12 := .close 27 0xa194a9829832a280a160a0b8928691756175b075a0b3768380739563b063b8539853875386538253a382635275325032a061a6b0b8a0
private theorem box30493_7_gram65_checked : box30493_7_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram63_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram65_run (by decide +kernel)

def box30493_7_gram63 : Tree 12 := .split 64 0xa076a061a6b0a760a061a6b0a061a6b3a2b3a083a382a2b3a382a6b0a2b3a083a382a051a5b7a7b3a5b3a2b3a1b3a382b194a2b3a382b496a2b3a382a6806410b17591756175a2b3a283403171203120a3b897838073b953b853b253983287327632b8602150b375b07580739563875386537653825363526052753270325032 3 5 (-84945490789442) box30493_7_gram64 box30493_7_gram65
private theorem box30493_7_gram63_checked : box30493_7_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram62_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram63_run box30493_7_gram63_left_eq box30493_7_gram63_right_eq box30493_7_gram64_checked box30493_7_gram65_checked

private def box30493_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram62_right.bind (run row30493Orientation.signs 32 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a8a061a6b0b8a0b860a0b8b0a8a0b3a263a063a061a6b0a3b8a076a061a6b0b8a0a076a061a6b0a761a061a6b0a061a041a6b3a1b3a6b0a680b194a0418160a3b8b496b17591756175a1b3a0834031b860712031206410a3b8b17597838073b95398538732763240514031b8607650215071203120b975b375b07580739563875386538253215363526052983295327532703250323120))).map Grid.toRows)
private def box30493_7_gram66_run0 : Option (Grid 12) := box30493_7_gram66_run0Rows.map Grid.ofRows
private theorem box30493_7_gram66_run0_eq : (box30493_7_gram62_right.bind (run row30493Orientation.signs 32 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a8a061a6b0b8a0b860a0b8b0a8a0b3a263a063a061a6b0a3b8a076a061a6b0b8a0a076a061a6b0a761a061a6b0a061a041a6b3a1b3a6b0a680b194a0418160a3b8b496b17591756175a1b3a0834031b860712031206410a3b8b17597838073b95398538732763240514031b8607650215071203120b975b375b07580739563875386538253215363526052983295327532703250323120)) = box30493_7_gram66_run0 := by decide +kernel

private def box30493_7_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram66_run0.bind (run row30493Orientation.signs 32 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a8a061a6b0b8a0b860a0b8b0a8a0b3a263a063a061a6b0a3b8a076a061a6b0b8a0a076a061a6b0a761a061a6b0a061a041a6b3a1b3a6b0a680b194a0418160a3b8b496b17591756175a1b3a0834031b860712031206410))).map Grid.toRows)
private def box30493_7_gram66_run32 : Option (Grid 12) := box30493_7_gram66_run32Rows.map Grid.ofRows
private theorem box30493_7_gram66_run32_eq : (box30493_7_gram66_run0.bind (run row30493Orientation.signs 32 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a8a061a6b0b8a0b860a0b8b0a8a0b3a263a063a061a6b0a3b8a076a061a6b0b8a0a076a061a6b0a761a061a6b0a061a041a6b3a1b3a6b0a680b194a0418160a3b8b496b17591756175a1b3a0834031b860712031206410)) = box30493_7_gram66_run32 := by decide +kernel

private def box30493_7_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram66_run32.bind (run row30493Orientation.signs 24 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a8a061a6b0b8a0b860a0b8b0a8a0b3a263a063a061a6b0))).map Grid.toRows)
private def box30493_7_gram66_run64 : Option (Grid 12) := box30493_7_gram66_run64Rows.map Grid.ofRows
private theorem box30493_7_gram66_run64_eq : (box30493_7_gram66_run32.bind (run row30493Orientation.signs 24 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a8a061a6b0b8a0b860a0b8b0a8a0b3a263a063a061a6b0)) = box30493_7_gram66_run64 := by decide +kernel

private theorem box30493_7_gram66_run : box30493_7_gram62_right.bind (run row30493Orientation.signs 88 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a8a061a6b0b8a0b860a0b8b0a8a0b3a263a063a061a6b0a3b8a076a061a6b0b8a0a076a061a6b0a761a061a6b0a061a041a6b3a1b3a6b0a680b194a0418160a3b8b496b17591756175a1b3a0834031b860712031206410a3b8b17597838073b95398538732763240514031b8607650215071203120b975b375b07580739563875386538253215363526052983295327532703250323120) = box30493_7_gram66_run64 :=
  run_from_eq row30493Orientation.signs 32 56 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a8a061a6b0b8a0b860a0b8b0a8a0b3a263a063a061a6b0a3b8a076a061a6b0b8a0a076a061a6b0a761a061a6b0a061a041a6b3a1b3a6b0a680b194a0418160a3b8b496b17591756175a1b3a0834031b860712031206410a3b8b17597838073b95398538732763240514031b8607650215071203120b975b375b07580739563875386538253215363526052983295327532703250323120 box30493_7_gram66_run0_eq (run_from_eq row30493Orientation.signs 32 24 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a8a061a6b0b8a0b860a0b8b0a8a0b3a263a063a061a6b0a3b8a076a061a6b0b8a0a076a061a6b0a761a061a6b0a061a041a6b3a1b3a6b0a680b194a0418160a3b8b496b17591756175a1b3a0834031b860712031206410 box30493_7_gram66_run32_eq (box30493_7_gram66_run64_eq))

def box30493_7_gram66 : Tree 12 := .close 88 0x31966385618591a4a194a982a94186b0b8a0a280a160a0b8b0a8a061a6b0b8a0b860a0b8b0a8a0b3a263a063a061a6b0a3b8a076a061a6b0b8a0a076a061a6b0a761a061a6b0a061a041a6b3a1b3a6b0a680b194a0418160a3b8b496b17591756175a1b3a0834031b860712031206410a3b8b17597838073b95398538732763240514031b8607650215071203120b975b375b07580739563875386538253215363526052983295327532703250323120
private theorem box30493_7_gram66_checked : box30493_7_gram66.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram66_run (by decide +kernel)

def box30493_7_gram62 : Tree 12 := .split 3 0x215021535032 2 3 (84945490789440) box30493_7_gram63 box30493_7_gram66
private theorem box30493_7_gram62_checked : box30493_7_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram58_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram62_run box30493_7_gram62_left_eq box30493_7_gram62_right_eq box30493_7_gram63_checked box30493_7_gram66_checked

def box30493_7_gram58 : Tree 12 := .split 0 0x0 2 3 (79145591760653) box30493_7_gram59 box30493_7_gram62
private theorem box30493_7_gram58_checked : box30493_7_gram58.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram57_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram58_run box30493_7_gram58_left_eq box30493_7_gram58_right_eq box30493_7_gram59_checked box30493_7_gram62_checked

private theorem box30493_7_gram67_run : box30493_7_gram57_right.bind (run row30493Orientation.signs 0 0x0) = box30493_7_gram57_right :=
  run_from_zero row30493Orientation.signs 0 box30493_7_gram57_right

private def box30493_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram57_right 0 0 2 3 (79145591760653) false).map Grid.toRows)
private def box30493_7_gram67_left : Option (Grid 12) := box30493_7_gram67_leftRows.map Grid.ofRows
private theorem box30493_7_gram67_left_eq : splitChild? row30493Orientation.signs box30493_7_gram57_right 0 0 2 3 (79145591760653) false = box30493_7_gram67_left := by decide +kernel

private def box30493_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram57_right 0 0 2 3 (79145591760653) true).map Grid.toRows)
private def box30493_7_gram67_right : Option (Grid 12) := box30493_7_gram67_rightRows.map Grid.ofRows
private theorem box30493_7_gram67_right_eq : splitChild? row30493Orientation.signs box30493_7_gram57_right 0 0 2 3 (79145591760653) true = box30493_7_gram67_right := by decide +kernel

private def box30493_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram67_left.bind (run row30493Orientation.signs 32 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a3b8a2b792b6b896a7b3b953b853b253983271602150b3757683956387538653825363526052753270325032))).map Grid.toRows)
private def box30493_7_gram68_run0 : Option (Grid 12) := box30493_7_gram68_run0Rows.map Grid.ofRows
private theorem box30493_7_gram68_run0_eq : (box30493_7_gram67_left.bind (run row30493Orientation.signs 32 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a3b8a2b792b6b896a7b3b953b853b253983271602150b3757683956387538653825363526052753270325032)) = box30493_7_gram68_run0 := by decide +kernel

private def box30493_7_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram68_run0.bind (run row30493Orientation.signs 5 0xa2b3a382a2b3a382a2b3))).map Grid.toRows)
private def box30493_7_gram68_run32 : Option (Grid 12) := box30493_7_gram68_run32Rows.map Grid.ofRows
private theorem box30493_7_gram68_run32_eq : (box30493_7_gram68_run0.bind (run row30493Orientation.signs 5 0xa2b3a382a2b3a382a2b3)) = box30493_7_gram68_run32 := by decide +kernel

private theorem box30493_7_gram68_run : box30493_7_gram67_left.bind (run row30493Orientation.signs 37 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a3b8a2b792b6b896a7b3b953b853b253983271602150b3757683956387538653825363526052753270325032) = box30493_7_gram68_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a3b8a2b792b6b896a7b3b953b853b253983271602150b3757683956387538653825363526052753270325032 box30493_7_gram68_run0_eq (box30493_7_gram68_run32_eq)

private def box30493_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram68_run32 0 0 3 5 (-73345692731867) false).map Grid.toRows)
private def box30493_7_gram68_left : Option (Grid 12) := box30493_7_gram68_leftRows.map Grid.ofRows
private theorem box30493_7_gram68_left_eq : splitChild? row30493Orientation.signs box30493_7_gram68_run32 0 0 3 5 (-73345692731867) false = box30493_7_gram68_left := by decide +kernel

private def box30493_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram68_run32 0 0 3 5 (-73345692731867) true).map Grid.toRows)
private def box30493_7_gram68_right : Option (Grid 12) := box30493_7_gram68_rightRows.map Grid.ofRows
private theorem box30493_7_gram68_right_eq : splitChild? row30493Orientation.signs box30493_7_gram68_run32 0 0 3 5 (-73345692731867) true = box30493_7_gram68_right := by decide +kernel

private def box30493_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram68_left.bind (run row30493Orientation.signs 32 0x81bab1a8b896a185b175a194a5b3b853a982a38281607160812092b6b37591756175a2b3768380739563b9539853975387538653b2538253a38263526052953275325032))).map Grid.toRows)
private def box30493_7_gram69_run0 : Option (Grid 12) := box30493_7_gram69_run0Rows.map Grid.ofRows
private theorem box30493_7_gram69_run0_eq : (box30493_7_gram68_left.bind (run row30493Orientation.signs 32 0x81bab1a8b896a185b175a194a5b3b853a982a38281607160812092b6b37591756175a2b3768380739563b9539853975387538653b2538253a38263526052953275325032)) = box30493_7_gram69_run0 := by decide +kernel

private def box30493_7_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram69_run0.bind (run row30493Orientation.signs 2 0x81bab1a8))).map Grid.toRows)
private def box30493_7_gram69_run32 : Option (Grid 12) := box30493_7_gram69_run32Rows.map Grid.ofRows
private theorem box30493_7_gram69_run32_eq : (box30493_7_gram69_run0.bind (run row30493Orientation.signs 2 0x81bab1a8)) = box30493_7_gram69_run32 := by decide +kernel

private theorem box30493_7_gram69_run : box30493_7_gram68_left.bind (run row30493Orientation.signs 34 0x81bab1a8b896a185b175a194a5b3b853a982a38281607160812092b6b37591756175a2b3768380739563b9539853975387538653b2538253a38263526052953275325032) = box30493_7_gram69_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x81bab1a8b896a185b175a194a5b3b853a982a38281607160812092b6b37591756175a2b3768380739563b9539853975387538653b2538253a38263526052953275325032 box30493_7_gram69_run0_eq (box30493_7_gram69_run32_eq)

def box30493_7_gram69 : Tree 12 := .close 34 0x81bab1a8b896a185b175a194a5b3b853a982a38281607160812092b6b37591756175a2b3768380739563b9539853975387538653b2538253a38263526052953275325032
private theorem box30493_7_gram69_checked : box30493_7_gram69.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram68_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram69_run (by decide +kernel)

private def box30493_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram68_right.bind (run row30493Orientation.signs 32 0x81bab1a8b896a185b175a194a5b3b853a982a38298328160716092b6b37591756175a2b376838073b5639563b953975387538653b2538253a38263526052953275325032))).map Grid.toRows)
private def box30493_7_gram70_run0 : Option (Grid 12) := box30493_7_gram70_run0Rows.map Grid.ofRows
private theorem box30493_7_gram70_run0_eq : (box30493_7_gram68_right.bind (run row30493Orientation.signs 32 0x81bab1a8b896a185b175a194a5b3b853a982a38298328160716092b6b37591756175a2b376838073b5639563b953975387538653b2538253a38263526052953275325032)) = box30493_7_gram70_run0 := by decide +kernel

private def box30493_7_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram70_run0.bind (run row30493Orientation.signs 2 0x81bab1a8))).map Grid.toRows)
private def box30493_7_gram70_run32 : Option (Grid 12) := box30493_7_gram70_run32Rows.map Grid.ofRows
private theorem box30493_7_gram70_run32_eq : (box30493_7_gram70_run0.bind (run row30493Orientation.signs 2 0x81bab1a8)) = box30493_7_gram70_run32 := by decide +kernel

private theorem box30493_7_gram70_run : box30493_7_gram68_right.bind (run row30493Orientation.signs 34 0x81bab1a8b896a185b175a194a5b3b853a982a38298328160716092b6b37591756175a2b376838073b5639563b953975387538653b2538253a38263526052953275325032) = box30493_7_gram70_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x81bab1a8b896a185b175a194a5b3b853a982a38298328160716092b6b37591756175a2b376838073b5639563b953975387538653b2538253a38263526052953275325032 box30493_7_gram70_run0_eq (box30493_7_gram70_run32_eq)

def box30493_7_gram70 : Tree 12 := .close 34 0x81bab1a8b896a185b175a194a5b3b853a982a38298328160716092b6b37591756175a2b376838073b5639563b953975387538653b2538253a38263526052953275325032
private theorem box30493_7_gram70_checked : box30493_7_gram70.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram68_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram70_run (by decide +kernel)

def box30493_7_gram68 : Tree 12 := .split 37 0xa2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a382a2b3a3b8a2b792b6b896a7b3b953b853b253983271602150b3757683956387538653825363526052753270325032 3 5 (-73345692731867) box30493_7_gram69 box30493_7_gram70
private theorem box30493_7_gram68_checked : box30493_7_gram68.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram67_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram68_run box30493_7_gram68_left_eq box30493_7_gram68_right_eq box30493_7_gram69_checked box30493_7_gram70_checked

private def box30493_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram67_right.bind (run row30493Orientation.signs 15 0x7120a2b7a7b3b2537160215076b5b3758253215360527632753270325032))).map Grid.toRows)
private def box30493_7_gram71_run0 : Option (Grid 12) := box30493_7_gram71_run0Rows.map Grid.ofRows
private theorem box30493_7_gram71_run0_eq : (box30493_7_gram67_right.bind (run row30493Orientation.signs 15 0x7120a2b7a7b3b2537160215076b5b3758253215360527632753270325032)) = box30493_7_gram71_run0 := by decide +kernel

private theorem box30493_7_gram71_run : box30493_7_gram67_right.bind (run row30493Orientation.signs 15 0x7120a2b7a7b3b2537160215076b5b3758253215360527632753270325032) = box30493_7_gram71_run0 :=
  box30493_7_gram71_run0_eq

private def box30493_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram71_run0 0 0 2 3 (84945490789440) false).map Grid.toRows)
private def box30493_7_gram71_left : Option (Grid 12) := box30493_7_gram71_leftRows.map Grid.ofRows
private theorem box30493_7_gram71_left_eq : splitChild? row30493Orientation.signs box30493_7_gram71_run0 0 0 2 3 (84945490789440) false = box30493_7_gram71_left := by decide +kernel

private def box30493_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram71_run0 0 0 2 3 (84945490789440) true).map Grid.toRows)
private def box30493_7_gram71_right : Option (Grid 12) := box30493_7_gram71_rightRows.map Grid.ofRows
private theorem box30493_7_gram71_right_eq : splitChild? row30493Orientation.signs box30493_7_gram71_run0 0 0 2 3 (84945490789440) true = box30493_7_gram71_right := by decide +kernel

private def box30493_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram71_left.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982b431a280b194a2b3a0b3a382a061a076a6b3a6b0a680a2b3a382a051b450a5b7a7b3a5b3a2b3a1b3a083a382439154818160b17591756175b194a2b3849242814031816071608120712031204210a3b892b6b896b953b8539853975384924051403131602150b3759175b07576838073956387538653b253825363526052983295327532703250323120))).map Grid.toRows)
private def box30493_7_gram72_run0 : Option (Grid 12) := box30493_7_gram72_run0Rows.map Grid.ofRows
private theorem box30493_7_gram72_run0_eq : (box30493_7_gram71_left.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982b431a280b194a2b3a0b3a382a061a076a6b3a6b0a680a2b3a382a051b450a5b7a7b3a5b3a2b3a1b3a083a382439154818160b17591756175b194a2b3849242814031816071608120712031204210a3b892b6b896b953b8539853975384924051403131602150b3759175b07576838073956387538653b253825363526052983295327532703250323120)) = box30493_7_gram72_run0 := by decide +kernel

private def box30493_7_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram72_run0.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982b431a280b194a2b3a0b3a382a061a076a6b3a6b0a680a2b3a382a051b450a5b7a7b3a5b3a2b3a1b3a083a382439154818160b17591756175b194a2b38492428140318160716081207120))).map Grid.toRows)
private def box30493_7_gram72_run32 : Option (Grid 12) := box30493_7_gram72_run32Rows.map Grid.ofRows
private theorem box30493_7_gram72_run32_eq : (box30493_7_gram72_run0.bind (run row30493Orientation.signs 32 0x81bab1a4a194a1b3a982b431a280b194a2b3a0b3a382a061a076a6b3a6b0a680a2b3a382a051b450a5b7a7b3a5b3a2b3a1b3a083a382439154818160b17591756175b194a2b38492428140318160716081207120)) = box30493_7_gram72_run32 := by decide +kernel

private def box30493_7_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram72_run32.bind (run row30493Orientation.signs 10 0x81bab1a4a194a1b3a982b431a280b194a2b3a0b3))).map Grid.toRows)
private def box30493_7_gram72_run64 : Option (Grid 12) := box30493_7_gram72_run64Rows.map Grid.ofRows
private theorem box30493_7_gram72_run64_eq : (box30493_7_gram72_run32.bind (run row30493Orientation.signs 10 0x81bab1a4a194a1b3a982b431a280b194a2b3a0b3)) = box30493_7_gram72_run64 := by decide +kernel

private theorem box30493_7_gram72_run : box30493_7_gram71_left.bind (run row30493Orientation.signs 74 0x81bab1a4a194a1b3a982b431a280b194a2b3a0b3a382a061a076a6b3a6b0a680a2b3a382a051b450a5b7a7b3a5b3a2b3a1b3a083a382439154818160b17591756175b194a2b3849242814031816071608120712031204210a3b892b6b896b953b8539853975384924051403131602150b3759175b07576838073956387538653b253825363526052983295327532703250323120) = box30493_7_gram72_run64 :=
  run_from_eq row30493Orientation.signs 32 42 0x81bab1a4a194a1b3a982b431a280b194a2b3a0b3a382a061a076a6b3a6b0a680a2b3a382a051b450a5b7a7b3a5b3a2b3a1b3a083a382439154818160b17591756175b194a2b3849242814031816071608120712031204210a3b892b6b896b953b8539853975384924051403131602150b3759175b07576838073956387538653b253825363526052983295327532703250323120 box30493_7_gram72_run0_eq (run_from_eq row30493Orientation.signs 32 10 0x81bab1a4a194a1b3a982b431a280b194a2b3a0b3a382a061a076a6b3a6b0a680a2b3a382a051b450a5b7a7b3a5b3a2b3a1b3a083a382439154818160b17591756175b194a2b38492428140318160716081207120 box30493_7_gram72_run32_eq (box30493_7_gram72_run64_eq))

def box30493_7_gram72 : Tree 12 := .close 74 0x81bab1a4a194a1b3a982b431a280b194a2b3a0b3a382a061a076a6b3a6b0a680a2b3a382a051b450a5b7a7b3a5b3a2b3a1b3a083a382439154818160b17591756175b194a2b3849242814031816071608120712031204210a3b892b6b896b953b8539853975384924051403131602150b3759175b07576838073956387538653b253825363526052983295327532703250323120
private theorem box30493_7_gram72_checked : box30493_7_gram72.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram71_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram72_run (by decide +kernel)

private def box30493_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram71_right.bind (run row30493Orientation.signs 32 0x984284b14281845121808160b81081ba5497429774b56175b1a4a1947683b45374534392a9824382547186b0b8a0a280a1607450421074ba40baa0b8a2b7b4815471a061a6b0b8a0a76074bab496a0b3a761a061a6b06410a076a761a0614031a6b0a076a6b3a1b343b1a061a6b08160b1756175b194a051a680b45071203120a5b79175a7b3a5b3a1b3a08321535481403181607160812071203120a3b892b6b175b194b953b8539853849276324051b8607160215071204210b3759175b0759783768380739563875386537653825342532153635260529832953275327032503240313120))).map Grid.toRows)
private def box30493_7_gram73_run0 : Option (Grid 12) := box30493_7_gram73_run0Rows.map Grid.ofRows
private theorem box30493_7_gram73_run0_eq : (box30493_7_gram71_right.bind (run row30493Orientation.signs 32 0x984284b14281845121808160b81081ba5497429774b56175b1a4a1947683b45374534392a9824382547186b0b8a0a280a1607450421074ba40baa0b8a2b7b4815471a061a6b0b8a0a76074bab496a0b3a761a061a6b06410a076a761a0614031a6b0a076a6b3a1b343b1a061a6b08160b1756175b194a051a680b45071203120a5b79175a7b3a5b3a1b3a08321535481403181607160812071203120a3b892b6b175b194b953b8539853849276324051b8607160215071204210b3759175b0759783768380739563875386537653825342532153635260529832953275327032503240313120)) = box30493_7_gram73_run0 := by decide +kernel

private def box30493_7_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram73_run0.bind (run row30493Orientation.signs 32 0x984284b14281845121808160b81081ba5497429774b56175b1a4a1947683b45374534392a9824382547186b0b8a0a280a1607450421074ba40baa0b8a2b7b4815471a061a6b0b8a0a76074bab496a0b3a761a061a6b06410a076a761a0614031a6b0a076a6b3a1b343b1a061a6b08160b1756175b194a051a680b45071203120a5b79175a7b3a5b3a1b3a08321535481403181607160812071203120a3b892b6b175b194b953))).map Grid.toRows)
private def box30493_7_gram73_run32 : Option (Grid 12) := box30493_7_gram73_run32Rows.map Grid.ofRows
private theorem box30493_7_gram73_run32_eq : (box30493_7_gram73_run0.bind (run row30493Orientation.signs 32 0x984284b14281845121808160b81081ba5497429774b56175b1a4a1947683b45374534392a9824382547186b0b8a0a280a1607450421074ba40baa0b8a2b7b4815471a061a6b0b8a0a76074bab496a0b3a761a061a6b06410a076a761a0614031a6b0a076a6b3a1b343b1a061a6b08160b1756175b194a051a680b45071203120a5b79175a7b3a5b3a1b3a08321535481403181607160812071203120a3b892b6b175b194b953)) = box30493_7_gram73_run32 := by decide +kernel

private def box30493_7_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram73_run32.bind (run row30493Orientation.signs 32 0x984284b14281845121808160b81081ba5497429774b56175b1a4a1947683b45374534392a9824382547186b0b8a0a280a1607450421074ba40baa0b8a2b7b4815471a061a6b0b8a0a76074bab496a0b3a761a061a6b06410a076a761a0614031a6b0a076a6b3))).map Grid.toRows)
private def box30493_7_gram73_run64 : Option (Grid 12) := box30493_7_gram73_run64Rows.map Grid.ofRows
private theorem box30493_7_gram73_run64_eq : (box30493_7_gram73_run32.bind (run row30493Orientation.signs 32 0x984284b14281845121808160b81081ba5497429774b56175b1a4a1947683b45374534392a9824382547186b0b8a0a280a1607450421074ba40baa0b8a2b7b4815471a061a6b0b8a0a76074bab496a0b3a761a061a6b06410a076a761a0614031a6b0a076a6b3)) = box30493_7_gram73_run64 := by decide +kernel

private def box30493_7_gram73_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram73_run64.bind (run row30493Orientation.signs 19 0x984284b14281845121808160b81081ba5497429774b56175b1a4a1947683b45374534392a982))).map Grid.toRows)
private def box30493_7_gram73_run96 : Option (Grid 12) := box30493_7_gram73_run96Rows.map Grid.ofRows
private theorem box30493_7_gram73_run96_eq : (box30493_7_gram73_run64.bind (run row30493Orientation.signs 19 0x984284b14281845121808160b81081ba5497429774b56175b1a4a1947683b45374534392a982)) = box30493_7_gram73_run96 := by decide +kernel

private theorem box30493_7_gram73_run : box30493_7_gram71_right.bind (run row30493Orientation.signs 115 0x984284b14281845121808160b81081ba5497429774b56175b1a4a1947683b45374534392a9824382547186b0b8a0a280a1607450421074ba40baa0b8a2b7b4815471a061a6b0b8a0a76074bab496a0b3a761a061a6b06410a076a761a0614031a6b0a076a6b3a1b343b1a061a6b08160b1756175b194a051a680b45071203120a5b79175a7b3a5b3a1b3a08321535481403181607160812071203120a3b892b6b175b194b953b8539853849276324051b8607160215071204210b3759175b0759783768380739563875386537653825342532153635260529832953275327032503240313120) = box30493_7_gram73_run96 :=
  run_from_eq row30493Orientation.signs 32 83 0x984284b14281845121808160b81081ba5497429774b56175b1a4a1947683b45374534392a9824382547186b0b8a0a280a1607450421074ba40baa0b8a2b7b4815471a061a6b0b8a0a76074bab496a0b3a761a061a6b06410a076a761a0614031a6b0a076a6b3a1b343b1a061a6b08160b1756175b194a051a680b45071203120a5b79175a7b3a5b3a1b3a08321535481403181607160812071203120a3b892b6b175b194b953b8539853849276324051b8607160215071204210b3759175b0759783768380739563875386537653825342532153635260529832953275327032503240313120 box30493_7_gram73_run0_eq (run_from_eq row30493Orientation.signs 32 51 0x984284b14281845121808160b81081ba5497429774b56175b1a4a1947683b45374534392a9824382547186b0b8a0a280a1607450421074ba40baa0b8a2b7b4815471a061a6b0b8a0a76074bab496a0b3a761a061a6b06410a076a761a0614031a6b0a076a6b3a1b343b1a061a6b08160b1756175b194a051a680b45071203120a5b79175a7b3a5b3a1b3a08321535481403181607160812071203120a3b892b6b175b194b953 box30493_7_gram73_run32_eq (run_from_eq row30493Orientation.signs 32 19 0x984284b14281845121808160b81081ba5497429774b56175b1a4a1947683b45374534392a9824382547186b0b8a0a280a1607450421074ba40baa0b8a2b7b4815471a061a6b0b8a0a76074bab496a0b3a761a061a6b06410a076a761a0614031a6b0a076a6b3 box30493_7_gram73_run64_eq (box30493_7_gram73_run96_eq)))

def box30493_7_gram73 : Tree 12 := .close 115 0x984284b14281845121808160b81081ba5497429774b56175b1a4a1947683b45374534392a9824382547186b0b8a0a280a1607450421074ba40baa0b8a2b7b4815471a061a6b0b8a0a76074bab496a0b3a761a061a6b06410a076a761a0614031a6b0a076a6b3a1b343b1a061a6b08160b1756175b194a051a680b45071203120a5b79175a7b3a5b3a1b3a08321535481403181607160812071203120a3b892b6b175b194b953b8539853849276324051b8607160215071204210b3759175b0759783768380739563875386537653825342532153635260529832953275327032503240313120
private theorem box30493_7_gram73_checked : box30493_7_gram73.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram71_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram73_run (by decide +kernel)

def box30493_7_gram71 : Tree 12 := .split 15 0x7120a2b7a7b3b2537160215076b5b3758253215360527632753270325032 2 3 (84945490789440) box30493_7_gram72 box30493_7_gram73
private theorem box30493_7_gram71_checked : box30493_7_gram71.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram67_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram71_run box30493_7_gram71_left_eq box30493_7_gram71_right_eq box30493_7_gram72_checked box30493_7_gram73_checked

def box30493_7_gram67 : Tree 12 := .split 0 0x0 2 3 (79145591760653) box30493_7_gram68 box30493_7_gram71
private theorem box30493_7_gram67_checked : box30493_7_gram67.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram57_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram67_run box30493_7_gram67_left_eq box30493_7_gram67_right_eq box30493_7_gram68_checked box30493_7_gram71_checked

def box30493_7_gram57 : Tree 12 := .split 1 0x8720 3 5 (-79145591760654) box30493_7_gram58 box30493_7_gram67
theorem box30493_7_gram57_checked : box30493_7_gram57.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram57_run box30493_7_gram57_left_eq box30493_7_gram57_right_eq box30493_7_gram58_checked box30493_7_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
