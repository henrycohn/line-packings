module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.Bounds

/-! # Gram checks for row 30493 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram18_right.bind (run row30493Orientation.signs 1 0x8720))).map Grid.toRows)
private def box30493_12_gram38_run0 : Option (Grid 12) := box30493_12_gram38_run0Rows.map Grid.ofRows
private theorem box30493_12_gram38_run0_eq : (box30493_12_gram18_right.bind (run row30493Orientation.signs 1 0x8720)) = box30493_12_gram38_run0 := by decide +kernel

private theorem box30493_12_gram38_run : box30493_12_gram18_right.bind (run row30493Orientation.signs 1 0x8720) = box30493_12_gram38_run0 :=
  box30493_12_gram38_run0_eq

private def box30493_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram38_run0 0 0 2 3 (73948015177200) false).map Grid.toRows)
private def box30493_12_gram38_left : Option (Grid 12) := box30493_12_gram38_leftRows.map Grid.ofRows
private theorem box30493_12_gram38_left_eq : splitChild? row30493Orientation.signs box30493_12_gram38_run0 0 0 2 3 (73948015177200) false = box30493_12_gram38_left := by decide +kernel

private def box30493_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram38_run0 0 0 2 3 (73948015177200) true).map Grid.toRows)
private def box30493_12_gram38_right : Option (Grid 12) := box30493_12_gram38_rightRows.map Grid.ofRows
private theorem box30493_12_gram38_right_eq : splitChild? row30493Orientation.signs box30493_12_gram38_run0 0 0 2 3 (73948015177200) true = box30493_12_gram38_right := by decide +kernel

private def box30493_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram38_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_12_gram39_run0 : Option (Grid 12) := box30493_12_gram39_run0Rows.map Grid.ofRows
private theorem box30493_12_gram39_run0_eq : (box30493_12_gram38_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_12_gram39_run0 := by decide +kernel

private theorem box30493_12_gram39_run : box30493_12_gram38_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_12_gram39_run0 :=
  box30493_12_gram39_run0_eq

private def box30493_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram39_run0 0 0 3 5 (-100526631789908) false).map Grid.toRows)
private def box30493_12_gram39_left : Option (Grid 12) := box30493_12_gram39_leftRows.map Grid.ofRows
private theorem box30493_12_gram39_left_eq : splitChild? row30493Orientation.signs box30493_12_gram39_run0 0 0 3 5 (-100526631789908) false = box30493_12_gram39_left := by decide +kernel

private def box30493_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram39_run0 0 0 3 5 (-100526631789908) true).map Grid.toRows)
private def box30493_12_gram39_right : Option (Grid 12) := box30493_12_gram39_rightRows.map Grid.ofRows
private theorem box30493_12_gram39_right_eq : splitChild? row30493Orientation.signs box30493_12_gram39_run0 0 0 3 5 (-100526631789908) true = box30493_12_gram39_right := by decide +kernel

private def box30493_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram39_left.bind (run row30493Orientation.signs 3 0xa28787537532))).map Grid.toRows)
private def box30493_12_gram40_run0 : Option (Grid 12) := box30493_12_gram40_run0Rows.map Grid.ofRows
private theorem box30493_12_gram40_run0_eq : (box30493_12_gram39_left.bind (run row30493Orientation.signs 3 0xa28787537532)) = box30493_12_gram40_run0 := by decide +kernel

private theorem box30493_12_gram40_run : box30493_12_gram39_left.bind (run row30493Orientation.signs 3 0xa28787537532) = box30493_12_gram40_run0 :=
  box30493_12_gram40_run0_eq

private def box30493_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram40_run0 0 0 2 3 (69212029807926) false).map Grid.toRows)
private def box30493_12_gram40_left : Option (Grid 12) := box30493_12_gram40_leftRows.map Grid.ofRows
private theorem box30493_12_gram40_left_eq : splitChild? row30493Orientation.signs box30493_12_gram40_run0 0 0 2 3 (69212029807926) false = box30493_12_gram40_left := by decide +kernel

private def box30493_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram40_run0 0 0 2 3 (69212029807926) true).map Grid.toRows)
private def box30493_12_gram40_right : Option (Grid 12) := box30493_12_gram40_rightRows.map Grid.ofRows
private theorem box30493_12_gram40_right_eq : splitChild? row30493Orientation.signs box30493_12_gram40_run0 0 0 2 3 (69212029807926) true = box30493_12_gram40_right := by decide +kernel

private def box30493_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram40_left.bind (run row30493Orientation.signs 1 0x7320))).map Grid.toRows)
private def box30493_12_gram41_run0 : Option (Grid 12) := box30493_12_gram41_run0Rows.map Grid.ofRows
private theorem box30493_12_gram41_run0_eq : (box30493_12_gram40_left.bind (run row30493Orientation.signs 1 0x7320)) = box30493_12_gram41_run0 := by decide +kernel

private theorem box30493_12_gram41_run : box30493_12_gram40_left.bind (run row30493Orientation.signs 1 0x7320) = box30493_12_gram41_run0 :=
  box30493_12_gram41_run0_eq

def box30493_12_gram41 : Tree 12 := .close 1 0x7320
private theorem box30493_12_gram41_checked : box30493_12_gram41.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram41_run (by decide +kernel)

private def box30493_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram40_right.bind (run row30493Orientation.signs 32 0x81baa194a1b38173a982a382b17591753175a2b37120a3b89286b276b3759853b860b56076502150b0759783768380739563875386538253635260529832753270325032))).map Grid.toRows)
private def box30493_12_gram42_run0 : Option (Grid 12) := box30493_12_gram42_run0Rows.map Grid.ofRows
private theorem box30493_12_gram42_run0_eq : (box30493_12_gram40_right.bind (run row30493Orientation.signs 32 0x81baa194a1b38173a982a382b17591753175a2b37120a3b89286b276b3759853b860b56076502150b0759783768380739563875386538253635260529832753270325032)) = box30493_12_gram42_run0 := by decide +kernel

private def box30493_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram42_run0.bind (run row30493Orientation.signs 2 0x81baa194))).map Grid.toRows)
private def box30493_12_gram42_run32 : Option (Grid 12) := box30493_12_gram42_run32Rows.map Grid.ofRows
private theorem box30493_12_gram42_run32_eq : (box30493_12_gram42_run0.bind (run row30493Orientation.signs 2 0x81baa194)) = box30493_12_gram42_run32 := by decide +kernel

private theorem box30493_12_gram42_run : box30493_12_gram40_right.bind (run row30493Orientation.signs 34 0x81baa194a1b38173a982a382b17591753175a2b37120a3b89286b276b3759853b860b56076502150b0759783768380739563875386538253635260529832753270325032) = box30493_12_gram42_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0x81baa194a1b38173a982a382b17591753175a2b37120a3b89286b276b3759853b860b56076502150b0759783768380739563875386538253635260529832753270325032 box30493_12_gram42_run0_eq (box30493_12_gram42_run32_eq)

def box30493_12_gram42 : Tree 12 := .close 34 0x81baa194a1b38173a982a382b17591753175a2b37120a3b89286b276b3759853b860b56076502150b0759783768380739563875386538253635260529832753270325032
private theorem box30493_12_gram42_checked : box30493_12_gram42.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram42_run (by decide +kernel)

def box30493_12_gram40 : Tree 12 := .split 3 0xa28787537532 2 3 (69212029807926) box30493_12_gram41 box30493_12_gram42
private theorem box30493_12_gram40_checked : box30493_12_gram40.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram40_run box30493_12_gram40_left_eq box30493_12_gram40_right_eq box30493_12_gram41_checked box30493_12_gram42_checked

private def box30493_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram39_right.bind (run row30493Orientation.signs 22 0xa2b3a382a2b3a382a2b3a2837160a3b8b853b860b276b375b075768380738753865382536352605275325032))).map Grid.toRows)
private def box30493_12_gram43_run0 : Option (Grid 12) := box30493_12_gram43_run0Rows.map Grid.ofRows
private theorem box30493_12_gram43_run0_eq : (box30493_12_gram39_right.bind (run row30493Orientation.signs 22 0xa2b3a382a2b3a382a2b3a2837160a3b8b853b860b276b375b075768380738753865382536352605275325032)) = box30493_12_gram43_run0 := by decide +kernel

private theorem box30493_12_gram43_run : box30493_12_gram39_right.bind (run row30493Orientation.signs 22 0xa2b3a382a2b3a382a2b3a2837160a3b8b853b860b276b375b075768380738753865382536352605275325032) = box30493_12_gram43_run0 :=
  box30493_12_gram43_run0_eq

private def box30493_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram43_run0 0 0 2 3 (69212029807926) false).map Grid.toRows)
private def box30493_12_gram43_left : Option (Grid 12) := box30493_12_gram43_leftRows.map Grid.ofRows
private theorem box30493_12_gram43_left_eq : splitChild? row30493Orientation.signs box30493_12_gram43_run0 0 0 2 3 (69212029807926) false = box30493_12_gram43_left := by decide +kernel

private def box30493_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram43_run0 0 0 2 3 (69212029807926) true).map Grid.toRows)
private def box30493_12_gram43_right : Option (Grid 12) := box30493_12_gram43_rightRows.map Grid.ofRows
private theorem box30493_12_gram43_right_eq : splitChild? row30493Orientation.signs box30493_12_gram43_run0 0 0 2 3 (69212029807926) true = box30493_12_gram43_right := by decide +kernel

private def box30493_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram43_left.bind (run row30493Orientation.signs 1 0x7320))).map Grid.toRows)
private def box30493_12_gram44_run0 : Option (Grid 12) := box30493_12_gram44_run0Rows.map Grid.ofRows
private theorem box30493_12_gram44_run0_eq : (box30493_12_gram43_left.bind (run row30493Orientation.signs 1 0x7320)) = box30493_12_gram44_run0 := by decide +kernel

private theorem box30493_12_gram44_run : box30493_12_gram43_left.bind (run row30493Orientation.signs 1 0x7320) = box30493_12_gram44_run0 :=
  box30493_12_gram44_run0_eq

def box30493_12_gram44 : Tree 12 := .close 1 0x7320
private theorem box30493_12_gram44_checked : box30493_12_gram44.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram44_run (by decide +kernel)

private def box30493_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram43_right.bind (run row30493Orientation.signs 32 0x81bab1a8b175a194a1b38173a982a382b860b560b160816071203120928691756175a2b398539753a3829832716076502150b276b3756175b075a2b3768380739563875386538253a382635260529532753270325032))).map Grid.toRows)
private def box30493_12_gram45_run0 : Option (Grid 12) := box30493_12_gram45_run0Rows.map Grid.ofRows
private theorem box30493_12_gram45_run0_eq : (box30493_12_gram43_right.bind (run row30493Orientation.signs 32 0x81bab1a8b175a194a1b38173a982a382b860b560b160816071203120928691756175a2b398539753a3829832716076502150b276b3756175b075a2b3768380739563875386538253a382635260529532753270325032)) = box30493_12_gram45_run0 := by decide +kernel

private def box30493_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram45_run0.bind (run row30493Orientation.signs 11 0x81bab1a8b175a194a1b38173a982a382b860b560b160))).map Grid.toRows)
private def box30493_12_gram45_run32 : Option (Grid 12) := box30493_12_gram45_run32Rows.map Grid.ofRows
private theorem box30493_12_gram45_run32_eq : (box30493_12_gram45_run0.bind (run row30493Orientation.signs 11 0x81bab1a8b175a194a1b38173a982a382b860b560b160)) = box30493_12_gram45_run32 := by decide +kernel

private theorem box30493_12_gram45_run : box30493_12_gram43_right.bind (run row30493Orientation.signs 43 0x81bab1a8b175a194a1b38173a982a382b860b560b160816071203120928691756175a2b398539753a3829832716076502150b276b3756175b075a2b3768380739563875386538253a382635260529532753270325032) = box30493_12_gram45_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0x81bab1a8b175a194a1b38173a982a382b860b560b160816071203120928691756175a2b398539753a3829832716076502150b276b3756175b075a2b3768380739563875386538253a382635260529532753270325032 box30493_12_gram45_run0_eq (box30493_12_gram45_run32_eq)

def box30493_12_gram45 : Tree 12 := .close 43 0x81bab1a8b175a194a1b38173a982a382b860b560b160816071203120928691756175a2b398539753a3829832716076502150b276b3756175b075a2b3768380739563875386538253a382635260529532753270325032
private theorem box30493_12_gram45_checked : box30493_12_gram45.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram45_run (by decide +kernel)

def box30493_12_gram43 : Tree 12 := .split 22 0xa2b3a382a2b3a382a2b3a2837160a3b8b853b860b276b375b075768380738753865382536352605275325032 2 3 (69212029807926) box30493_12_gram44 box30493_12_gram45
private theorem box30493_12_gram43_checked : box30493_12_gram43.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram43_run box30493_12_gram43_left_eq box30493_12_gram43_right_eq box30493_12_gram44_checked box30493_12_gram45_checked

def box30493_12_gram39 : Tree 12 := .split 1 0x7032 3 5 (-100526631789908) box30493_12_gram40 box30493_12_gram43
private theorem box30493_12_gram39_checked : box30493_12_gram39.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram39_run box30493_12_gram39_left_eq box30493_12_gram39_right_eq box30493_12_gram40_checked box30493_12_gram43_checked

private def box30493_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram38_right.bind (run row30493Orientation.signs 2 0x21539832))).map Grid.toRows)
private def box30493_12_gram46_run0 : Option (Grid 12) := box30493_12_gram46_run0Rows.map Grid.ofRows
private theorem box30493_12_gram46_run0_eq : (box30493_12_gram38_right.bind (run row30493Orientation.signs 2 0x21539832)) = box30493_12_gram46_run0 := by decide +kernel

private theorem box30493_12_gram46_run : box30493_12_gram38_right.bind (run row30493Orientation.signs 2 0x21539832) = box30493_12_gram46_run0 :=
  box30493_12_gram46_run0_eq

private def box30493_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram46_run0 0 0 3 5 (-100526631789908) false).map Grid.toRows)
private def box30493_12_gram46_left : Option (Grid 12) := box30493_12_gram46_leftRows.map Grid.ofRows
private theorem box30493_12_gram46_left_eq : splitChild? row30493Orientation.signs box30493_12_gram46_run0 0 0 3 5 (-100526631789908) false = box30493_12_gram46_left := by decide +kernel

private def box30493_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram46_run0 0 0 3 5 (-100526631789908) true).map Grid.toRows)
private def box30493_12_gram46_right : Option (Grid 12) := box30493_12_gram46_rightRows.map Grid.ofRows
private theorem box30493_12_gram46_right_eq : splitChild? row30493Orientation.signs box30493_12_gram46_run0 0 0 3 5 (-100526631789908) true = box30493_12_gram46_right := by decide +kernel

private theorem box30493_12_gram47_run : box30493_12_gram46_left.bind (run row30493Orientation.signs 0 0x0) = box30493_12_gram46_left :=
  run_from_zero row30493Orientation.signs 0 box30493_12_gram46_left

private def box30493_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram46_left 0 0 2 3 (78684000546474) false).map Grid.toRows)
private def box30493_12_gram47_left : Option (Grid 12) := box30493_12_gram47_leftRows.map Grid.ofRows
private theorem box30493_12_gram47_left_eq : splitChild? row30493Orientation.signs box30493_12_gram46_left 0 0 2 3 (78684000546474) false = box30493_12_gram47_left := by decide +kernel

private def box30493_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram46_left 0 0 2 3 (78684000546474) true).map Grid.toRows)
private def box30493_12_gram47_right : Option (Grid 12) := box30493_12_gram47_rightRows.map Grid.ofRows
private theorem box30493_12_gram47_right_eq : splitChild? row30493Orientation.signs box30493_12_gram46_left 0 0 2 3 (78684000546474) true = box30493_12_gram47_right := by decide +kernel

private def box30493_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram47_left.bind (run row30493Orientation.signs 32 0x84bab4a84298b475745384924392438274315431423184ba42987453849243924382b4314231b860b56084bab375b175b0758492439243825481b4314231b860b56084bab375b175b07584924392b4314231b860b560b375b175b07543924231b560b075749343924231439242314392438242104031917543924231b5608160712031209286b075985343924231b560615021509286b07597838073986395638753865382536352605295327532703250323120))).map Grid.toRows)
private def box30493_12_gram48_run0 : Option (Grid 12) := box30493_12_gram48_run0Rows.map Grid.ofRows
private theorem box30493_12_gram48_run0_eq : (box30493_12_gram47_left.bind (run row30493Orientation.signs 32 0x84bab4a84298b475745384924392438274315431423184ba42987453849243924382b4314231b860b56084bab375b175b0758492439243825481b4314231b860b56084bab375b175b07584924392b4314231b860b560b375b175b07543924231b560b075749343924231439242314392438242104031917543924231b5608160712031209286b075985343924231b560615021509286b07597838073986395638753865382536352605295327532703250323120)) = box30493_12_gram48_run0 := by decide +kernel

private def box30493_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram48_run0.bind (run row30493Orientation.signs 32 0x84bab4a84298b475745384924392438274315431423184ba42987453849243924382b4314231b860b56084bab375b175b0758492439243825481b4314231b860b56084bab375b175b07584924392b4314231b860b560b375b175b07543924231b560b07574934392423143924231439243824210))).map Grid.toRows)
private def box30493_12_gram48_run32 : Option (Grid 12) := box30493_12_gram48_run32Rows.map Grid.ofRows
private theorem box30493_12_gram48_run32_eq : (box30493_12_gram48_run0.bind (run row30493Orientation.signs 32 0x84bab4a84298b475745384924392438274315431423184ba42987453849243924382b4314231b860b56084bab375b175b0758492439243825481b4314231b860b56084bab375b175b07584924392b4314231b860b560b375b175b07543924231b560b07574934392423143924231439243824210)) = box30493_12_gram48_run32 := by decide +kernel

private def box30493_12_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram48_run32.bind (run row30493Orientation.signs 26 0x84bab4a84298b475745384924392438274315431423184ba42987453849243924382b4314231b860b56084bab375b175b0758492))).map Grid.toRows)
private def box30493_12_gram48_run64 : Option (Grid 12) := box30493_12_gram48_run64Rows.map Grid.ofRows
private theorem box30493_12_gram48_run64_eq : (box30493_12_gram48_run32.bind (run row30493Orientation.signs 26 0x84bab4a84298b475745384924392438274315431423184ba42987453849243924382b4314231b860b56084bab375b175b0758492)) = box30493_12_gram48_run64 := by decide +kernel

private theorem box30493_12_gram48_run : box30493_12_gram47_left.bind (run row30493Orientation.signs 90 0x84bab4a84298b475745384924392438274315431423184ba42987453849243924382b4314231b860b56084bab375b175b0758492439243825481b4314231b860b56084bab375b175b07584924392b4314231b860b560b375b175b07543924231b560b075749343924231439242314392438242104031917543924231b5608160712031209286b075985343924231b560615021509286b07597838073986395638753865382536352605295327532703250323120) = box30493_12_gram48_run64 :=
  run_from_eq row30493Orientation.signs 32 58 0x84bab4a84298b475745384924392438274315431423184ba42987453849243924382b4314231b860b56084bab375b175b0758492439243825481b4314231b860b56084bab375b175b07584924392b4314231b860b560b375b175b07543924231b560b075749343924231439242314392438242104031917543924231b5608160712031209286b075985343924231b560615021509286b07597838073986395638753865382536352605295327532703250323120 box30493_12_gram48_run0_eq (run_from_eq row30493Orientation.signs 32 26 0x84bab4a84298b475745384924392438274315431423184ba42987453849243924382b4314231b860b56084bab375b175b0758492439243825481b4314231b860b56084bab375b175b07584924392b4314231b860b560b375b175b07543924231b560b07574934392423143924231439243824210 box30493_12_gram48_run32_eq (box30493_12_gram48_run64_eq))

private def box30493_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram48_run64 0 0 3 5 (-103370419109348) false).map Grid.toRows)
private def box30493_12_gram48_left : Option (Grid 12) := box30493_12_gram48_leftRows.map Grid.ofRows
private theorem box30493_12_gram48_left_eq : splitChild? row30493Orientation.signs box30493_12_gram48_run64 0 0 3 5 (-103370419109348) false = box30493_12_gram48_left := by decide +kernel

private def box30493_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram48_run64 0 0 3 5 (-103370419109348) true).map Grid.toRows)
private def box30493_12_gram48_right : Option (Grid 12) := box30493_12_gram48_rightRows.map Grid.ofRows
private theorem box30493_12_gram48_right_eq : splitChild? row30493Orientation.signs box30493_12_gram48_run64 0 0 3 5 (-103370419109348) true = box30493_12_gram48_right := by decide +kernel

private def box30493_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram48_left.bind (run row30493Orientation.signs 18 0x924121504298928691859184917497839583817395639853865374534382635298425032))).map Grid.toRows)
private def box30493_12_gram49_run0 : Option (Grid 12) := box30493_12_gram49_run0Rows.map Grid.ofRows
private theorem box30493_12_gram49_run0_eq : (box30493_12_gram48_left.bind (run row30493Orientation.signs 18 0x924121504298928691859184917497839583817395639853865374534382635298425032)) = box30493_12_gram49_run0 := by decide +kernel

private theorem box30493_12_gram49_run : box30493_12_gram48_left.bind (run row30493Orientation.signs 18 0x924121504298928691859184917497839583817395639853865374534382635298425032) = box30493_12_gram49_run0 :=
  box30493_12_gram49_run0_eq

def box30493_12_gram49 : Tree 12 := .close 18 0x924121504298928691859184917497839583817395639853865374534382635298425032
private theorem box30493_12_gram49_checked : box30493_12_gram49.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram49_run (by decide +kernel)

private def box30493_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram48_right.bind (run row30493Orientation.signs 17 0x31963185819491848154549395639853914384924392438263529842953254714231))).map Grid.toRows)
private def box30493_12_gram50_run0 : Option (Grid 12) := box30493_12_gram50_run0Rows.map Grid.ofRows
private theorem box30493_12_gram50_run0_eq : (box30493_12_gram48_right.bind (run row30493Orientation.signs 17 0x31963185819491848154549395639853914384924392438263529842953254714231)) = box30493_12_gram50_run0 := by decide +kernel

private theorem box30493_12_gram50_run : box30493_12_gram48_right.bind (run row30493Orientation.signs 17 0x31963185819491848154549395639853914384924392438263529842953254714231) = box30493_12_gram50_run0 :=
  box30493_12_gram50_run0_eq

def box30493_12_gram50 : Tree 12 := .close 17 0x31963185819491848154549395639853914384924392438263529842953254714231
private theorem box30493_12_gram50_checked : box30493_12_gram50.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram50_run (by decide +kernel)

def box30493_12_gram48 : Tree 12 := .split 90 0x84bab4a84298b475745384924392438274315431423184ba42987453849243924382b4314231b860b56084bab375b175b0758492439243825481b4314231b860b56084bab375b175b07584924392b4314231b860b560b375b175b07543924231b560b075749343924231439242314392438242104031917543924231b5608160712031209286b075985343924231b560615021509286b07597838073986395638753865382536352605295327532703250323120 3 5 (-103370419109348) box30493_12_gram49 box30493_12_gram50
private theorem box30493_12_gram48_checked : box30493_12_gram48.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram47_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram48_run box30493_12_gram48_left_eq box30493_12_gram48_right_eq box30493_12_gram49_checked box30493_12_gram50_checked

private def box30493_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram47_right.bind (run row30493Orientation.signs 32 0xa0b8a286a041b8a0a280a160a0b8a061a6b0b8a0a041a160a0b8b075a6b0b8a0b860b560a0b8a0414085b075a1b35481b560b16084bab450a3b8b375b0755481403184bab860b560b450b0754392547142314031b5607120312074989286b175b07581739853745343925481423181606150215071203120807395638753865382532153849263526052983275327032503242313120))).map Grid.toRows)
private def box30493_12_gram51_run0 : Option (Grid 12) := box30493_12_gram51_run0Rows.map Grid.ofRows
private theorem box30493_12_gram51_run0_eq : (box30493_12_gram47_right.bind (run row30493Orientation.signs 32 0xa0b8a286a041b8a0a280a160a0b8a061a6b0b8a0a041a160a0b8b075a6b0b8a0b860b560a0b8a0414085b075a1b35481b560b16084bab450a3b8b375b0755481403184bab860b560b450b0754392547142314031b5607120312074989286b175b07581739853745343925481423181606150215071203120807395638753865382532153849263526052983275327032503242313120)) = box30493_12_gram51_run0 := by decide +kernel

private def box30493_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram51_run0.bind (run row30493Orientation.signs 32 0xa0b8a286a041b8a0a280a160a0b8a061a6b0b8a0a041a160a0b8b075a6b0b8a0b860b560a0b8a0414085b075a1b35481b560b16084bab450a3b8b375b0755481403184bab860b560b450b0754392547142314031b560))).map Grid.toRows)
private def box30493_12_gram51_run32 : Option (Grid 12) := box30493_12_gram51_run32Rows.map Grid.ofRows
private theorem box30493_12_gram51_run32_eq : (box30493_12_gram51_run0.bind (run row30493Orientation.signs 32 0xa0b8a286a041b8a0a280a160a0b8a061a6b0b8a0a041a160a0b8b075a6b0b8a0b860b560a0b8a0414085b075a1b35481b560b16084bab450a3b8b375b0755481403184bab860b560b450b0754392547142314031b560)) = box30493_12_gram51_run32 := by decide +kernel

private def box30493_12_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram51_run32.bind (run row30493Orientation.signs 11 0xa0b8a286a041b8a0a280a160a0b8a061a6b0b8a0a041))).map Grid.toRows)
private def box30493_12_gram51_run64 : Option (Grid 12) := box30493_12_gram51_run64Rows.map Grid.ofRows
private theorem box30493_12_gram51_run64_eq : (box30493_12_gram51_run32.bind (run row30493Orientation.signs 11 0xa0b8a286a041b8a0a280a160a0b8a061a6b0b8a0a041)) = box30493_12_gram51_run64 := by decide +kernel

private theorem box30493_12_gram51_run : box30493_12_gram47_right.bind (run row30493Orientation.signs 75 0xa0b8a286a041b8a0a280a160a0b8a061a6b0b8a0a041a160a0b8b075a6b0b8a0b860b560a0b8a0414085b075a1b35481b560b16084bab450a3b8b375b0755481403184bab860b560b450b0754392547142314031b5607120312074989286b175b07581739853745343925481423181606150215071203120807395638753865382532153849263526052983275327032503242313120) = box30493_12_gram51_run64 :=
  run_from_eq row30493Orientation.signs 32 43 0xa0b8a286a041b8a0a280a160a0b8a061a6b0b8a0a041a160a0b8b075a6b0b8a0b860b560a0b8a0414085b075a1b35481b560b16084bab450a3b8b375b0755481403184bab860b560b450b0754392547142314031b5607120312074989286b175b07581739853745343925481423181606150215071203120807395638753865382532153849263526052983275327032503242313120 box30493_12_gram51_run0_eq (run_from_eq row30493Orientation.signs 32 11 0xa0b8a286a041b8a0a280a160a0b8a061a6b0b8a0a041a160a0b8b075a6b0b8a0b860b560a0b8a0414085b075a1b35481b560b16084bab450a3b8b375b0755481403184bab860b560b450b0754392547142314031b560 box30493_12_gram51_run32_eq (box30493_12_gram51_run64_eq))

private def box30493_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram51_run64 0 0 3 5 (-103370419109348) false).map Grid.toRows)
private def box30493_12_gram51_left : Option (Grid 12) := box30493_12_gram51_leftRows.map Grid.ofRows
private theorem box30493_12_gram51_left_eq : splitChild? row30493Orientation.signs box30493_12_gram51_run64 0 0 3 5 (-103370419109348) false = box30493_12_gram51_left := by decide +kernel

private def box30493_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram51_run64 0 0 3 5 (-103370419109348) true).map Grid.toRows)
private def box30493_12_gram51_right : Option (Grid 12) := box30493_12_gram51_rightRows.map Grid.ofRows
private theorem box30493_12_gram51_right_eq : splitChild? row30493Orientation.signs box30493_12_gram51_run64 0 0 3 5 (-103370419109348) true = box30493_12_gram51_right := by decide +kernel

private def box30493_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram51_left.bind (run row30493Orientation.signs 32 0xb1a881a6a194a1b3b1a3a982a3829832a6b0b8a0a280b860b160816061503120a2869286a0869185b375b07581738073956398538753865382537153215363526052953275325032a061a6b0))).map Grid.toRows)
private def box30493_12_gram52_run0 : Option (Grid 12) := box30493_12_gram52_run0Rows.map Grid.ofRows
private theorem box30493_12_gram52_run0_eq : (box30493_12_gram51_left.bind (run row30493Orientation.signs 32 0xb1a881a6a194a1b3b1a3a982a3829832a6b0b8a0a280b860b160816061503120a2869286a0869185b375b07581738073956398538753865382537153215363526052953275325032a061a6b0)) = box30493_12_gram52_run0 := by decide +kernel

private def box30493_12_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram52_run0.bind (run row30493Orientation.signs 6 0xb1a881a6a194a1b3b1a3a982))).map Grid.toRows)
private def box30493_12_gram52_run32 : Option (Grid 12) := box30493_12_gram52_run32Rows.map Grid.ofRows
private theorem box30493_12_gram52_run32_eq : (box30493_12_gram52_run0.bind (run row30493Orientation.signs 6 0xb1a881a6a194a1b3b1a3a982)) = box30493_12_gram52_run32 := by decide +kernel

private theorem box30493_12_gram52_run : box30493_12_gram51_left.bind (run row30493Orientation.signs 38 0xb1a881a6a194a1b3b1a3a982a3829832a6b0b8a0a280b860b160816061503120a2869286a0869185b375b07581738073956398538753865382537153215363526052953275325032a061a6b0) = box30493_12_gram52_run32 :=
  run_from_eq row30493Orientation.signs 32 6 0xb1a881a6a194a1b3b1a3a982a3829832a6b0b8a0a280b860b160816061503120a2869286a0869185b375b07581738073956398538753865382537153215363526052953275325032a061a6b0 box30493_12_gram52_run0_eq (box30493_12_gram52_run32_eq)

def box30493_12_gram52 : Tree 12 := .close 38 0xb1a881a6a194a1b3b1a3a982a3829832a6b0b8a0a280b860b160816061503120a2869286a0869185b375b07581738073956398538753865382537153215363526052953275325032a061a6b0
private theorem box30493_12_gram52_checked : box30493_12_gram52.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram52_run (by decide +kernel)

private def box30493_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram51_right.bind (run row30493Orientation.signs 32 0x71b57195b1a491a4a194a1b3b1a3a982a3829832a941a280b160a160b4507150a2869286a086b375917591a49783807398639563875386538253a9826352605275325032a061a6b0a280))).map Grid.toRows)
private def box30493_12_gram53_run0 : Option (Grid 12) := box30493_12_gram53_run0Rows.map Grid.ofRows
private theorem box30493_12_gram53_run0_eq : (box30493_12_gram51_right.bind (run row30493Orientation.signs 32 0x71b57195b1a491a4a194a1b3b1a3a982a3829832a941a280b160a160b4507150a2869286a086b375917591a49783807398639563875386538253a9826352605275325032a061a6b0a280)) = box30493_12_gram53_run0 := by decide +kernel

private def box30493_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram53_run0.bind (run row30493Orientation.signs 5 0x71b57195b1a491a4a194))).map Grid.toRows)
private def box30493_12_gram53_run32 : Option (Grid 12) := box30493_12_gram53_run32Rows.map Grid.ofRows
private theorem box30493_12_gram53_run32_eq : (box30493_12_gram53_run0.bind (run row30493Orientation.signs 5 0x71b57195b1a491a4a194)) = box30493_12_gram53_run32 := by decide +kernel

private theorem box30493_12_gram53_run : box30493_12_gram51_right.bind (run row30493Orientation.signs 37 0x71b57195b1a491a4a194a1b3b1a3a982a3829832a941a280b160a160b4507150a2869286a086b375917591a49783807398639563875386538253a9826352605275325032a061a6b0a280) = box30493_12_gram53_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x71b57195b1a491a4a194a1b3b1a3a982a3829832a941a280b160a160b4507150a2869286a086b375917591a49783807398639563875386538253a9826352605275325032a061a6b0a280 box30493_12_gram53_run0_eq (box30493_12_gram53_run32_eq)

def box30493_12_gram53 : Tree 12 := .close 37 0x71b57195b1a491a4a194a1b3b1a3a982a3829832a941a280b160a160b4507150a2869286a086b375917591a49783807398639563875386538253a9826352605275325032a061a6b0a280
private theorem box30493_12_gram53_checked : box30493_12_gram53.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram53_run (by decide +kernel)

def box30493_12_gram51 : Tree 12 := .split 75 0xa0b8a286a041b8a0a280a160a0b8a061a6b0b8a0a041a160a0b8b075a6b0b8a0b860b560a0b8a0414085b075a1b35481b560b16084bab450a3b8b375b0755481403184bab860b560b450b0754392547142314031b5607120312074989286b175b07581739853745343925481423181606150215071203120807395638753865382532153849263526052983275327032503242313120 3 5 (-103370419109348) box30493_12_gram52 box30493_12_gram53
private theorem box30493_12_gram51_checked : box30493_12_gram51.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram51_run box30493_12_gram51_left_eq box30493_12_gram51_right_eq box30493_12_gram52_checked box30493_12_gram53_checked

def box30493_12_gram47 : Tree 12 := .split 0 0x0 2 3 (78684000546474) box30493_12_gram48 box30493_12_gram51
private theorem box30493_12_gram47_checked : box30493_12_gram47.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram47_run box30493_12_gram47_left_eq box30493_12_gram47_right_eq box30493_12_gram48_checked box30493_12_gram51_checked

private def box30493_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram46_right.bind (run row30493Orientation.signs 3 0x985395636352))).map Grid.toRows)
private def box30493_12_gram54_run0 : Option (Grid 12) := box30493_12_gram54_run0Rows.map Grid.ofRows
private theorem box30493_12_gram54_run0_eq : (box30493_12_gram46_right.bind (run row30493Orientation.signs 3 0x985395636352)) = box30493_12_gram54_run0 := by decide +kernel

private theorem box30493_12_gram54_run : box30493_12_gram46_right.bind (run row30493Orientation.signs 3 0x985395636352) = box30493_12_gram54_run0 :=
  box30493_12_gram54_run0_eq

private def box30493_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram54_run0 0 0 2 3 (78684000546474) false).map Grid.toRows)
private def box30493_12_gram54_left : Option (Grid 12) := box30493_12_gram54_leftRows.map Grid.ofRows
private theorem box30493_12_gram54_left_eq : splitChild? row30493Orientation.signs box30493_12_gram54_run0 0 0 2 3 (78684000546474) false = box30493_12_gram54_left := by decide +kernel

private def box30493_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram54_run0 0 0 2 3 (78684000546474) true).map Grid.toRows)
private def box30493_12_gram54_right : Option (Grid 12) := box30493_12_gram54_rightRows.map Grid.ofRows
private theorem box30493_12_gram54_right_eq : splitChild? row30493Orientation.signs box30493_12_gram54_run0 0 0 2 3 (78684000546474) true = box30493_12_gram54_right := by decide +kernel

private def box30493_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram54_left.bind (run row30493Orientation.signs 32 0x92868694829492848693649342938492648243829842423184bab4a8849243924382b4314231b86084bab375b175b075b1a4a1b34392b4314231b560b175b07543924231439242314210a3b8b37543914031b860b56071203120928691859175b075985381607150615021507120978380739563875386538253635260529532753270325032))).map Grid.toRows)
private def box30493_12_gram55_run0 : Option (Grid 12) := box30493_12_gram55_run0Rows.map Grid.ofRows
private theorem box30493_12_gram55_run0_eq : (box30493_12_gram54_left.bind (run row30493Orientation.signs 32 0x92868694829492848693649342938492648243829842423184bab4a8849243924382b4314231b86084bab375b175b075b1a4a1b34392b4314231b560b175b07543924231439242314210a3b8b37543914031b860b56071203120928691859175b075985381607150615021507120978380739563875386538253635260529532753270325032)) = box30493_12_gram55_run0 := by decide +kernel

private def box30493_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram55_run0.bind (run row30493Orientation.signs 32 0x92868694829492848693649342938492648243829842423184bab4a8849243924382b4314231b86084bab375b175b075b1a4a1b34392b4314231b560b175b075439242314392))).map Grid.toRows)
private def box30493_12_gram55_run32 : Option (Grid 12) := box30493_12_gram55_run32Rows.map Grid.ofRows
private theorem box30493_12_gram55_run32_eq : (box30493_12_gram55_run0.bind (run row30493Orientation.signs 32 0x92868694829492848693649342938492648243829842423184bab4a8849243924382b4314231b86084bab375b175b075b1a4a1b34392b4314231b560b175b075439242314392)) = box30493_12_gram55_run32 := by decide +kernel

private def box30493_12_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram55_run32.bind (run row30493Orientation.signs 3 0x928686948294))).map Grid.toRows)
private def box30493_12_gram55_run64 : Option (Grid 12) := box30493_12_gram55_run64Rows.map Grid.ofRows
private theorem box30493_12_gram55_run64_eq : (box30493_12_gram55_run32.bind (run row30493Orientation.signs 3 0x928686948294)) = box30493_12_gram55_run64 := by decide +kernel

private theorem box30493_12_gram55_run : box30493_12_gram54_left.bind (run row30493Orientation.signs 67 0x92868694829492848693649342938492648243829842423184bab4a8849243924382b4314231b86084bab375b175b075b1a4a1b34392b4314231b560b175b07543924231439242314210a3b8b37543914031b860b56071203120928691859175b075985381607150615021507120978380739563875386538253635260529532753270325032) = box30493_12_gram55_run64 :=
  run_from_eq row30493Orientation.signs 32 35 0x92868694829492848693649342938492648243829842423184bab4a8849243924382b4314231b86084bab375b175b075b1a4a1b34392b4314231b560b175b07543924231439242314210a3b8b37543914031b860b56071203120928691859175b075985381607150615021507120978380739563875386538253635260529532753270325032 box30493_12_gram55_run0_eq (run_from_eq row30493Orientation.signs 32 3 0x92868694829492848693649342938492648243829842423184bab4a8849243924382b4314231b86084bab375b175b075b1a4a1b34392b4314231b560b175b075439242314392 box30493_12_gram55_run32_eq (box30493_12_gram55_run64_eq))

def box30493_12_gram55 : Tree 12 := .close 67 0x92868694829492848693649342938492648243829842423184bab4a8849243924382b4314231b86084bab375b175b075b1a4a1b34392b4314231b560b175b07543924231439242314210a3b8b37543914031b860b56071203120928691859175b075985381607150615021507120978380739563875386538253635260529532753270325032
private theorem box30493_12_gram55_checked : box30493_12_gram55.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram55_run (by decide +kernel)

private def box30493_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram54_right.bind (run row30493Orientation.signs 32 0x84ba429874b5b075849243925471b4314231b860b56084ba74b5b375b175b075b1a443924382b43154314231b1a443924382b4314231b860b56084bab375b175b075b1a4849243924382b4314231b1a4a1b34392b4314231b860b56084baa3b8b375b175b0754392b4314231b860b560b07543924231b560b375b175b07543924231439243825471b560421040317120312074989286b07598537453439242312150312054979286807395638753865382532153635260529832753270325032))).map Grid.toRows)
private def box30493_12_gram56_run0 : Option (Grid 12) := box30493_12_gram56_run0Rows.map Grid.ofRows
private theorem box30493_12_gram56_run0_eq : (box30493_12_gram54_right.bind (run row30493Orientation.signs 32 0x84ba429874b5b075849243925471b4314231b860b56084ba74b5b375b175b075b1a443924382b43154314231b1a443924382b4314231b860b56084bab375b175b075b1a4849243924382b4314231b1a4a1b34392b4314231b860b56084baa3b8b375b175b0754392b4314231b860b560b07543924231b560b375b175b07543924231439243825471b560421040317120312074989286b07598537453439242312150312054979286807395638753865382532153635260529832753270325032)) = box30493_12_gram56_run0 := by decide +kernel

private def box30493_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram56_run0.bind (run row30493Orientation.signs 32 0x84ba429874b5b075849243925471b4314231b860b56084ba74b5b375b175b075b1a443924382b43154314231b1a443924382b4314231b860b56084bab375b175b075b1a4849243924382b4314231b1a4a1b34392b4314231b860b56084baa3b8b375b175b0754392b4314231b860b560b07543924231b560b375b175b0754392))).map Grid.toRows)
private def box30493_12_gram56_run32 : Option (Grid 12) := box30493_12_gram56_run32Rows.map Grid.ofRows
private theorem box30493_12_gram56_run32_eq : (box30493_12_gram56_run0.bind (run row30493Orientation.signs 32 0x84ba429874b5b075849243925471b4314231b860b56084ba74b5b375b175b075b1a443924382b43154314231b1a443924382b4314231b860b56084bab375b175b075b1a4849243924382b4314231b1a4a1b34392b4314231b860b56084baa3b8b375b175b0754392b4314231b860b560b07543924231b560b375b175b0754392)) = box30493_12_gram56_run32 := by decide +kernel

private def box30493_12_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram56_run32.bind (run row30493Orientation.signs 32 0x84ba429874b5b075849243925471b4314231b860b56084ba74b5b375b175b075b1a443924382b43154314231b1a443924382b4314231b860b56084bab375b175))).map Grid.toRows)
private def box30493_12_gram56_run64 : Option (Grid 12) := box30493_12_gram56_run64Rows.map Grid.ofRows
private theorem box30493_12_gram56_run64_eq : (box30493_12_gram56_run32.bind (run row30493Orientation.signs 32 0x84ba429874b5b075849243925471b4314231b860b56084ba74b5b375b175b075b1a443924382b43154314231b1a443924382b4314231b860b56084bab375b175)) = box30493_12_gram56_run64 := by decide +kernel

private theorem box30493_12_gram56_run : box30493_12_gram54_right.bind (run row30493Orientation.signs 96 0x84ba429874b5b075849243925471b4314231b860b56084ba74b5b375b175b075b1a443924382b43154314231b1a443924382b4314231b860b56084bab375b175b075b1a4849243924382b4314231b1a4a1b34392b4314231b860b56084baa3b8b375b175b0754392b4314231b860b560b07543924231b560b375b175b07543924231439243825471b560421040317120312074989286b07598537453439242312150312054979286807395638753865382532153635260529832753270325032) = box30493_12_gram56_run64 :=
  run_from_eq row30493Orientation.signs 32 64 0x84ba429874b5b075849243925471b4314231b860b56084ba74b5b375b175b075b1a443924382b43154314231b1a443924382b4314231b860b56084bab375b175b075b1a4849243924382b4314231b1a4a1b34392b4314231b860b56084baa3b8b375b175b0754392b4314231b860b560b07543924231b560b375b175b07543924231439243825471b560421040317120312074989286b07598537453439242312150312054979286807395638753865382532153635260529832753270325032 box30493_12_gram56_run0_eq (run_from_eq row30493Orientation.signs 32 32 0x84ba429874b5b075849243925471b4314231b860b56084ba74b5b375b175b075b1a443924382b43154314231b1a443924382b4314231b860b56084bab375b175b075b1a4849243924382b4314231b1a4a1b34392b4314231b860b56084baa3b8b375b175b0754392b4314231b860b560b07543924231b560b375b175b0754392 box30493_12_gram56_run32_eq (box30493_12_gram56_run64_eq))

private def box30493_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram56_run64 0 0 3 5 (-97682844470468) false).map Grid.toRows)
private def box30493_12_gram56_left : Option (Grid 12) := box30493_12_gram56_leftRows.map Grid.ofRows
private theorem box30493_12_gram56_left_eq : splitChild? row30493Orientation.signs box30493_12_gram56_run64 0 0 3 5 (-97682844470468) false = box30493_12_gram56_left := by decide +kernel

private def box30493_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram56_run64 0 0 3 5 (-97682844470468) true).map Grid.toRows)
private def box30493_12_gram56_right : Option (Grid 12) := box30493_12_gram56_rightRows.map Grid.ofRows
private theorem box30493_12_gram56_right_eq : splitChild? row30493Orientation.signs box30493_12_gram56_run64 0 0 3 5 (-97682844470468) true = box30493_12_gram56_right := by decide +kernel

private def box30493_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram56_left.bind (run row30493Orientation.signs 28 0x2154549342934253439243825471423121507120312084bab4a8749842989286978395639853875386537453825321538492438263525032))).map Grid.toRows)
private def box30493_12_gram57_run0 : Option (Grid 12) := box30493_12_gram57_run0Rows.map Grid.ofRows
private theorem box30493_12_gram57_run0_eq : (box30493_12_gram56_left.bind (run row30493Orientation.signs 28 0x2154549342934253439243825471423121507120312084bab4a8749842989286978395639853875386537453825321538492438263525032)) = box30493_12_gram57_run0 := by decide +kernel

private theorem box30493_12_gram57_run : box30493_12_gram56_left.bind (run row30493Orientation.signs 28 0x2154549342934253439243825471423121507120312084bab4a8749842989286978395639853875386537453825321538492438263525032) = box30493_12_gram57_run0 :=
  box30493_12_gram57_run0_eq

def box30493_12_gram57 : Tree 12 := .close 28 0x2154549342934253439243825471423121507120312084bab4a8749842989286978395639853875386537453825321538492438263525032
private theorem box30493_12_gram57_checked : box30493_12_gram57.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram57_run (by decide +kernel)

private def box30493_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram56_right.bind (run row30493Orientation.signs 31 0x9853984343924382425154312150312084bab4a842989286b4755493956398538653745382532153849243924382635275325032547174314231b860b560))).map Grid.toRows)
private def box30493_12_gram58_run0 : Option (Grid 12) := box30493_12_gram58_run0Rows.map Grid.ofRows
private theorem box30493_12_gram58_run0_eq : (box30493_12_gram56_right.bind (run row30493Orientation.signs 31 0x9853984343924382425154312150312084bab4a842989286b4755493956398538653745382532153849243924382635275325032547174314231b860b560)) = box30493_12_gram58_run0 := by decide +kernel

private theorem box30493_12_gram58_run : box30493_12_gram56_right.bind (run row30493Orientation.signs 31 0x9853984343924382425154312150312084bab4a842989286b4755493956398538653745382532153849243924382635275325032547174314231b860b560) = box30493_12_gram58_run0 :=
  box30493_12_gram58_run0_eq

def box30493_12_gram58 : Tree 12 := .close 31 0x9853984343924382425154312150312084bab4a842989286b4755493956398538653745382532153849243924382635275325032547174314231b860b560
private theorem box30493_12_gram58_checked : box30493_12_gram58.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram58_run (by decide +kernel)

def box30493_12_gram56 : Tree 12 := .split 96 0x84ba429874b5b075849243925471b4314231b860b56084ba74b5b375b175b075b1a443924382b43154314231b1a443924382b4314231b860b56084bab375b175b075b1a4849243924382b4314231b1a4a1b34392b4314231b860b56084baa3b8b375b175b0754392b4314231b860b560b07543924231b560b375b175b07543924231439243825471b560421040317120312074989286b07598537453439242312150312054979286807395638753865382532153635260529832753270325032 3 5 (-97682844470468) box30493_12_gram57 box30493_12_gram58
private theorem box30493_12_gram56_checked : box30493_12_gram56.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram56_run box30493_12_gram56_left_eq box30493_12_gram56_right_eq box30493_12_gram57_checked box30493_12_gram58_checked

def box30493_12_gram54 : Tree 12 := .split 3 0x985395636352 2 3 (78684000546474) box30493_12_gram55 box30493_12_gram56
private theorem box30493_12_gram54_checked : box30493_12_gram54.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram54_run box30493_12_gram54_left_eq box30493_12_gram54_right_eq box30493_12_gram55_checked box30493_12_gram56_checked

def box30493_12_gram46 : Tree 12 := .split 2 0x21539832 3 5 (-100526631789908) box30493_12_gram47 box30493_12_gram54
private theorem box30493_12_gram46_checked : box30493_12_gram46.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram46_run box30493_12_gram46_left_eq box30493_12_gram46_right_eq box30493_12_gram47_checked box30493_12_gram54_checked

def box30493_12_gram38 : Tree 12 := .split 1 0x8720 2 3 (73948015177200) box30493_12_gram39 box30493_12_gram46
theorem box30493_12_gram38_checked : box30493_12_gram38.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram38_run box30493_12_gram38_left_eq box30493_12_gram38_right_eq box30493_12_gram39_checked box30493_12_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
