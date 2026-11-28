module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.Bounds

/-! # Gram checks for row 30493 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram46_left.bind (run row30493Orientation.signs 2 0x87929832))).map Grid.toRows)
private def box30493_0_gram47_run0 : Option (Grid 12) := box30493_0_gram47_run0Rows.map Grid.ofRows
private theorem box30493_0_gram47_run0_eq : (box30493_0_gram46_left.bind (run row30493Orientation.signs 2 0x87929832)) = box30493_0_gram47_run0 := by decide +kernel

private theorem box30493_0_gram47_run : box30493_0_gram46_left.bind (run row30493Orientation.signs 2 0x87929832) = box30493_0_gram47_run0 :=
  box30493_0_gram47_run0_eq

private def box30493_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram47_run0 0 0 3 5 (-85065168438236) false).map Grid.toRows)
private def box30493_0_gram47_left : Option (Grid 12) := box30493_0_gram47_leftRows.map Grid.ofRows
private theorem box30493_0_gram47_left_eq : splitChild? row30493Orientation.signs box30493_0_gram47_run0 0 0 3 5 (-85065168438236) false = box30493_0_gram47_left := by decide +kernel

private def box30493_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram47_run0 0 0 3 5 (-85065168438236) true).map Grid.toRows)
private def box30493_0_gram47_right : Option (Grid 12) := box30493_0_gram47_rightRows.map Grid.ofRows
private theorem box30493_0_gram47_right_eq : splitChild? row30493Orientation.signs box30493_0_gram47_run0 0 0 3 5 (-85065168438236) true = box30493_0_gram47_right := by decide +kernel

private theorem box30493_0_gram48_run : box30493_0_gram47_left.bind (run row30493Orientation.signs 0 0x0) = box30493_0_gram47_left :=
  run_from_zero row30493Orientation.signs 0 box30493_0_gram47_left

private def box30493_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram47_left 0 0 2 3 (73155953377515) false).map Grid.toRows)
private def box30493_0_gram48_left : Option (Grid 12) := box30493_0_gram48_leftRows.map Grid.ofRows
private theorem box30493_0_gram48_left_eq : splitChild? row30493Orientation.signs box30493_0_gram47_left 0 0 2 3 (73155953377515) false = box30493_0_gram48_left := by decide +kernel

private def box30493_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram47_left 0 0 2 3 (73155953377515) true).map Grid.toRows)
private def box30493_0_gram48_right : Option (Grid 12) := box30493_0_gram48_rightRows.map Grid.ofRows
private theorem box30493_0_gram48_right_eq : splitChild? row30493Orientation.signs box30493_0_gram47_left 0 0 2 3 (73155953377515) true = box30493_0_gram48_right := by decide +kernel

private def box30493_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram48_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_0_gram49_run0 : Option (Grid 12) := box30493_0_gram49_run0Rows.map Grid.ofRows
private theorem box30493_0_gram49_run0_eq : (box30493_0_gram48_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_0_gram49_run0 := by decide +kernel

private theorem box30493_0_gram49_run : box30493_0_gram48_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_0_gram49_run0 :=
  box30493_0_gram49_run0_eq

private def box30493_0_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram49_run0 0 0 3 5 (-96974383498957) false).map Grid.toRows)
private def box30493_0_gram49_left : Option (Grid 12) := box30493_0_gram49_leftRows.map Grid.ofRows
private theorem box30493_0_gram49_left_eq : splitChild? row30493Orientation.signs box30493_0_gram49_run0 0 0 3 5 (-96974383498957) false = box30493_0_gram49_left := by decide +kernel

private def box30493_0_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram49_run0 0 0 3 5 (-96974383498957) true).map Grid.toRows)
private def box30493_0_gram49_right : Option (Grid 12) := box30493_0_gram49_rightRows.map Grid.ofRows
private theorem box30493_0_gram49_right_eq : splitChild? row30493Orientation.signs box30493_0_gram49_run0 0 0 3 5 (-96974383498957) true = box30493_0_gram49_right := by decide +kernel

private def box30493_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram49_left.bind (run row30493Orientation.signs 3 0xb853b3757532))).map Grid.toRows)
private def box30493_0_gram50_run0 : Option (Grid 12) := box30493_0_gram50_run0Rows.map Grid.ofRows
private theorem box30493_0_gram50_run0_eq : (box30493_0_gram49_left.bind (run row30493Orientation.signs 3 0xb853b3757532)) = box30493_0_gram50_run0 := by decide +kernel

private theorem box30493_0_gram50_run : box30493_0_gram49_left.bind (run row30493Orientation.signs 3 0xb853b3757532) = box30493_0_gram50_run0 :=
  box30493_0_gram50_run0_eq

private def box30493_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram50_run0 0 0 2 3 (67201345847154) false).map Grid.toRows)
private def box30493_0_gram50_left : Option (Grid 12) := box30493_0_gram50_leftRows.map Grid.ofRows
private theorem box30493_0_gram50_left_eq : splitChild? row30493Orientation.signs box30493_0_gram50_run0 0 0 2 3 (67201345847154) false = box30493_0_gram50_left := by decide +kernel

private def box30493_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram50_run0 0 0 2 3 (67201345847154) true).map Grid.toRows)
private def box30493_0_gram50_right : Option (Grid 12) := box30493_0_gram50_rightRows.map Grid.ofRows
private theorem box30493_0_gram50_right_eq : splitChild? row30493Orientation.signs box30493_0_gram50_run0 0 0 2 3 (67201345847154) true = box30493_0_gram50_right := by decide +kernel

private def box30493_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram50_left.bind (run row30493Orientation.signs 25 0xa194a982a1859175a2b3a2539832a5b381607160a3b8b8969286b975b3759563b26386537653825363526052983275325032))).map Grid.toRows)
private def box30493_0_gram51_run0 : Option (Grid 12) := box30493_0_gram51_run0Rows.map Grid.ofRows
private theorem box30493_0_gram51_run0_eq : (box30493_0_gram50_left.bind (run row30493Orientation.signs 25 0xa194a982a1859175a2b3a2539832a5b381607160a3b8b8969286b975b3759563b26386537653825363526052983275325032)) = box30493_0_gram51_run0 := by decide +kernel

private theorem box30493_0_gram51_run : box30493_0_gram50_left.bind (run row30493Orientation.signs 25 0xa194a982a1859175a2b3a2539832a5b381607160a3b8b8969286b975b3759563b26386537653825363526052983275325032) = box30493_0_gram51_run0 :=
  box30493_0_gram51_run0_eq

def box30493_0_gram51 : Tree 12 := .close 25 0xa194a982a1859175a2b3a2539832a5b381607160a3b8b8969286b975b3759563b26386537653825363526052983275325032
private theorem box30493_0_gram51_checked : box30493_0_gram51.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram50_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram51_run (by decide +kernel)

private def box30493_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram50_right.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a382a185b1759175a5b3a2b3a253812071203120a3b8a5b3b8602150a3b8b375b0758073956387538653b2538253635260529832753270325032))).map Grid.toRows)
private def box30493_0_gram52_run0 : Option (Grid 12) := box30493_0_gram52_run0Rows.map Grid.ofRows
private theorem box30493_0_gram52_run0_eq : (box30493_0_gram50_right.bind (run row30493Orientation.signs 32 0xa194a1b3b1a3a982a382a185b1759175a5b3a2b3a253812071203120a3b8a5b3b8602150a3b8b375b0758073956387538653b2538253635260529832753270325032)) = box30493_0_gram52_run0 := by decide +kernel

private def box30493_0_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram52_run0.bind (run row30493Orientation.signs 1 0xa194))).map Grid.toRows)
private def box30493_0_gram52_run32 : Option (Grid 12) := box30493_0_gram52_run32Rows.map Grid.ofRows
private theorem box30493_0_gram52_run32_eq : (box30493_0_gram52_run0.bind (run row30493Orientation.signs 1 0xa194)) = box30493_0_gram52_run32 := by decide +kernel

private theorem box30493_0_gram52_run : box30493_0_gram50_right.bind (run row30493Orientation.signs 33 0xa194a1b3b1a3a982a382a185b1759175a5b3a2b3a253812071203120a3b8a5b3b8602150a3b8b375b0758073956387538653b2538253635260529832753270325032) = box30493_0_gram52_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0xa194a1b3b1a3a982a382a185b1759175a5b3a2b3a253812071203120a3b8a5b3b8602150a3b8b375b0758073956387538653b2538253635260529832753270325032 box30493_0_gram52_run0_eq (box30493_0_gram52_run32_eq)

def box30493_0_gram52 : Tree 12 := .close 33 0xa194a1b3b1a3a982a382a185b1759175a5b3a2b3a253812071203120a3b8a5b3b8602150a3b8b375b0758073956387538653b2538253635260529832753270325032
private theorem box30493_0_gram52_checked : box30493_0_gram52.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram50_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram52_run (by decide +kernel)

def box30493_0_gram50 : Tree 12 := .split 3 0xb853b3757532 2 3 (67201345847154) box30493_0_gram51 box30493_0_gram52
private theorem box30493_0_gram50_checked : box30493_0_gram50.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram49_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram50_run box30493_0_gram50_left_eq box30493_0_gram50_right_eq box30493_0_gram51_checked box30493_0_gram52_checked

private def box30493_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram49_right.bind (run row30493Orientation.signs 30 0xa194a1b3a982a382b1759175a2b3716071203120a3b8a2b7a7b3b8539853b2537632b8602150b375b075807395638753865382536352605275325032))).map Grid.toRows)
private def box30493_0_gram53_run0 : Option (Grid 12) := box30493_0_gram53_run0Rows.map Grid.ofRows
private theorem box30493_0_gram53_run0_eq : (box30493_0_gram49_right.bind (run row30493Orientation.signs 30 0xa194a1b3a982a382b1759175a2b3716071203120a3b8a2b7a7b3b8539853b2537632b8602150b375b075807395638753865382536352605275325032)) = box30493_0_gram53_run0 := by decide +kernel

private theorem box30493_0_gram53_run : box30493_0_gram49_right.bind (run row30493Orientation.signs 30 0xa194a1b3a982a382b1759175a2b3716071203120a3b8a2b7a7b3b8539853b2537632b8602150b375b075807395638753865382536352605275325032) = box30493_0_gram53_run0 :=
  box30493_0_gram53_run0_eq

def box30493_0_gram53 : Tree 12 := .close 30 0xa194a1b3a982a382b1759175a2b3716071203120a3b8a2b7a7b3b8539853b2537632b8602150b375b075807395638753865382536352605275325032
private theorem box30493_0_gram53_checked : box30493_0_gram53.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram49_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram53_run (by decide +kernel)

def box30493_0_gram49 : Tree 12 := .split 1 0x7032 3 5 (-96974383498957) box30493_0_gram50 box30493_0_gram53
private theorem box30493_0_gram49_checked : box30493_0_gram49.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram48_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram49_run box30493_0_gram49_left_eq box30493_0_gram49_right_eq box30493_0_gram50_checked box30493_0_gram53_checked

private def box30493_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram48_right.bind (run row30493Orientation.signs 3 0xb37575327032))).map Grid.toRows)
private def box30493_0_gram54_run0 : Option (Grid 12) := box30493_0_gram54_run0Rows.map Grid.ofRows
private theorem box30493_0_gram54_run0_eq : (box30493_0_gram48_right.bind (run row30493Orientation.signs 3 0xb37575327032)) = box30493_0_gram54_run0 := by decide +kernel

private theorem box30493_0_gram54_run : box30493_0_gram48_right.bind (run row30493Orientation.signs 3 0xb37575327032) = box30493_0_gram54_run0 :=
  box30493_0_gram54_run0_eq

private def box30493_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram54_run0 0 0 3 5 (-96974383498957) false).map Grid.toRows)
private def box30493_0_gram54_left : Option (Grid 12) := box30493_0_gram54_leftRows.map Grid.ofRows
private theorem box30493_0_gram54_left_eq : splitChild? row30493Orientation.signs box30493_0_gram54_run0 0 0 3 5 (-96974383498957) false = box30493_0_gram54_left := by decide +kernel

private def box30493_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram54_run0 0 0 3 5 (-96974383498957) true).map Grid.toRows)
private def box30493_0_gram54_right : Option (Grid 12) := box30493_0_gram54_rightRows.map Grid.ofRows
private theorem box30493_0_gram54_right_eq : splitChild? row30493Orientation.signs box30493_0_gram54_run0 0 0 3 5 (-96974383498957) true = box30493_0_gram54_right := by decide +kernel

private def box30493_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram54_left.bind (run row30493Orientation.signs 18 0xa185a5b34031b16081603120a3b8b375b0758073b8538653b15321536352605275325032))).map Grid.toRows)
private def box30493_0_gram55_run0 : Option (Grid 12) := box30493_0_gram55_run0Rows.map Grid.ofRows
private theorem box30493_0_gram55_run0_eq : (box30493_0_gram54_left.bind (run row30493Orientation.signs 18 0xa185a5b34031b16081603120a3b8b375b0758073b8538653b15321536352605275325032)) = box30493_0_gram55_run0 := by decide +kernel

private theorem box30493_0_gram55_run : box30493_0_gram54_left.bind (run row30493Orientation.signs 18 0xa185a5b34031b16081603120a3b8b375b0758073b8538653b15321536352605275325032) = box30493_0_gram55_run0 :=
  box30493_0_gram55_run0_eq

private def box30493_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram55_run0 0 0 2 3 (79110560907875) false).map Grid.toRows)
private def box30493_0_gram55_left : Option (Grid 12) := box30493_0_gram55_leftRows.map Grid.ofRows
private theorem box30493_0_gram55_left_eq : splitChild? row30493Orientation.signs box30493_0_gram55_run0 0 0 2 3 (79110560907875) false = box30493_0_gram55_left := by decide +kernel

private def box30493_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram55_run0 0 0 2 3 (79110560907875) true).map Grid.toRows)
private def box30493_0_gram55_right : Option (Grid 12) := box30493_0_gram55_rightRows.map Grid.ofRows
private theorem box30493_0_gram55_right_eq : splitChild? row30493Orientation.signs box30493_0_gram55_run0 0 0 2 3 (79110560907875) true = box30493_0_gram55_right := by decide +kernel

private def box30493_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram55_left.bind (run row30493Orientation.signs 32 0x821081baa185b175b194a5b3b860b5607120a3b8b4969175b075b953b860b5608160215071206410b375b0758073956387538653635260529532753270325032))).map Grid.toRows)
private def box30493_0_gram56_run0 : Option (Grid 12) := box30493_0_gram56_run0Rows.map Grid.ofRows
private theorem box30493_0_gram56_run0_eq : (box30493_0_gram55_left.bind (run row30493Orientation.signs 32 0x821081baa185b175b194a5b3b860b5607120a3b8b4969175b075b953b860b5608160215071206410b375b0758073956387538653635260529532753270325032)) = box30493_0_gram56_run0 := by decide +kernel

private theorem box30493_0_gram56_run : box30493_0_gram55_left.bind (run row30493Orientation.signs 32 0x821081baa185b175b194a5b3b860b5607120a3b8b4969175b075b953b860b5608160215071206410b375b0758073956387538653635260529532753270325032) = box30493_0_gram56_run0 :=
  box30493_0_gram56_run0_eq

def box30493_0_gram56 : Tree 12 := .close 32 0x821081baa185b175b194a5b3b860b5607120a3b8b4969175b075b953b860b5608160215071206410b375b0758073956387538653635260529532753270325032
private theorem box30493_0_gram56_checked : box30493_0_gram56.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram55_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram56_run (by decide +kernel)

private def box30493_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram55_right.bind (run row30493Orientation.signs 32 0x80bab075a083a061a041a6b0a680b860b560a3b8b075a1b3a083a0414031b860b5603120a3b8b375b075a1b38073875386532153635260527532703250323120))).map Grid.toRows)
private def box30493_0_gram57_run0 : Option (Grid 12) := box30493_0_gram57_run0Rows.map Grid.ofRows
private theorem box30493_0_gram57_run0_eq : (box30493_0_gram55_right.bind (run row30493Orientation.signs 32 0x80bab075a083a061a041a6b0a680b860b560a3b8b075a1b3a083a0414031b860b5603120a3b8b375b075a1b38073875386532153635260527532703250323120)) = box30493_0_gram57_run0 := by decide +kernel

private theorem box30493_0_gram57_run : box30493_0_gram55_right.bind (run row30493Orientation.signs 32 0x80bab075a083a061a041a6b0a680b860b560a3b8b075a1b3a083a0414031b860b5603120a3b8b375b075a1b38073875386532153635260527532703250323120) = box30493_0_gram57_run0 :=
  box30493_0_gram57_run0_eq

def box30493_0_gram57 : Tree 12 := .close 32 0x80bab075a083a061a041a6b0a680b860b560a3b8b075a1b3a083a0414031b860b5603120a3b8b375b075a1b38073875386532153635260527532703250323120
private theorem box30493_0_gram57_checked : box30493_0_gram57.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram55_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram57_run (by decide +kernel)

def box30493_0_gram55 : Tree 12 := .split 18 0xa185a5b34031b16081603120a3b8b375b0758073b8538653b15321536352605275325032 2 3 (79110560907875) box30493_0_gram56 box30493_0_gram57
private theorem box30493_0_gram55_checked : box30493_0_gram55.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram54_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram55_run box30493_0_gram55_left_eq box30493_0_gram55_right_eq box30493_0_gram56_checked box30493_0_gram57_checked

private def box30493_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram54_right.bind (run row30493Orientation.signs 32 0x803181ba31bab1a8a185a194a5b3a982a382a2b3a382a2b3a2b7b1759175a7b381207120a3b8b8539853b253b86081602150b375b0758073956387538653825321536352605275325032))).map Grid.toRows)
private def box30493_0_gram58_run0 : Option (Grid 12) := box30493_0_gram58_run0Rows.map Grid.ofRows
private theorem box30493_0_gram58_run0_eq : (box30493_0_gram54_right.bind (run row30493Orientation.signs 32 0x803181ba31bab1a8a185a194a5b3a982a382a2b3a382a2b3a2b7b1759175a7b381207120a3b8b8539853b253b86081602150b375b0758073956387538653825321536352605275325032)) = box30493_0_gram58_run0 := by decide +kernel

private def box30493_0_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram58_run0.bind (run row30493Orientation.signs 5 0x803181ba31bab1a8a185))).map Grid.toRows)
private def box30493_0_gram58_run32 : Option (Grid 12) := box30493_0_gram58_run32Rows.map Grid.ofRows
private theorem box30493_0_gram58_run32_eq : (box30493_0_gram58_run0.bind (run row30493Orientation.signs 5 0x803181ba31bab1a8a185)) = box30493_0_gram58_run32 := by decide +kernel

private theorem box30493_0_gram58_run : box30493_0_gram54_right.bind (run row30493Orientation.signs 37 0x803181ba31bab1a8a185a194a5b3a982a382a2b3a382a2b3a2b7b1759175a7b381207120a3b8b8539853b253b86081602150b375b0758073956387538653825321536352605275325032) = box30493_0_gram58_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x803181ba31bab1a8a185a194a5b3a982a382a2b3a382a2b3a2b7b1759175a7b381207120a3b8b8539853b253b86081602150b375b0758073956387538653825321536352605275325032 box30493_0_gram58_run0_eq (box30493_0_gram58_run32_eq)

def box30493_0_gram58 : Tree 12 := .close 37 0x803181ba31bab1a8a185a194a5b3a982a382a2b3a382a2b3a2b7b1759175a7b381207120a3b8b8539853b253b86081602150b375b0758073956387538653825321536352605275325032
private theorem box30493_0_gram58_checked : box30493_0_gram58.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram54_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram58_run (by decide +kernel)

def box30493_0_gram54 : Tree 12 := .split 3 0xb37575327032 3 5 (-96974383498957) box30493_0_gram55 box30493_0_gram58
private theorem box30493_0_gram54_checked : box30493_0_gram54.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram48_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram54_run box30493_0_gram54_left_eq box30493_0_gram54_right_eq box30493_0_gram55_checked box30493_0_gram58_checked

def box30493_0_gram48 : Tree 12 := .split 0 0x0 2 3 (73155953377515) box30493_0_gram49 box30493_0_gram54
private theorem box30493_0_gram48_checked : box30493_0_gram48.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram47_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram48_run box30493_0_gram48_left_eq box30493_0_gram48_right_eq box30493_0_gram49_checked box30493_0_gram54_checked

private def box30493_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram47_right.bind (run row30493Orientation.signs 2 0x95636352))).map Grid.toRows)
private def box30493_0_gram59_run0 : Option (Grid 12) := box30493_0_gram59_run0Rows.map Grid.ofRows
private theorem box30493_0_gram59_run0_eq : (box30493_0_gram47_right.bind (run row30493Orientation.signs 2 0x95636352)) = box30493_0_gram59_run0 := by decide +kernel

private theorem box30493_0_gram59_run : box30493_0_gram47_right.bind (run row30493Orientation.signs 2 0x95636352) = box30493_0_gram59_run0 :=
  box30493_0_gram59_run0_eq

private def box30493_0_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram59_run0 0 0 2 3 (73155953377515) false).map Grid.toRows)
private def box30493_0_gram59_left : Option (Grid 12) := box30493_0_gram59_leftRows.map Grid.ofRows
private theorem box30493_0_gram59_left_eq : splitChild? row30493Orientation.signs box30493_0_gram59_run0 0 0 2 3 (73155953377515) false = box30493_0_gram59_left := by decide +kernel

private def box30493_0_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram59_run0 0 0 2 3 (73155953377515) true).map Grid.toRows)
private def box30493_0_gram59_right : Option (Grid 12) := box30493_0_gram59_rightRows.map Grid.ofRows
private theorem box30493_0_gram59_right_eq : splitChild? row30493Orientation.signs box30493_0_gram59_run0 0 0 2 3 (73155953377515) true = box30493_0_gram59_right := by decide +kernel

private def box30493_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram59_left.bind (run row30493Orientation.signs 6 0xa2b7a7b3b253b37575327032))).map Grid.toRows)
private def box30493_0_gram60_run0 : Option (Grid 12) := box30493_0_gram60_run0Rows.map Grid.ofRows
private theorem box30493_0_gram60_run0_eq : (box30493_0_gram59_left.bind (run row30493Orientation.signs 6 0xa2b7a7b3b253b37575327032)) = box30493_0_gram60_run0 := by decide +kernel

private theorem box30493_0_gram60_run : box30493_0_gram59_left.bind (run row30493Orientation.signs 6 0xa2b7a7b3b253b37575327032) = box30493_0_gram60_run0 :=
  box30493_0_gram60_run0_eq

private def box30493_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram60_run0 0 0 3 5 (-73155953377515) false).map Grid.toRows)
private def box30493_0_gram60_left : Option (Grid 12) := box30493_0_gram60_leftRows.map Grid.ofRows
private theorem box30493_0_gram60_left_eq : splitChild? row30493Orientation.signs box30493_0_gram60_run0 0 0 3 5 (-73155953377515) false = box30493_0_gram60_left := by decide +kernel

private def box30493_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram60_run0 0 0 3 5 (-73155953377515) true).map Grid.toRows)
private def box30493_0_gram60_right : Option (Grid 12) := box30493_0_gram60_rightRows.map Grid.ofRows
private theorem box30493_0_gram60_right_eq : splitChild? row30493Orientation.signs box30493_0_gram60_run0 0 0 3 5 (-73155953377515) true = box30493_0_gram60_right := by decide +kernel

private def box30493_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram60_left.bind (run row30493Orientation.signs 24 0xa194a982983292b6a1859175a5b3a2b3b95381607160a3b8b896b975b3759563b8538653765382536352605275325032))).map Grid.toRows)
private def box30493_0_gram61_run0 : Option (Grid 12) := box30493_0_gram61_run0Rows.map Grid.ofRows
private theorem box30493_0_gram61_run0_eq : (box30493_0_gram60_left.bind (run row30493Orientation.signs 24 0xa194a982983292b6a1859175a5b3a2b3b95381607160a3b8b896b975b3759563b8538653765382536352605275325032)) = box30493_0_gram61_run0 := by decide +kernel

private theorem box30493_0_gram61_run : box30493_0_gram60_left.bind (run row30493Orientation.signs 24 0xa194a982983292b6a1859175a5b3a2b3b95381607160a3b8b896b975b3759563b8538653765382536352605275325032) = box30493_0_gram61_run0 :=
  box30493_0_gram61_run0_eq

def box30493_0_gram61 : Tree 12 := .close 24 0xa194a982983292b6a1859175a5b3a2b3b95381607160a3b8b896b975b3759563b8538653765382536352605275325032
private theorem box30493_0_gram61_checked : box30493_0_gram61.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram60_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram61_run (by decide +kernel)

private def box30493_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram60_right.bind (run row30493Orientation.signs 22 0xa194a982a1859175a5b3a2b381607160a3b8b896b975b375b853985386537653825363526052953275325032))).map Grid.toRows)
private def box30493_0_gram62_run0 : Option (Grid 12) := box30493_0_gram62_run0Rows.map Grid.ofRows
private theorem box30493_0_gram62_run0_eq : (box30493_0_gram60_right.bind (run row30493Orientation.signs 22 0xa194a982a1859175a5b3a2b381607160a3b8b896b975b375b853985386537653825363526052953275325032)) = box30493_0_gram62_run0 := by decide +kernel

private theorem box30493_0_gram62_run : box30493_0_gram60_right.bind (run row30493Orientation.signs 22 0xa194a982a1859175a5b3a2b381607160a3b8b896b975b375b853985386537653825363526052953275325032) = box30493_0_gram62_run0 :=
  box30493_0_gram62_run0_eq

def box30493_0_gram62 : Tree 12 := .close 22 0xa194a982a1859175a5b3a2b381607160a3b8b896b975b375b853985386537653825363526052953275325032
private theorem box30493_0_gram62_checked : box30493_0_gram62.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram60_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram62_run (by decide +kernel)

def box30493_0_gram60 : Tree 12 := .split 6 0xa2b7a7b3b253b37575327032 3 5 (-73155953377515) box30493_0_gram61 box30493_0_gram62
private theorem box30493_0_gram60_checked : box30493_0_gram60.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram59_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram60_run box30493_0_gram60_left_eq box30493_0_gram60_right_eq box30493_0_gram61_checked box30493_0_gram62_checked

private def box30493_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram59_right.bind (run row30493Orientation.signs 7 0xa2b7a7b3b2539832b37575327032))).map Grid.toRows)
private def box30493_0_gram63_run0 : Option (Grid 12) := box30493_0_gram63_run0Rows.map Grid.ofRows
private theorem box30493_0_gram63_run0_eq : (box30493_0_gram59_right.bind (run row30493Orientation.signs 7 0xa2b7a7b3b2539832b37575327032)) = box30493_0_gram63_run0 := by decide +kernel

private theorem box30493_0_gram63_run : box30493_0_gram59_right.bind (run row30493Orientation.signs 7 0xa2b7a7b3b2539832b37575327032) = box30493_0_gram63_run0 :=
  box30493_0_gram63_run0_eq

private def box30493_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram63_run0 0 0 3 5 (-73155953377515) false).map Grid.toRows)
private def box30493_0_gram63_left : Option (Grid 12) := box30493_0_gram63_leftRows.map Grid.ofRows
private theorem box30493_0_gram63_left_eq : splitChild? row30493Orientation.signs box30493_0_gram63_run0 0 0 3 5 (-73155953377515) false = box30493_0_gram63_left := by decide +kernel

private def box30493_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram63_run0 0 0 3 5 (-73155953377515) true).map Grid.toRows)
private def box30493_0_gram63_right : Option (Grid 12) := box30493_0_gram63_rightRows.map Grid.ofRows
private theorem box30493_0_gram63_right_eq : splitChild? row30493Orientation.signs box30493_0_gram63_run0 0 0 3 5 (-73155953377515) true = box30493_0_gram63_right := by decide +kernel

private def box30493_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram63_left.bind (run row30493Orientation.signs 32 0x31bab1a8a185b175a194a5b3a982a3828120712031209175a2b3b853985397537160216021507120a3b8b37580739563b853b253825321536352605275325032))).map Grid.toRows)
private def box30493_0_gram64_run0 : Option (Grid 12) := box30493_0_gram64_run0Rows.map Grid.ofRows
private theorem box30493_0_gram64_run0_eq : (box30493_0_gram63_left.bind (run row30493Orientation.signs 32 0x31bab1a8a185b175a194a5b3a982a3828120712031209175a2b3b853985397537160216021507120a3b8b37580739563b853b253825321536352605275325032)) = box30493_0_gram64_run0 := by decide +kernel

private theorem box30493_0_gram64_run : box30493_0_gram63_left.bind (run row30493Orientation.signs 32 0x31bab1a8a185b175a194a5b3a982a3828120712031209175a2b3b853985397537160216021507120a3b8b37580739563b853b253825321536352605275325032) = box30493_0_gram64_run0 :=
  box30493_0_gram64_run0_eq

def box30493_0_gram64 : Tree 12 := .close 32 0x31bab1a8a185b175a194a5b3a982a3828120712031209175a2b3b853985397537160216021507120a3b8b37580739563b853b253825321536352605275325032
private theorem box30493_0_gram64_checked : box30493_0_gram64.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram63_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram64_run (by decide +kernel)

private def box30493_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram63_right.bind (run row30493Orientation.signs 32 0xa185a194a5b3a982a3828160812091756175a2b398539753b25371602150a3b892b6b896b375768380739563b953b85387538653825363526052953275325032))).map Grid.toRows)
private def box30493_0_gram65_run0 : Option (Grid 12) := box30493_0_gram65_run0Rows.map Grid.ofRows
private theorem box30493_0_gram65_run0_eq : (box30493_0_gram63_right.bind (run row30493Orientation.signs 32 0xa185a194a5b3a982a3828160812091756175a2b398539753b25371602150a3b892b6b896b375768380739563b953b85387538653825363526052953275325032)) = box30493_0_gram65_run0 := by decide +kernel

private theorem box30493_0_gram65_run : box30493_0_gram63_right.bind (run row30493Orientation.signs 32 0xa185a194a5b3a982a3828160812091756175a2b398539753b25371602150a3b892b6b896b375768380739563b953b85387538653825363526052953275325032) = box30493_0_gram65_run0 :=
  box30493_0_gram65_run0_eq

def box30493_0_gram65 : Tree 12 := .close 32 0xa185a194a5b3a982a3828160812091756175a2b398539753b25371602150a3b892b6b896b375768380739563b953b85387538653825363526052953275325032
private theorem box30493_0_gram65_checked : box30493_0_gram65.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram63_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram65_run (by decide +kernel)

def box30493_0_gram63 : Tree 12 := .split 7 0xa2b7a7b3b2539832b37575327032 3 5 (-73155953377515) box30493_0_gram64 box30493_0_gram65
private theorem box30493_0_gram63_checked : box30493_0_gram63.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram59_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram63_run box30493_0_gram63_left_eq box30493_0_gram63_right_eq box30493_0_gram64_checked box30493_0_gram65_checked

def box30493_0_gram59 : Tree 12 := .split 2 0x95636352 2 3 (73155953377515) box30493_0_gram60 box30493_0_gram63
private theorem box30493_0_gram59_checked : box30493_0_gram59.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram47_right = true :=
  Tree.checkToFrom_split_eq box30493_0_gram59_run box30493_0_gram59_left_eq box30493_0_gram59_right_eq box30493_0_gram60_checked box30493_0_gram63_checked

def box30493_0_gram47 : Tree 12 := .split 2 0x87929832 3 5 (-85065168438236) box30493_0_gram48 box30493_0_gram59
theorem box30493_0_gram47_checked : box30493_0_gram47.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram46_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram47_run box30493_0_gram47_left_eq box30493_0_gram47_right_eq box30493_0_gram48_checked box30493_0_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
