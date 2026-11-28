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
private def box30493_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram106_right.bind (run row30493Orientation.signs 2 0x87208253))).map Grid.toRows)
private def box30493_12_gram122_run0 : Option (Grid 12) := box30493_12_gram122_run0Rows.map Grid.ofRows
private theorem box30493_12_gram122_run0_eq : (box30493_12_gram106_right.bind (run row30493Orientation.signs 2 0x87208253)) = box30493_12_gram122_run0 := by decide +kernel

private theorem box30493_12_gram122_run : box30493_12_gram106_right.bind (run row30493Orientation.signs 2 0x87208253) = box30493_12_gram122_run0 :=
  box30493_12_gram122_run0_eq

private def box30493_12_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram122_run0 0 0 2 3 (92891956654297) false).map Grid.toRows)
private def box30493_12_gram122_left : Option (Grid 12) := box30493_12_gram122_leftRows.map Grid.ofRows
private theorem box30493_12_gram122_left_eq : splitChild? row30493Orientation.signs box30493_12_gram122_run0 0 0 2 3 (92891956654297) false = box30493_12_gram122_left := by decide +kernel

private def box30493_12_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram122_run0 0 0 2 3 (92891956654297) true).map Grid.toRows)
private def box30493_12_gram122_right : Option (Grid 12) := box30493_12_gram122_rightRows.map Grid.ofRows
private theorem box30493_12_gram122_right_eq : splitChild? row30493Orientation.signs box30493_12_gram122_run0 0 0 2 3 (92891956654297) true = box30493_12_gram122_right := by decide +kernel

private def box30493_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram122_left.bind (run row30493Orientation.signs 2 0x98327032))).map Grid.toRows)
private def box30493_12_gram123_run0 : Option (Grid 12) := box30493_12_gram123_run0Rows.map Grid.ofRows
private theorem box30493_12_gram123_run0_eq : (box30493_12_gram122_left.bind (run row30493Orientation.signs 2 0x98327032)) = box30493_12_gram123_run0 := by decide +kernel

private theorem box30493_12_gram123_run : box30493_12_gram122_left.bind (run row30493Orientation.signs 2 0x98327032) = box30493_12_gram123_run0 :=
  box30493_12_gram123_run0_eq

private def box30493_12_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram123_run0 0 0 3 5 (-77776333234385) false).map Grid.toRows)
private def box30493_12_gram123_left : Option (Grid 12) := box30493_12_gram123_leftRows.map Grid.ofRows
private theorem box30493_12_gram123_left_eq : splitChild? row30493Orientation.signs box30493_12_gram123_run0 0 0 3 5 (-77776333234385) false = box30493_12_gram123_left := by decide +kernel

private def box30493_12_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram123_run0 0 0 3 5 (-77776333234385) true).map Grid.toRows)
private def box30493_12_gram123_right : Option (Grid 12) := box30493_12_gram123_rightRows.map Grid.ofRows
private theorem box30493_12_gram123_right_eq : splitChild? row30493Orientation.signs box30493_12_gram123_run0 0 0 3 5 (-77776333234385) true = box30493_12_gram123_right := by decide +kernel

private def box30493_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram123_left.bind (run row30493Orientation.signs 9 0x712031202150549374538253715395325032))).map Grid.toRows)
private def box30493_12_gram124_run0 : Option (Grid 12) := box30493_12_gram124_run0Rows.map Grid.ofRows
private theorem box30493_12_gram124_run0_eq : (box30493_12_gram123_left.bind (run row30493Orientation.signs 9 0x712031202150549374538253715395325032)) = box30493_12_gram124_run0 := by decide +kernel

private theorem box30493_12_gram124_run : box30493_12_gram123_left.bind (run row30493Orientation.signs 9 0x712031202150549374538253715395325032) = box30493_12_gram124_run0 :=
  box30493_12_gram124_run0_eq

private def box30493_12_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram124_run0 0 0 2 3 (88155971285023) false).map Grid.toRows)
private def box30493_12_gram124_left : Option (Grid 12) := box30493_12_gram124_leftRows.map Grid.ofRows
private theorem box30493_12_gram124_left_eq : splitChild? row30493Orientation.signs box30493_12_gram124_run0 0 0 2 3 (88155971285023) false = box30493_12_gram124_left := by decide +kernel

private def box30493_12_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram124_run0 0 0 2 3 (88155971285023) true).map Grid.toRows)
private def box30493_12_gram124_right : Option (Grid 12) := box30493_12_gram124_rightRows.map Grid.ofRows
private theorem box30493_12_gram124_right_eq : splitChild? row30493Orientation.signs box30493_12_gram124_run0 0 0 2 3 (88155971285023) true = box30493_12_gram124_right := by decide +kernel

private def box30493_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram124_left.bind (run row30493Orientation.signs 32 0x8294425343925471423184bab4a8429774b5b453849243925471423184ba74b543927491b43154314231b175b194439242317450712031204210928691757493b95398534391547140514031b8602150712031207498b3759175b0759783807398639563875386538253215363526052753270325032))).map Grid.toRows)
private def box30493_12_gram125_run0 : Option (Grid 12) := box30493_12_gram125_run0Rows.map Grid.ofRows
private theorem box30493_12_gram125_run0_eq : (box30493_12_gram124_left.bind (run row30493Orientation.signs 32 0x8294425343925471423184bab4a8429774b5b453849243925471423184ba74b543927491b43154314231b175b194439242317450712031204210928691757493b95398534391547140514031b8602150712031207498b3759175b0759783807398639563875386538253215363526052753270325032)) = box30493_12_gram125_run0 := by decide +kernel

private def box30493_12_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram125_run0.bind (run row30493Orientation.signs 27 0x8294425343925471423184bab4a8429774b5b453849243925471423184ba74b543927491b43154314231b175b1944392423174507120))).map Grid.toRows)
private def box30493_12_gram125_run32 : Option (Grid 12) := box30493_12_gram125_run32Rows.map Grid.ofRows
private theorem box30493_12_gram125_run32_eq : (box30493_12_gram125_run0.bind (run row30493Orientation.signs 27 0x8294425343925471423184bab4a8429774b5b453849243925471423184ba74b543927491b43154314231b175b1944392423174507120)) = box30493_12_gram125_run32 := by decide +kernel

private theorem box30493_12_gram125_run : box30493_12_gram124_left.bind (run row30493Orientation.signs 59 0x8294425343925471423184bab4a8429774b5b453849243925471423184ba74b543927491b43154314231b175b194439242317450712031204210928691757493b95398534391547140514031b8602150712031207498b3759175b0759783807398639563875386538253215363526052753270325032) = box30493_12_gram125_run32 :=
  run_from_eq row30493Orientation.signs 32 27 0x8294425343925471423184bab4a8429774b5b453849243925471423184ba74b543927491b43154314231b175b194439242317450712031204210928691757493b95398534391547140514031b8602150712031207498b3759175b0759783807398639563875386538253215363526052753270325032 box30493_12_gram125_run0_eq (box30493_12_gram125_run32_eq)

def box30493_12_gram125 : Tree 12 := .close 59 0x8294425343925471423184bab4a8429774b5b453849243925471423184ba74b543927491b43154314231b175b194439242317450712031204210928691757493b95398534391547140514031b8602150712031207498b3759175b0759783807398639563875386538253215363526052753270325032
private theorem box30493_12_gram125_checked : box30493_12_gram125.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram124_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram125_run (by decide +kernel)

private def box30493_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram124_right.bind (run row30493Orientation.signs 32 0x329663959265958492849574425384929842547184ba429774b543954295b47542535471429774b57495547174b57491b4315431b860b560b375b1759175b0754391b56074507120312092869175b075b1947493b9539853439154714051b560215071207498b975b3759175b0759783807395638753865382532153635260529832953275327032503240313120))).map Grid.toRows)
private def box30493_12_gram126_run0 : Option (Grid 12) := box30493_12_gram126_run0Rows.map Grid.ofRows
private theorem box30493_12_gram126_run0_eq : (box30493_12_gram124_right.bind (run row30493Orientation.signs 32 0x329663959265958492849574425384929842547184ba429774b543954295b47542535471429774b57495547174b57491b4315431b860b560b375b1759175b0754391b56074507120312092869175b075b1947493b9539853439154714051b560215071207498b975b3759175b0759783807395638753865382532153635260529832953275327032503240313120)) = box30493_12_gram126_run0 := by decide +kernel

private def box30493_12_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram126_run0.bind (run row30493Orientation.signs 32 0x329663959265958492849574425384929842547184ba429774b543954295b47542535471429774b57495547174b57491b4315431b860b560b375b1759175b0754391b56074507120312092869175))).map Grid.toRows)
private def box30493_12_gram126_run32 : Option (Grid 12) := box30493_12_gram126_run32Rows.map Grid.ofRows
private theorem box30493_12_gram126_run32_eq : (box30493_12_gram126_run0.bind (run row30493Orientation.signs 32 0x329663959265958492849574425384929842547184ba429774b543954295b47542535471429774b57495547174b57491b4315431b860b560b375b1759175b0754391b56074507120312092869175)) = box30493_12_gram126_run32 := by decide +kernel

private def box30493_12_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram126_run32.bind (run row30493Orientation.signs 7 0x3296639592659584928495744253))).map Grid.toRows)
private def box30493_12_gram126_run64 : Option (Grid 12) := box30493_12_gram126_run64Rows.map Grid.ofRows
private theorem box30493_12_gram126_run64_eq : (box30493_12_gram126_run32.bind (run row30493Orientation.signs 7 0x3296639592659584928495744253)) = box30493_12_gram126_run64 := by decide +kernel

private theorem box30493_12_gram126_run : box30493_12_gram124_right.bind (run row30493Orientation.signs 71 0x329663959265958492849574425384929842547184ba429774b543954295b47542535471429774b57495547174b57491b4315431b860b560b375b1759175b0754391b56074507120312092869175b075b1947493b9539853439154714051b560215071207498b975b3759175b0759783807395638753865382532153635260529832953275327032503240313120) = box30493_12_gram126_run64 :=
  run_from_eq row30493Orientation.signs 32 39 0x329663959265958492849574425384929842547184ba429774b543954295b47542535471429774b57495547174b57491b4315431b860b560b375b1759175b0754391b56074507120312092869175b075b1947493b9539853439154714051b560215071207498b975b3759175b0759783807395638753865382532153635260529832953275327032503240313120 box30493_12_gram126_run0_eq (run_from_eq row30493Orientation.signs 32 7 0x329663959265958492849574425384929842547184ba429774b543954295b47542535471429774b57495547174b57491b4315431b860b560b375b1759175b0754391b56074507120312092869175 box30493_12_gram126_run32_eq (box30493_12_gram126_run64_eq))

def box30493_12_gram126 : Tree 12 := .close 71 0x329663959265958492849574425384929842547184ba429774b543954295b47542535471429774b57495547174b57491b4315431b860b560b375b1759175b0754391b56074507120312092869175b075b1947493b9539853439154714051b560215071207498b975b3759175b0759783807395638753865382532153635260529832953275327032503240313120
private theorem box30493_12_gram126_checked : box30493_12_gram126.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram124_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram126_run (by decide +kernel)

def box30493_12_gram124 : Tree 12 := .split 9 0x712031202150549374538253715395325032 2 3 (88155971285023) box30493_12_gram125 box30493_12_gram126
private theorem box30493_12_gram124_checked : box30493_12_gram124.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram123_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram124_run box30493_12_gram124_left_eq box30493_12_gram124_right_eq box30493_12_gram125_checked box30493_12_gram126_checked

private def box30493_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram123_right.bind (run row30493Orientation.signs 17 0x21535481816081207120312084922150807387538653745382534253635260525032))).map Grid.toRows)
private def box30493_12_gram127_run0 : Option (Grid 12) := box30493_12_gram127_run0Rows.map Grid.ofRows
private theorem box30493_12_gram127_run0_eq : (box30493_12_gram123_right.bind (run row30493Orientation.signs 17 0x21535481816081207120312084922150807387538653745382534253635260525032)) = box30493_12_gram127_run0 := by decide +kernel

private theorem box30493_12_gram127_run : box30493_12_gram123_right.bind (run row30493Orientation.signs 17 0x21535481816081207120312084922150807387538653745382534253635260525032) = box30493_12_gram127_run0 :=
  box30493_12_gram127_run0_eq

private def box30493_12_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram127_run0 0 0 2 3 (88155971285023) false).map Grid.toRows)
private def box30493_12_gram127_left : Option (Grid 12) := box30493_12_gram127_leftRows.map Grid.ofRows
private theorem box30493_12_gram127_left_eq : splitChild? row30493Orientation.signs box30493_12_gram127_run0 0 0 2 3 (88155971285023) false = box30493_12_gram127_left := by decide +kernel

private def box30493_12_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram127_run0 0 0 2 3 (88155971285023) true).map Grid.toRows)
private def box30493_12_gram127_right : Option (Grid 12) := box30493_12_gram127_rightRows.map Grid.ofRows
private theorem box30493_12_gram127_right_eq : splitChild? row30493Orientation.signs box30493_12_gram127_run0 0 0 2 3 (88155971285023) true = box30493_12_gram127_right := by decide +kernel

private def box30493_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram127_left.bind (run row30493Orientation.signs 32 0x4298429792b674b54295b9759574b95497837453b253849243929842b5715471423184ba429774b571b5b194b453439254714231b86074b5b453439274915431423174507120312092b6b37591757493b563b953b853985343924391428154714051816071602150812071204210749892b6b975b37591756175b0759783807398639563b263875386537653825321536352605275327032503240313120))).map Grid.toRows)
private def box30493_12_gram128_run0 : Option (Grid 12) := box30493_12_gram128_run0Rows.map Grid.ofRows
private theorem box30493_12_gram128_run0_eq : (box30493_12_gram127_left.bind (run row30493Orientation.signs 32 0x4298429792b674b54295b9759574b95497837453b253849243929842b5715471423184ba429774b571b5b194b453439254714231b86074b5b453439274915431423174507120312092b6b37591757493b563b953b853985343924391428154714051816071602150812071204210749892b6b975b37591756175b0759783807398639563b263875386537653825321536352605275327032503240313120)) = box30493_12_gram128_run0 := by decide +kernel

private def box30493_12_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram128_run0.bind (run row30493Orientation.signs 32 0x4298429792b674b54295b9759574b95497837453b253849243929842b5715471423184ba429774b571b5b194b453439254714231b86074b5b453439274915431423174507120312092b6b37591757493b563b953b8539853439243914281))).map Grid.toRows)
private def box30493_12_gram128_run32 : Option (Grid 12) := box30493_12_gram128_run32Rows.map Grid.ofRows
private theorem box30493_12_gram128_run32_eq : (box30493_12_gram128_run0.bind (run row30493Orientation.signs 32 0x4298429792b674b54295b9759574b95497837453b253849243929842b5715471423184ba429774b571b5b194b453439254714231b86074b5b453439274915431423174507120312092b6b37591757493b563b953b8539853439243914281)) = box30493_12_gram128_run32 := by decide +kernel

private def box30493_12_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram128_run32.bind (run row30493Orientation.signs 15 0x4298429792b674b54295b9759574b95497837453b253849243929842b571))).map Grid.toRows)
private def box30493_12_gram128_run64 : Option (Grid 12) := box30493_12_gram128_run64Rows.map Grid.ofRows
private theorem box30493_12_gram128_run64_eq : (box30493_12_gram128_run32.bind (run row30493Orientation.signs 15 0x4298429792b674b54295b9759574b95497837453b253849243929842b571)) = box30493_12_gram128_run64 := by decide +kernel

private theorem box30493_12_gram128_run : box30493_12_gram127_left.bind (run row30493Orientation.signs 79 0x4298429792b674b54295b9759574b95497837453b253849243929842b5715471423184ba429774b571b5b194b453439254714231b86074b5b453439274915431423174507120312092b6b37591757493b563b953b853985343924391428154714051816071602150812071204210749892b6b975b37591756175b0759783807398639563b263875386537653825321536352605275327032503240313120) = box30493_12_gram128_run64 :=
  run_from_eq row30493Orientation.signs 32 47 0x4298429792b674b54295b9759574b95497837453b253849243929842b5715471423184ba429774b571b5b194b453439254714231b86074b5b453439274915431423174507120312092b6b37591757493b563b953b853985343924391428154714051816071602150812071204210749892b6b975b37591756175b0759783807398639563b263875386537653825321536352605275327032503240313120 box30493_12_gram128_run0_eq (run_from_eq row30493Orientation.signs 32 15 0x4298429792b674b54295b9759574b95497837453b253849243929842b5715471423184ba429774b571b5b194b453439254714231b86074b5b453439274915431423174507120312092b6b37591757493b563b953b8539853439243914281 box30493_12_gram128_run32_eq (box30493_12_gram128_run64_eq))

def box30493_12_gram128 : Tree 12 := .close 79 0x4298429792b674b54295b9759574b95497837453b253849243929842b5715471423184ba429774b571b5b194b453439254714231b86074b5b453439274915431423174507120312092b6b37591757493b563b953b853985343924391428154714051816071602150812071204210749892b6b975b37591756175b0759783807398639563b263875386537653825321536352605275327032503240313120
private theorem box30493_12_gram128_checked : box30493_12_gram128.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram127_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram128_run (by decide +kernel)

private def box30493_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram127_right.bind (run row30493Orientation.signs 32 0x549795b674b5b975b5a4a5849574b9549783b4538492984254717451423184ba5497429774b54395b45343925471423174b5439274915471423174ba917574914391b4317450712031204210a7b89286b1759175b1947493b95398534391547140514031b8602150712031207498b3759175b0759783807395638753865382536352605298329532753270325032))).map Grid.toRows)
private def box30493_12_gram129_run0 : Option (Grid 12) := box30493_12_gram129_run0Rows.map Grid.ofRows
private theorem box30493_12_gram129_run0_eq : (box30493_12_gram127_right.bind (run row30493Orientation.signs 32 0x549795b674b5b975b5a4a5849574b9549783b4538492984254717451423184ba5497429774b54395b45343925471423174b5439274915471423174ba917574914391b4317450712031204210a7b89286b1759175b1947493b95398534391547140514031b8602150712031207498b3759175b0759783807395638753865382536352605298329532753270325032)) = box30493_12_gram129_run0 := by decide +kernel

private def box30493_12_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram129_run0.bind (run row30493Orientation.signs 32 0x549795b674b5b975b5a4a5849574b9549783b4538492984254717451423184ba5497429774b54395b45343925471423174b5439274915471423174ba917574914391b4317450712031204210a7b8))).map Grid.toRows)
private def box30493_12_gram129_run32 : Option (Grid 12) := box30493_12_gram129_run32Rows.map Grid.ofRows
private theorem box30493_12_gram129_run32_eq : (box30493_12_gram129_run0.bind (run row30493Orientation.signs 32 0x549795b674b5b975b5a4a5849574b9549783b4538492984254717451423184ba5497429774b54395b45343925471423174b5439274915471423174ba917574914391b4317450712031204210a7b8)) = box30493_12_gram129_run32 := by decide +kernel

private def box30493_12_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram129_run32.bind (run row30493Orientation.signs 7 0x549795b674b5b975b5a4a5849574))).map Grid.toRows)
private def box30493_12_gram129_run64 : Option (Grid 12) := box30493_12_gram129_run64Rows.map Grid.ofRows
private theorem box30493_12_gram129_run64_eq : (box30493_12_gram129_run32.bind (run row30493Orientation.signs 7 0x549795b674b5b975b5a4a5849574)) = box30493_12_gram129_run64 := by decide +kernel

private theorem box30493_12_gram129_run : box30493_12_gram127_right.bind (run row30493Orientation.signs 71 0x549795b674b5b975b5a4a5849574b9549783b4538492984254717451423184ba5497429774b54395b45343925471423174b5439274915471423174ba917574914391b4317450712031204210a7b89286b1759175b1947493b95398534391547140514031b8602150712031207498b3759175b0759783807395638753865382536352605298329532753270325032) = box30493_12_gram129_run64 :=
  run_from_eq row30493Orientation.signs 32 39 0x549795b674b5b975b5a4a5849574b9549783b4538492984254717451423184ba5497429774b54395b45343925471423174b5439274915471423174ba917574914391b4317450712031204210a7b89286b1759175b1947493b95398534391547140514031b8602150712031207498b3759175b0759783807395638753865382536352605298329532753270325032 box30493_12_gram129_run0_eq (run_from_eq row30493Orientation.signs 32 7 0x549795b674b5b975b5a4a5849574b9549783b4538492984254717451423184ba5497429774b54395b45343925471423174b5439274915471423174ba917574914391b4317450712031204210a7b8 box30493_12_gram129_run32_eq (box30493_12_gram129_run64_eq))

def box30493_12_gram129 : Tree 12 := .close 71 0x549795b674b5b975b5a4a5849574b9549783b4538492984254717451423184ba5497429774b54395b45343925471423174b5439274915471423174ba917574914391b4317450712031204210a7b89286b1759175b1947493b95398534391547140514031b8602150712031207498b3759175b0759783807395638753865382536352605298329532753270325032
private theorem box30493_12_gram129_checked : box30493_12_gram129.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram127_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram129_run (by decide +kernel)

def box30493_12_gram127 : Tree 12 := .split 17 0x21535481816081207120312084922150807387538653745382534253635260525032 2 3 (88155971285023) box30493_12_gram128 box30493_12_gram129
private theorem box30493_12_gram127_checked : box30493_12_gram127.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram123_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram127_run box30493_12_gram127_left_eq box30493_12_gram127_right_eq box30493_12_gram128_checked box30493_12_gram129_checked

def box30493_12_gram123 : Tree 12 := .split 2 0x98327032 3 5 (-77776333234385) box30493_12_gram124 box30493_12_gram127
private theorem box30493_12_gram123_checked : box30493_12_gram123.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram122_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram123_run box30493_12_gram123_left_eq box30493_12_gram123_right_eq box30493_12_gram124_checked box30493_12_gram127_checked

private def box30493_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram122_right.bind (run row30493Orientation.signs 5 0x54979832953275327032))).map Grid.toRows)
private def box30493_12_gram130_run0 : Option (Grid 12) := box30493_12_gram130_run0Rows.map Grid.ofRows
private theorem box30493_12_gram130_run0_eq : (box30493_12_gram122_right.bind (run row30493Orientation.signs 5 0x54979832953275327032)) = box30493_12_gram130_run0 := by decide +kernel

private theorem box30493_12_gram130_run : box30493_12_gram122_right.bind (run row30493Orientation.signs 5 0x54979832953275327032) = box30493_12_gram130_run0 :=
  box30493_12_gram130_run0_eq

private def box30493_12_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram130_run0 0 0 3 5 (-77776333234385) false).map Grid.toRows)
private def box30493_12_gram130_left : Option (Grid 12) := box30493_12_gram130_leftRows.map Grid.ofRows
private theorem box30493_12_gram130_left_eq : splitChild? row30493Orientation.signs box30493_12_gram130_run0 0 0 3 5 (-77776333234385) false = box30493_12_gram130_left := by decide +kernel

private def box30493_12_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram130_run0 0 0 3 5 (-77776333234385) true).map Grid.toRows)
private def box30493_12_gram130_right : Option (Grid 12) := box30493_12_gram130_rightRows.map Grid.ofRows
private theorem box30493_12_gram130_right_eq : splitChild? row30493Orientation.signs box30493_12_gram130_run0 0 0 3 5 (-77776333234385) true = box30493_12_gram130_right := by decide +kernel

private def box30493_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram130_left.bind (run row30493Orientation.signs 4 0x2153403131202153))).map Grid.toRows)
private def box30493_12_gram131_run0 : Option (Grid 12) := box30493_12_gram131_run0Rows.map Grid.ofRows
private theorem box30493_12_gram131_run0_eq : (box30493_12_gram130_left.bind (run row30493Orientation.signs 4 0x2153403131202153)) = box30493_12_gram131_run0 := by decide +kernel

private theorem box30493_12_gram131_run : box30493_12_gram130_left.bind (run row30493Orientation.signs 4 0x2153403131202153) = box30493_12_gram131_run0 :=
  box30493_12_gram131_run0_eq

private def box30493_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram131_run0 0 0 2 3 (97627942023571) false).map Grid.toRows)
private def box30493_12_gram131_left : Option (Grid 12) := box30493_12_gram131_leftRows.map Grid.ofRows
private theorem box30493_12_gram131_left_eq : splitChild? row30493Orientation.signs box30493_12_gram131_run0 0 0 2 3 (97627942023571) false = box30493_12_gram131_left := by decide +kernel

private def box30493_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram131_run0 0 0 2 3 (97627942023571) true).map Grid.toRows)
private def box30493_12_gram131_right : Option (Grid 12) := box30493_12_gram131_rightRows.map Grid.ofRows
private theorem box30493_12_gram131_right_eq : splitChild? row30493Orientation.signs box30493_12_gram131_run0 0 0 2 3 (97627942023571) true = box30493_12_gram131_right := by decide +kernel

private def box30493_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram131_left.bind (run row30493Orientation.signs 32 0x518081bab1a8b175b860b560a160a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075a061a6b3a1b3a0838173a0636153a68071203120a3b8b860b560b1602150b375b07580738753865363526052753270325032))).map Grid.toRows)
private def box30493_12_gram132_run0 : Option (Grid 12) := box30493_12_gram132_run0Rows.map Grid.ofRows
private theorem box30493_12_gram132_run0_eq : (box30493_12_gram131_left.bind (run row30493Orientation.signs 32 0x518081bab1a8b175b860b560a160a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075a061a6b3a1b3a0838173a0636153a68071203120a3b8b860b560b1602150b375b07580738753865363526052753270325032)) = box30493_12_gram132_run0 := by decide +kernel

private def box30493_12_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram132_run0.bind (run row30493Orientation.signs 10 0x518081bab1a8b175b860b560a160a0b8b0a8b075))).map Grid.toRows)
private def box30493_12_gram132_run32 : Option (Grid 12) := box30493_12_gram132_run32Rows.map Grid.ofRows
private theorem box30493_12_gram132_run32_eq : (box30493_12_gram132_run0.bind (run row30493Orientation.signs 10 0x518081bab1a8b175b860b560a160a0b8b0a8b075)) = box30493_12_gram132_run32 := by decide +kernel

private theorem box30493_12_gram132_run : box30493_12_gram131_left.bind (run row30493Orientation.signs 42 0x518081bab1a8b175b860b560a160a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075a061a6b3a1b3a0838173a0636153a68071203120a3b8b860b560b1602150b375b07580738753865363526052753270325032) = box30493_12_gram132_run32 :=
  run_from_eq row30493Orientation.signs 32 10 0x518081bab1a8b175b860b560a160a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075a061a6b3a1b3a0838173a0636153a68071203120a3b8b860b560b1602150b375b07580738753865363526052753270325032 box30493_12_gram132_run0_eq (box30493_12_gram132_run32_eq)

def box30493_12_gram132 : Tree 12 := .close 42 0x518081bab1a8b175b860b560a160a0b8b0a8b075a061a6b0b8a0b860b560a0b8b075a061a6b3a1b3a0838173a0636153a68071203120a3b8b860b560b1602150b375b07580738753865363526052753270325032
private theorem box30493_12_gram132_checked : box30493_12_gram132.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram131_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram132_run (by decide +kernel)

private def box30493_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram131_right.bind (run row30493Orientation.signs 32 0x518081bab175b1a4a1b38173b860b560b450a3b8b375b175b075b1a4a1b354314031b860b560b160b45071203120a3b8b375b07521534392438254714031b860b5607120312042105497b0757493978380738753865374538253425321534382635260529832753270325032403131204210))).map Grid.toRows)
private def box30493_12_gram133_run0 : Option (Grid 12) := box30493_12_gram133_run0Rows.map Grid.ofRows
private theorem box30493_12_gram133_run0_eq : (box30493_12_gram131_right.bind (run row30493Orientation.signs 32 0x518081bab175b1a4a1b38173b860b560b450a3b8b375b175b075b1a4a1b354314031b860b560b160b45071203120a3b8b375b07521534392438254714031b860b5607120312042105497b0757493978380738753865374538253425321534382635260529832753270325032403131204210)) = box30493_12_gram133_run0 := by decide +kernel

private def box30493_12_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram133_run0.bind (run row30493Orientation.signs 25 0x518081bab175b1a4a1b38173b860b560b450a3b8b375b175b075b1a4a1b354314031b860b560b160b45071203120a3b8b375))).map Grid.toRows)
private def box30493_12_gram133_run32 : Option (Grid 12) := box30493_12_gram133_run32Rows.map Grid.ofRows
private theorem box30493_12_gram133_run32_eq : (box30493_12_gram133_run0.bind (run row30493Orientation.signs 25 0x518081bab175b1a4a1b38173b860b560b450a3b8b375b175b075b1a4a1b354314031b860b560b160b45071203120a3b8b375)) = box30493_12_gram133_run32 := by decide +kernel

private theorem box30493_12_gram133_run : box30493_12_gram131_right.bind (run row30493Orientation.signs 57 0x518081bab175b1a4a1b38173b860b560b450a3b8b375b175b075b1a4a1b354314031b860b560b160b45071203120a3b8b375b07521534392438254714031b860b5607120312042105497b0757493978380738753865374538253425321534382635260529832753270325032403131204210) = box30493_12_gram133_run32 :=
  run_from_eq row30493Orientation.signs 32 25 0x518081bab175b1a4a1b38173b860b560b450a3b8b375b175b075b1a4a1b354314031b860b560b160b45071203120a3b8b375b07521534392438254714031b860b5607120312042105497b0757493978380738753865374538253425321534382635260529832753270325032403131204210 box30493_12_gram133_run0_eq (box30493_12_gram133_run32_eq)

def box30493_12_gram133 : Tree 12 := .close 57 0x518081bab175b1a4a1b38173b860b560b450a3b8b375b175b075b1a4a1b354314031b860b560b160b45071203120a3b8b375b07521534392438254714031b860b5607120312042105497b0757493978380738753865374538253425321534382635260529832753270325032403131204210
private theorem box30493_12_gram133_checked : box30493_12_gram133.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram131_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram133_run (by decide +kernel)

def box30493_12_gram131 : Tree 12 := .split 4 0x2153403131202153 2 3 (97627942023571) box30493_12_gram132 box30493_12_gram133
private theorem box30493_12_gram131_checked : box30493_12_gram131.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram130_left = true :=
  Tree.checkToFrom_split_eq box30493_12_gram131_run box30493_12_gram131_left_eq box30493_12_gram131_right_eq box30493_12_gram132_checked box30493_12_gram133_checked

private def box30493_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram130_right.bind (run row30493Orientation.signs 24 0xa1b374932153438231204210b1752153403171203120a3b8b85321533120b3759783875374538253b153715321537532))).map Grid.toRows)
private def box30493_12_gram134_run0 : Option (Grid 12) := box30493_12_gram134_run0Rows.map Grid.ofRows
private theorem box30493_12_gram134_run0_eq : (box30493_12_gram130_right.bind (run row30493Orientation.signs 24 0xa1b374932153438231204210b1752153403171203120a3b8b85321533120b3759783875374538253b153715321537532)) = box30493_12_gram134_run0 := by decide +kernel

private theorem box30493_12_gram134_run : box30493_12_gram130_right.bind (run row30493Orientation.signs 24 0xa1b374932153438231204210b1752153403171203120a3b8b85321533120b3759783875374538253b153715321537532) = box30493_12_gram134_run0 :=
  box30493_12_gram134_run0_eq

private def box30493_12_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram134_run0 0 0 2 3 (97627942023571) false).map Grid.toRows)
private def box30493_12_gram134_left : Option (Grid 12) := box30493_12_gram134_leftRows.map Grid.ofRows
private theorem box30493_12_gram134_left_eq : splitChild? row30493Orientation.signs box30493_12_gram134_run0 0 0 2 3 (97627942023571) false = box30493_12_gram134_left := by decide +kernel

private def box30493_12_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_12_gram134_run0 0 0 2 3 (97627942023571) true).map Grid.toRows)
private def box30493_12_gram134_right : Option (Grid 12) := box30493_12_gram134_rightRows.map Grid.ofRows
private theorem box30493_12_gram134_right_eq : splitChild? row30493Orientation.signs box30493_12_gram134_run0 0 0 2 3 (97627942023571) true = box30493_12_gram134_right := by decide +kernel

private def box30493_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram134_left.bind (run row30493Orientation.signs 32 0x54b7b59674b57495b975b5a4a5849574b9549783b453849298425471425184ba5497429774b574954395b475547174b57495547174b5b475749154717450712074baa7b8b496928691759853215354714051b8602150712031206410b975b375b0759783807398639563875386538253615321536352605275327032503240313120))).map Grid.toRows)
private def box30493_12_gram135_run0 : Option (Grid 12) := box30493_12_gram135_run0Rows.map Grid.ofRows
private theorem box30493_12_gram135_run0_eq : (box30493_12_gram134_left.bind (run row30493Orientation.signs 32 0x54b7b59674b57495b975b5a4a5849574b9549783b453849298425471425184ba5497429774b574954395b475547174b57495547174b5b475749154717450712074baa7b8b496928691759853215354714051b8602150712031206410b975b375b0759783807398639563875386538253615321536352605275327032503240313120)) = box30493_12_gram135_run0 := by decide +kernel

private def box30493_12_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram135_run0.bind (run row30493Orientation.signs 32 0x54b7b59674b57495b975b5a4a5849574b9549783b453849298425471425184ba5497429774b574954395b475547174b57495547174b5b475749154717450712074ba))).map Grid.toRows)
private def box30493_12_gram135_run32 : Option (Grid 12) := box30493_12_gram135_run32Rows.map Grid.ofRows
private theorem box30493_12_gram135_run32_eq : (box30493_12_gram135_run0.bind (run row30493Orientation.signs 32 0x54b7b59674b57495b975b5a4a5849574b9549783b453849298425471425184ba5497429774b574954395b475547174b57495547174b5b475749154717450712074ba)) = box30493_12_gram135_run32 := by decide +kernel

private def box30493_12_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram135_run32.bind (run row30493Orientation.signs 1 0x54b7))).map Grid.toRows)
private def box30493_12_gram135_run64 : Option (Grid 12) := box30493_12_gram135_run64Rows.map Grid.ofRows
private theorem box30493_12_gram135_run64_eq : (box30493_12_gram135_run32.bind (run row30493Orientation.signs 1 0x54b7)) = box30493_12_gram135_run64 := by decide +kernel

private theorem box30493_12_gram135_run : box30493_12_gram134_left.bind (run row30493Orientation.signs 65 0x54b7b59674b57495b975b5a4a5849574b9549783b453849298425471425184ba5497429774b574954395b475547174b57495547174b5b475749154717450712074baa7b8b496928691759853215354714051b8602150712031206410b975b375b0759783807398639563875386538253615321536352605275327032503240313120) = box30493_12_gram135_run64 :=
  run_from_eq row30493Orientation.signs 32 33 0x54b7b59674b57495b975b5a4a5849574b9549783b453849298425471425184ba5497429774b574954395b475547174b57495547174b5b475749154717450712074baa7b8b496928691759853215354714051b8602150712031206410b975b375b0759783807398639563875386538253615321536352605275327032503240313120 box30493_12_gram135_run0_eq (run_from_eq row30493Orientation.signs 32 1 0x54b7b59674b57495b975b5a4a5849574b9549783b453849298425471425184ba5497429774b574954395b475547174b57495547174b5b475749154717450712074ba box30493_12_gram135_run32_eq (box30493_12_gram135_run64_eq))

def box30493_12_gram135 : Tree 12 := .close 65 0x54b7b59674b57495b975b5a4a5849574b9549783b453849298425471425184ba5497429774b574954395b475547174b57495547174b5b475749154717450712074baa7b8b496928691759853215354714051b8602150712031206410b975b375b0759783807398639563875386538253615321536352605275327032503240313120
private theorem box30493_12_gram135_checked : box30493_12_gram135.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram134_left = true :=
  Tree.checkToFrom_close_eq box30493_12_gram135_run (by decide +kernel)

private def box30493_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram134_right.bind (run row30493Orientation.signs 32 0xb81081bab1a8a1866185b175b075a6b086b0b8a0b860b560712081bab0a8b1a4a1b32153a061b431a6b0a0b8b175b075b1a4a1b3a0b3815361534392a061a041b860b5608120712031204210a3b892b6b496a076b975b375b075a7b3a6b3a1b36153215340514031a6b0a680b280b860b56031206410a3b8b375b07597837683a08380739563b26386537653615321536352605298329532753270325032a04140313120))).map Grid.toRows)
private def box30493_12_gram136_run0 : Option (Grid 12) := box30493_12_gram136_run0Rows.map Grid.ofRows
private theorem box30493_12_gram136_run0_eq : (box30493_12_gram134_right.bind (run row30493Orientation.signs 32 0xb81081bab1a8a1866185b175b075a6b086b0b8a0b860b560712081bab0a8b1a4a1b32153a061b431a6b0a0b8b175b075b1a4a1b3a0b3815361534392a061a041b860b5608120712031204210a3b892b6b496a076b975b375b075a7b3a6b3a1b36153215340514031a6b0a680b280b860b56031206410a3b8b375b07597837683a08380739563b26386537653615321536352605298329532753270325032a04140313120)) = box30493_12_gram136_run0 := by decide +kernel

private def box30493_12_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram136_run0.bind (run row30493Orientation.signs 32 0xb81081bab1a8a1866185b175b075a6b086b0b8a0b860b560712081bab0a8b1a4a1b32153a061b431a6b0a0b8b175b075b1a4a1b3a0b3815361534392a061a041b860b5608120712031204210a3b892b6b496a076b975b375b075a7b3a6b3a1b361532153))).map Grid.toRows)
private def box30493_12_gram136_run32 : Option (Grid 12) := box30493_12_gram136_run32Rows.map Grid.ofRows
private theorem box30493_12_gram136_run32_eq : (box30493_12_gram136_run0.bind (run row30493Orientation.signs 32 0xb81081bab1a8a1866185b175b075a6b086b0b8a0b860b560712081bab0a8b1a4a1b32153a061b431a6b0a0b8b175b075b1a4a1b3a0b3815361534392a061a041b860b5608120712031204210a3b892b6b496a076b975b375b075a7b3a6b3a1b361532153)) = box30493_12_gram136_run32 := by decide +kernel

private def box30493_12_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram136_run32.bind (run row30493Orientation.signs 18 0xb81081bab1a8a1866185b175b075a6b086b0b8a0b860b560712081bab0a8b1a4a1b32153))).map Grid.toRows)
private def box30493_12_gram136_run64 : Option (Grid 12) := box30493_12_gram136_run64Rows.map Grid.ofRows
private theorem box30493_12_gram136_run64_eq : (box30493_12_gram136_run32.bind (run row30493Orientation.signs 18 0xb81081bab1a8a1866185b175b075a6b086b0b8a0b860b560712081bab0a8b1a4a1b32153)) = box30493_12_gram136_run64 := by decide +kernel

private theorem box30493_12_gram136_run : box30493_12_gram134_right.bind (run row30493Orientation.signs 82 0xb81081bab1a8a1866185b175b075a6b086b0b8a0b860b560712081bab0a8b1a4a1b32153a061b431a6b0a0b8b175b075b1a4a1b3a0b3815361534392a061a041b860b5608120712031204210a3b892b6b496a076b975b375b075a7b3a6b3a1b36153215340514031a6b0a680b280b860b56031206410a3b8b375b07597837683a08380739563b26386537653615321536352605298329532753270325032a04140313120) = box30493_12_gram136_run64 :=
  run_from_eq row30493Orientation.signs 32 50 0xb81081bab1a8a1866185b175b075a6b086b0b8a0b860b560712081bab0a8b1a4a1b32153a061b431a6b0a0b8b175b075b1a4a1b3a0b3815361534392a061a041b860b5608120712031204210a3b892b6b496a076b975b375b075a7b3a6b3a1b36153215340514031a6b0a680b280b860b56031206410a3b8b375b07597837683a08380739563b26386537653615321536352605298329532753270325032a04140313120 box30493_12_gram136_run0_eq (run_from_eq row30493Orientation.signs 32 18 0xb81081bab1a8a1866185b175b075a6b086b0b8a0b860b560712081bab0a8b1a4a1b32153a061b431a6b0a0b8b175b075b1a4a1b3a0b3815361534392a061a041b860b5608120712031204210a3b892b6b496a076b975b375b075a7b3a6b3a1b361532153 box30493_12_gram136_run32_eq (box30493_12_gram136_run64_eq))

def box30493_12_gram136 : Tree 12 := .close 82 0xb81081bab1a8a1866185b175b075a6b086b0b8a0b860b560712081bab0a8b1a4a1b32153a061b431a6b0a0b8b175b075b1a4a1b3a0b3815361534392a061a041b860b5608120712031204210a3b892b6b496a076b975b375b075a7b3a6b3a1b36153215340514031a6b0a680b280b860b56031206410a3b8b375b07597837683a08380739563b26386537653615321536352605298329532753270325032a04140313120
private theorem box30493_12_gram136_checked : box30493_12_gram136.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram134_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram136_run (by decide +kernel)

def box30493_12_gram134 : Tree 12 := .split 24 0xa1b374932153438231204210b1752153403171203120a3b8b85321533120b3759783875374538253b153715321537532 2 3 (97627942023571) box30493_12_gram135 box30493_12_gram136
private theorem box30493_12_gram134_checked : box30493_12_gram134.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram130_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram134_run box30493_12_gram134_left_eq box30493_12_gram134_right_eq box30493_12_gram135_checked box30493_12_gram136_checked

def box30493_12_gram130 : Tree 12 := .split 5 0x54979832953275327032 3 5 (-77776333234385) box30493_12_gram131 box30493_12_gram134
private theorem box30493_12_gram130_checked : box30493_12_gram130.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram122_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram130_run box30493_12_gram130_left_eq box30493_12_gram130_right_eq box30493_12_gram131_checked box30493_12_gram134_checked

def box30493_12_gram122 : Tree 12 := .split 2 0x87208253 2 3 (92891956654297) box30493_12_gram123 box30493_12_gram130
theorem box30493_12_gram122_checked : box30493_12_gram122.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram106_right = true :=
  Tree.checkToFrom_split_eq box30493_12_gram122_run box30493_12_gram122_left_eq box30493_12_gram122_right_eq box30493_12_gram123_checked box30493_12_gram130_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
