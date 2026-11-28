module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box06.Bounds

/-! # Gram checks for row 30493 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram0_right.bind (run row30493Orientation.signs 5 0x21539832b36121303120))).map Grid.toRows)
private def box30493_6_gram126_run0 : Option (Grid 12) := box30493_6_gram126_run0Rows.map Grid.ofRows
private theorem box30493_6_gram126_run0_eq : (box30493_6_gram0_right.bind (run row30493Orientation.signs 5 0x21539832b36121303120)) = box30493_6_gram126_run0 := by decide +kernel

private theorem box30493_6_gram126_run : box30493_6_gram0_right.bind (run row30493Orientation.signs 5 0x21539832b36121303120) = box30493_6_gram126_run0 :=
  box30493_6_gram126_run0_eq

private def box30493_6_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram126_run0 0 0 3 5 (-81550258884182) false).map Grid.toRows)
private def box30493_6_gram126_left : Option (Grid 12) := box30493_6_gram126_leftRows.map Grid.ofRows
private theorem box30493_6_gram126_left_eq : splitChild? row30493Orientation.signs box30493_6_gram126_run0 0 0 3 5 (-81550258884182) false = box30493_6_gram126_left := by decide +kernel

private def box30493_6_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram126_run0 0 0 3 5 (-81550258884182) true).map Grid.toRows)
private def box30493_6_gram126_right : Option (Grid 12) := box30493_6_gram126_rightRows.map Grid.ofRows
private theorem box30493_6_gram126_right_eq : splitChild? row30493Orientation.signs box30493_6_gram126_run0 0 0 3 5 (-81550258884182) true = box30493_6_gram126_right := by decide +kernel

private def box30493_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram126_left.bind (run row30493Orientation.signs 32 0xb371b36161b0b160712071b670b5b075b1a4a1b360725072756263527032503276b1b371b361b061a34171203120b475b1a4b054a1b3b0635471a3417631745074b5b475b375b1753265b1a4a154715343926072756253626352703250325471763192314231745071203120549774b5b475326571537492439275625362635291327032503297317631543142314031745074303120431054963265439253626352b360712031206410b075b072536263526152605291327032503232514231403153215021312032652153536263529532))).map Grid.toRows)
private def box30493_6_gram127_run0 : Option (Grid 12) := box30493_6_gram127_run0Rows.map Grid.ofRows
private theorem box30493_6_gram127_run0_eq : (box30493_6_gram126_left.bind (run row30493Orientation.signs 32 0xb371b36161b0b160712071b670b5b075b1a4a1b360725072756263527032503276b1b371b361b061a34171203120b475b1a4b054a1b3b0635471a3417631745074b5b475b375b1753265b1a4a154715343926072756253626352703250325471763192314231745071203120549774b5b475326571537492439275625362635291327032503297317631543142314031745074303120431054963265439253626352b360712031206410b075b072536263526152605291327032503232514231403153215021312032652153536263529532)) = box30493_6_gram127_run0 := by decide +kernel

private def box30493_6_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram127_run0.bind (run row30493Orientation.signs 32 0xb371b36161b0b160712071b670b5b075b1a4a1b360725072756263527032503276b1b371b361b061a34171203120b475b1a4b054a1b3b0635471a3417631745074b5b475b375b1753265b1a4a154715343926072756253626352703250325471763192314231745071203120549774b5b4753265715374924392756253626352913270325032973176315431423140317450))).map Grid.toRows)
private def box30493_6_gram127_run32 : Option (Grid 12) := box30493_6_gram127_run32Rows.map Grid.ofRows
private theorem box30493_6_gram127_run32_eq : (box30493_6_gram127_run0.bind (run row30493Orientation.signs 32 0xb371b36161b0b160712071b670b5b075b1a4a1b360725072756263527032503276b1b371b361b061a34171203120b475b1a4b054a1b3b0635471a3417631745074b5b475b375b1753265b1a4a154715343926072756253626352703250325471763192314231745071203120549774b5b4753265715374924392756253626352913270325032973176315431423140317450)) = box30493_6_gram127_run32 := by decide +kernel

private def box30493_6_gram127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram127_run32.bind (run row30493Orientation.signs 32 0xb371b36161b0b160712071b670b5b075b1a4a1b360725072756263527032503276b1b371b361b061a34171203120b475b1a4b054a1b3b0635471a3417631745074b5b475b375b1753265b1a4a15471534392))).map Grid.toRows)
private def box30493_6_gram127_run64 : Option (Grid 12) := box30493_6_gram127_run64Rows.map Grid.ofRows
private theorem box30493_6_gram127_run64_eq : (box30493_6_gram127_run32.bind (run row30493Orientation.signs 32 0xb371b36161b0b160712071b670b5b075b1a4a1b360725072756263527032503276b1b371b361b061a34171203120b475b1a4b054a1b3b0635471a3417631745074b5b475b375b1753265b1a4a15471534392)) = box30493_6_gram127_run64 := by decide +kernel

private def box30493_6_gram127_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram127_run64.bind (run row30493Orientation.signs 9 0xb371b36161b0b160712071b670b5b075b1a4))).map Grid.toRows)
private def box30493_6_gram127_run96 : Option (Grid 12) := box30493_6_gram127_run96Rows.map Grid.ofRows
private theorem box30493_6_gram127_run96_eq : (box30493_6_gram127_run64.bind (run row30493Orientation.signs 9 0xb371b36161b0b160712071b670b5b075b1a4)) = box30493_6_gram127_run96 := by decide +kernel

private theorem box30493_6_gram127_run : box30493_6_gram126_left.bind (run row30493Orientation.signs 105 0xb371b36161b0b160712071b670b5b075b1a4a1b360725072756263527032503276b1b371b361b061a34171203120b475b1a4b054a1b3b0635471a3417631745074b5b475b375b1753265b1a4a154715343926072756253626352703250325471763192314231745071203120549774b5b475326571537492439275625362635291327032503297317631543142314031745074303120431054963265439253626352b360712031206410b075b072536263526152605291327032503232514231403153215021312032652153536263529532) = box30493_6_gram127_run96 :=
  run_from_eq row30493Orientation.signs 32 73 0xb371b36161b0b160712071b670b5b075b1a4a1b360725072756263527032503276b1b371b361b061a34171203120b475b1a4b054a1b3b0635471a3417631745074b5b475b375b1753265b1a4a154715343926072756253626352703250325471763192314231745071203120549774b5b475326571537492439275625362635291327032503297317631543142314031745074303120431054963265439253626352b360712031206410b075b072536263526152605291327032503232514231403153215021312032652153536263529532 box30493_6_gram127_run0_eq (run_from_eq row30493Orientation.signs 32 41 0xb371b36161b0b160712071b670b5b075b1a4a1b360725072756263527032503276b1b371b361b061a34171203120b475b1a4b054a1b3b0635471a3417631745074b5b475b375b1753265b1a4a154715343926072756253626352703250325471763192314231745071203120549774b5b4753265715374924392756253626352913270325032973176315431423140317450 box30493_6_gram127_run32_eq (run_from_eq row30493Orientation.signs 32 9 0xb371b36161b0b160712071b670b5b075b1a4a1b360725072756263527032503276b1b371b361b061a34171203120b475b1a4b054a1b3b0635471a3417631745074b5b475b375b1753265b1a4a15471534392 box30493_6_gram127_run64_eq (box30493_6_gram127_run96_eq)))

def box30493_6_gram127 : Tree 12 := .close 105 0xb371b36161b0b160712071b670b5b075b1a4a1b360725072756263527032503276b1b371b361b061a34171203120b475b1a4b054a1b3b0635471a3417631745074b5b475b375b1753265b1a4a154715343926072756253626352703250325471763192314231745071203120549774b5b475326571537492439275625362635291327032503297317631543142314031745074303120431054963265439253626352b360712031206410b075b072536263526152605291327032503232514231403153215021312032652153536263529532
private theorem box30493_6_gram127_checked : box30493_6_gram127.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram126_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram127_run (by decide +kernel)

private def box30493_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram126_right.bind (run row30493Orientation.signs 1 0x3265))).map Grid.toRows)
private def box30493_6_gram128_run0 : Option (Grid 12) := box30493_6_gram128_run0Rows.map Grid.ofRows
private theorem box30493_6_gram128_run0_eq : (box30493_6_gram126_right.bind (run row30493Orientation.signs 1 0x3265)) = box30493_6_gram128_run0 := by decide +kernel

private theorem box30493_6_gram128_run : box30493_6_gram126_right.bind (run row30493Orientation.signs 1 0x3265) = box30493_6_gram128_run0 :=
  box30493_6_gram128_run0_eq

private def box30493_6_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram128_run0 0 0 2 3 (144996357176364) false).map Grid.toRows)
private def box30493_6_gram128_left : Option (Grid 12) := box30493_6_gram128_leftRows.map Grid.ofRows
private theorem box30493_6_gram128_left_eq : splitChild? row30493Orientation.signs box30493_6_gram128_run0 0 0 2 3 (144996357176364) false = box30493_6_gram128_left := by decide +kernel

private def box30493_6_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram128_run0 0 0 2 3 (144996357176364) true).map Grid.toRows)
private def box30493_6_gram128_right : Option (Grid 12) := box30493_6_gram128_rightRows.map Grid.ofRows
private theorem box30493_6_gram128_right_eq : splitChild? row30493Orientation.signs box30493_6_gram128_run0 0 0 2 3 (144996357176364) true = box30493_6_gram128_right := by decide +kernel

private def box30493_6_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram128_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_6_gram129_run0 : Option (Grid 12) := box30493_6_gram129_run0Rows.map Grid.ofRows
private theorem box30493_6_gram129_run0_eq : (box30493_6_gram128_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_6_gram129_run0 := by decide +kernel

private theorem box30493_6_gram129_run : box30493_6_gram128_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_6_gram129_run0 :=
  box30493_6_gram129_run0_eq

private def box30493_6_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram129_run0 0 0 3 5 (-50807183485080) false).map Grid.toRows)
private def box30493_6_gram129_left : Option (Grid 12) := box30493_6_gram129_leftRows.map Grid.ofRows
private theorem box30493_6_gram129_left_eq : splitChild? row30493Orientation.signs box30493_6_gram129_run0 0 0 3 5 (-50807183485080) false = box30493_6_gram129_left := by decide +kernel

private def box30493_6_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram129_run0 0 0 3 5 (-50807183485080) true).map Grid.toRows)
private def box30493_6_gram129_right : Option (Grid 12) := box30493_6_gram129_rightRows.map Grid.ofRows
private theorem box30493_6_gram129_right_eq : splitChild? row30493Orientation.signs box30493_6_gram129_run0 0 0 3 5 (-50807183485080) true = box30493_6_gram129_right := by decide +kernel

private def box30493_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram129_left.bind (run row30493Orientation.signs 6 0x431040313120b37571532153))).map Grid.toRows)
private def box30493_6_gram130_run0 : Option (Grid 12) := box30493_6_gram130_run0Rows.map Grid.ofRows
private theorem box30493_6_gram130_run0_eq : (box30493_6_gram129_left.bind (run row30493Orientation.signs 6 0x431040313120b37571532153)) = box30493_6_gram130_run0 := by decide +kernel

private theorem box30493_6_gram130_run : box30493_6_gram129_left.bind (run row30493Orientation.signs 6 0x431040313120b37571532153) = box30493_6_gram130_run0 :=
  box30493_6_gram130_run0_eq

private def box30493_6_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram130_run0 0 0 2 3 (129107689231437) false).map Grid.toRows)
private def box30493_6_gram130_left : Option (Grid 12) := box30493_6_gram130_leftRows.map Grid.ofRows
private theorem box30493_6_gram130_left_eq : splitChild? row30493Orientation.signs box30493_6_gram130_run0 0 0 2 3 (129107689231437) false = box30493_6_gram130_left := by decide +kernel

private def box30493_6_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram130_run0 0 0 2 3 (129107689231437) true).map Grid.toRows)
private def box30493_6_gram130_right : Option (Grid 12) := box30493_6_gram130_rightRows.map Grid.ofRows
private theorem box30493_6_gram130_right_eq : splitChild? row30493Orientation.signs box30493_6_gram130_run0 0 0 2 3 (129107689231437) true = box30493_6_gram130_right := by decide +kernel

private def box30493_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram130_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_6_gram131_run0 : Option (Grid 12) := box30493_6_gram131_run0Rows.map Grid.ofRows
private theorem box30493_6_gram131_run0_eq : (box30493_6_gram130_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_6_gram131_run0 := by decide +kernel

private theorem box30493_6_gram131_run : box30493_6_gram130_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_6_gram131_run0 :=
  box30493_6_gram131_run0_eq

private def box30493_6_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram131_run0 0 0 3 5 (-66178721184631) false).map Grid.toRows)
private def box30493_6_gram131_left : Option (Grid 12) := box30493_6_gram131_leftRows.map Grid.ofRows
private theorem box30493_6_gram131_left_eq : splitChild? row30493Orientation.signs box30493_6_gram131_run0 0 0 3 5 (-66178721184631) false = box30493_6_gram131_left := by decide +kernel

private def box30493_6_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram131_run0 0 0 3 5 (-66178721184631) true).map Grid.toRows)
private def box30493_6_gram131_right : Option (Grid 12) := box30493_6_gram131_rightRows.map Grid.ofRows
private theorem box30493_6_gram131_right_eq : splitChild? row30493Orientation.signs box30493_6_gram131_run0 0 0 3 5 (-66178721184631) true = box30493_6_gram131_right := by decide +kernel

private def box30493_6_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram131_left.bind (run row30493Orientation.signs 17 0x54319853548195717631431081536153849271203120421081638653715321536352))).map Grid.toRows)
private def box30493_6_gram132_run0 : Option (Grid 12) := box30493_6_gram132_run0Rows.map Grid.ofRows
private theorem box30493_6_gram132_run0_eq : (box30493_6_gram131_left.bind (run row30493Orientation.signs 17 0x54319853548195717631431081536153849271203120421081638653715321536352)) = box30493_6_gram132_run0 := by decide +kernel

private theorem box30493_6_gram132_run : box30493_6_gram131_left.bind (run row30493Orientation.signs 17 0x54319853548195717631431081536153849271203120421081638653715321536352) = box30493_6_gram132_run0 :=
  box30493_6_gram132_run0_eq

private def box30493_6_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram132_run0 0 0 2 3 (121163355258973) false).map Grid.toRows)
private def box30493_6_gram132_left : Option (Grid 12) := box30493_6_gram132_leftRows.map Grid.ofRows
private theorem box30493_6_gram132_left_eq : splitChild? row30493Orientation.signs box30493_6_gram132_run0 0 0 2 3 (121163355258973) false = box30493_6_gram132_left := by decide +kernel

private def box30493_6_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram132_run0 0 0 2 3 (121163355258973) true).map Grid.toRows)
private def box30493_6_gram132_right : Option (Grid 12) := box30493_6_gram132_rightRows.map Grid.ofRows
private theorem box30493_6_gram132_right_eq : splitChild? row30493Orientation.signs box30493_6_gram132_run0 0 0 2 3 (121163355258973) true = box30493_6_gram132_right := by decide +kernel

private def box30493_6_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram132_left.bind (run row30493Orientation.signs 18 0x84bab4757450b8535032b375507375627632749397838753749287626352763270324231))).map Grid.toRows)
private def box30493_6_gram133_run0 : Option (Grid 12) := box30493_6_gram133_run0Rows.map Grid.ofRows
private theorem box30493_6_gram133_run0_eq : (box30493_6_gram132_left.bind (run row30493Orientation.signs 18 0x84bab4757450b8535032b375507375627632749397838753749287626352763270324231)) = box30493_6_gram133_run0 := by decide +kernel

private theorem box30493_6_gram133_run : box30493_6_gram132_left.bind (run row30493Orientation.signs 18 0x84bab4757450b8535032b375507375627632749397838753749287626352763270324231) = box30493_6_gram133_run0 :=
  box30493_6_gram133_run0_eq

private def box30493_6_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram133_run0 0 0 3 5 (-73864490034407) false).map Grid.toRows)
private def box30493_6_gram133_left : Option (Grid 12) := box30493_6_gram133_leftRows.map Grid.ofRows
private theorem box30493_6_gram133_left_eq : splitChild? row30493Orientation.signs box30493_6_gram133_run0 0 0 3 5 (-73864490034407) false = box30493_6_gram133_left := by decide +kernel

private def box30493_6_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram133_run0 0 0 3 5 (-73864490034407) true).map Grid.toRows)
private def box30493_6_gram133_right : Option (Grid 12) := box30493_6_gram133_rightRows.map Grid.ofRows
private theorem box30493_6_gram133_right_eq : splitChild? row30493Orientation.signs box30493_6_gram133_run0 0 0 3 5 (-73864490034407) true = box30493_6_gram133_right := by decide +kernel

private def box30493_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram133_left.bind (run row30493Orientation.signs 27 0xb163615363b1b37171b6b1a4a1b3b16361537632b4807120312084baa3b8b375b075b1a4a1848073b853875381532153635275325032))).map Grid.toRows)
private def box30493_6_gram134_run0 : Option (Grid 12) := box30493_6_gram134_run0Rows.map Grid.ofRows
private theorem box30493_6_gram134_run0_eq : (box30493_6_gram133_left.bind (run row30493Orientation.signs 27 0xb163615363b1b37171b6b1a4a1b3b16361537632b4807120312084baa3b8b375b075b1a4a1848073b853875381532153635275325032)) = box30493_6_gram134_run0 := by decide +kernel

private theorem box30493_6_gram134_run : box30493_6_gram133_left.bind (run row30493Orientation.signs 27 0xb163615363b1b37171b6b1a4a1b3b16361537632b4807120312084baa3b8b375b075b1a4a1848073b853875381532153635275325032) = box30493_6_gram134_run0 :=
  box30493_6_gram134_run0_eq

def box30493_6_gram134 : Tree 12 := .close 27 0xb163615363b1b37171b6b1a4a1b3b16361537632b4807120312084baa3b8b375b075b1a4a1848073b853875381532153635275325032
private theorem box30493_6_gram134_checked : box30493_6_gram134.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram133_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram134_run (by decide +kernel)

private def box30493_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram133_right.bind (run row30493Orientation.signs 30 0x821081baa1b771b5b1a4a1b3a783b563b163b8536153a3b1b160b45071203120a3b840b5b375b075b1a4a18487538153615321536352605275325032))).map Grid.toRows)
private def box30493_6_gram135_run0 : Option (Grid 12) := box30493_6_gram135_run0Rows.map Grid.ofRows
private theorem box30493_6_gram135_run0_eq : (box30493_6_gram133_right.bind (run row30493Orientation.signs 30 0x821081baa1b771b5b1a4a1b3a783b563b163b8536153a3b1b160b45071203120a3b840b5b375b075b1a4a18487538153615321536352605275325032)) = box30493_6_gram135_run0 := by decide +kernel

private theorem box30493_6_gram135_run : box30493_6_gram133_right.bind (run row30493Orientation.signs 30 0x821081baa1b771b5b1a4a1b3a783b563b163b8536153a3b1b160b45071203120a3b840b5b375b075b1a4a18487538153615321536352605275325032) = box30493_6_gram135_run0 :=
  box30493_6_gram135_run0_eq

def box30493_6_gram135 : Tree 12 := .close 30 0x821081baa1b771b5b1a4a1b3a783b563b163b8536153a3b1b160b45071203120a3b840b5b375b075b1a4a18487538153615321536352605275325032
private theorem box30493_6_gram135_checked : box30493_6_gram135.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram133_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram135_run (by decide +kernel)

def box30493_6_gram133 : Tree 12 := .split 18 0x84bab4757450b8535032b375507375627632749397838753749287626352763270324231 3 5 (-73864490034407) box30493_6_gram134 box30493_6_gram135
private theorem box30493_6_gram133_checked : box30493_6_gram133.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram132_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram133_run box30493_6_gram133_left_eq box30493_6_gram133_right_eq box30493_6_gram134_checked box30493_6_gram135_checked

private def box30493_6_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram132_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b163b410a3b8b375b075b1a4a184b563b163b853815361538492756276324031b45031204210b375b0755063425321536072756263529832763270325032763121303120))).map Grid.toRows)
private def box30493_6_gram136_run0 : Option (Grid 12) := box30493_6_gram136_run0Rows.map Grid.ofRows
private theorem box30493_6_gram136_run0_eq : (box30493_6_gram132_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b163b410a3b8b375b075b1a4a184b563b163b853815361538492756276324031b45031204210b375b0755063425321536072756263529832763270325032763121303120)) = box30493_6_gram136_run0 := by decide +kernel

private def box30493_6_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram136_run0.bind (run row30493Orientation.signs 4 0xb1a4a1b3b163b410))).map Grid.toRows)
private def box30493_6_gram136_run32 : Option (Grid 12) := box30493_6_gram136_run32Rows.map Grid.ofRows
private theorem box30493_6_gram136_run32_eq : (box30493_6_gram136_run0.bind (run row30493Orientation.signs 4 0xb1a4a1b3b163b410)) = box30493_6_gram136_run32 := by decide +kernel

private theorem box30493_6_gram136_run : box30493_6_gram132_right.bind (run row30493Orientation.signs 36 0xb1a4a1b3b163b410a3b8b375b075b1a4a184b563b163b853815361538492756276324031b45031204210b375b0755063425321536072756263529832763270325032763121303120) = box30493_6_gram136_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0xb1a4a1b3b163b410a3b8b375b075b1a4a184b563b163b853815361538492756276324031b45031204210b375b0755063425321536072756263529832763270325032763121303120 box30493_6_gram136_run0_eq (box30493_6_gram136_run32_eq)

def box30493_6_gram136 : Tree 12 := .close 36 0xb1a4a1b3b163b410a3b8b375b075b1a4a184b563b163b853815361538492756276324031b45031204210b375b0755063425321536072756263529832763270325032763121303120
private theorem box30493_6_gram136_checked : box30493_6_gram136.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram132_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram136_run (by decide +kernel)

def box30493_6_gram132 : Tree 12 := .split 17 0x54319853548195717631431081536153849271203120421081638653715321536352 2 3 (121163355258973) box30493_6_gram133 box30493_6_gram136
private theorem box30493_6_gram132_checked : box30493_6_gram132.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram131_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram132_run box30493_6_gram132_left_eq box30493_6_gram132_right_eq box30493_6_gram133_checked box30493_6_gram136_checked

private def box30493_6_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram131_right.bind (run row30493Orientation.signs 9 0x81538160b8536052b3755073865363527532))).map Grid.toRows)
private def box30493_6_gram137_run0 : Option (Grid 12) := box30493_6_gram137_run0Rows.map Grid.ofRows
private theorem box30493_6_gram137_run0_eq : (box30493_6_gram131_right.bind (run row30493Orientation.signs 9 0x81538160b8536052b3755073865363527532)) = box30493_6_gram137_run0 := by decide +kernel

private theorem box30493_6_gram137_run : box30493_6_gram131_right.bind (run row30493Orientation.signs 9 0x81538160b8536052b3755073865363527532) = box30493_6_gram137_run0 :=
  box30493_6_gram137_run0_eq

private def box30493_6_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram137_run0 0 0 2 3 (121163355258973) false).map Grid.toRows)
private def box30493_6_gram137_left : Option (Grid 12) := box30493_6_gram137_leftRows.map Grid.ofRows
private theorem box30493_6_gram137_left_eq : splitChild? row30493Orientation.signs box30493_6_gram137_run0 0 0 2 3 (121163355258973) false = box30493_6_gram137_left := by decide +kernel

private def box30493_6_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram137_run0 0 0 2 3 (121163355258973) true).map Grid.toRows)
private def box30493_6_gram137_right : Option (Grid 12) := box30493_6_gram137_rightRows.map Grid.ofRows
private theorem box30493_6_gram137_right_eq : splitChild? row30493Orientation.signs box30493_6_gram137_run0 0 0 2 3 (121163355258973) true = box30493_6_gram137_right := by decide +kernel

private def box30493_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram137_left.bind (run row30493Orientation.signs 32 0x731031b671b5b3756175b1a4756276b17631b531b43171b5b1a4a1b3b453438254314210a185a5b38253b15343824051712054104210a3b8b37582658653615321536352753270325032))).map Grid.toRows)
private def box30493_6_gram138_run0 : Option (Grid 12) := box30493_6_gram138_run0Rows.map Grid.ofRows
private theorem box30493_6_gram138_run0_eq : (box30493_6_gram137_left.bind (run row30493Orientation.signs 32 0x731031b671b5b3756175b1a4756276b17631b531b43171b5b1a4a1b3b453438254314210a185a5b38253b15343824051712054104210a3b8b37582658653615321536352753270325032)) = box30493_6_gram138_run0 := by decide +kernel

private def box30493_6_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram138_run0.bind (run row30493Orientation.signs 5 0x731031b671b5b3756175))).map Grid.toRows)
private def box30493_6_gram138_run32 : Option (Grid 12) := box30493_6_gram138_run32Rows.map Grid.ofRows
private theorem box30493_6_gram138_run32_eq : (box30493_6_gram138_run0.bind (run row30493Orientation.signs 5 0x731031b671b5b3756175)) = box30493_6_gram138_run32 := by decide +kernel

private theorem box30493_6_gram138_run : box30493_6_gram137_left.bind (run row30493Orientation.signs 37 0x731031b671b5b3756175b1a4756276b17631b531b43171b5b1a4a1b3b453438254314210a185a5b38253b15343824051712054104210a3b8b37582658653615321536352753270325032) = box30493_6_gram138_run32 :=
  run_from_eq row30493Orientation.signs 32 5 0x731031b671b5b3756175b1a4756276b17631b531b43171b5b1a4a1b3b453438254314210a185a5b38253b15343824051712054104210a3b8b37582658653615321536352753270325032 box30493_6_gram138_run0_eq (box30493_6_gram138_run32_eq)

def box30493_6_gram138 : Tree 12 := .close 37 0x731031b671b5b3756175b1a4756276b17631b531b43171b5b1a4a1b3b453438254314210a185a5b38253b15343824051712054104210a3b8b37582658653615321536352753270325032
private theorem box30493_6_gram138_checked : box30493_6_gram138.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram137_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram138_run (by decide +kernel)

private def box30493_6_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram137_right.bind (run row30493Orientation.signs 32 0x76b1761071b5b1a4a1b3b43171204310a3b8b1a4a184b163b45381536153215384924382605254313120541043104210b37582658653425321536352983275327032503240313120))).map Grid.toRows)
private def box30493_6_gram139_run0 : Option (Grid 12) := box30493_6_gram139_run0Rows.map Grid.ofRows
private theorem box30493_6_gram139_run0_eq : (box30493_6_gram137_right.bind (run row30493Orientation.signs 32 0x76b1761071b5b1a4a1b3b43171204310a3b8b1a4a184b163b45381536153215384924382605254313120541043104210b37582658653425321536352983275327032503240313120)) = box30493_6_gram139_run0 := by decide +kernel

private def box30493_6_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram139_run0.bind (run row30493Orientation.signs 4 0x76b1761071b5b1a4))).map Grid.toRows)
private def box30493_6_gram139_run32 : Option (Grid 12) := box30493_6_gram139_run32Rows.map Grid.ofRows
private theorem box30493_6_gram139_run32_eq : (box30493_6_gram139_run0.bind (run row30493Orientation.signs 4 0x76b1761071b5b1a4)) = box30493_6_gram139_run32 := by decide +kernel

private theorem box30493_6_gram139_run : box30493_6_gram137_right.bind (run row30493Orientation.signs 36 0x76b1761071b5b1a4a1b3b43171204310a3b8b1a4a184b163b45381536153215384924382605254313120541043104210b37582658653425321536352983275327032503240313120) = box30493_6_gram139_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x76b1761071b5b1a4a1b3b43171204310a3b8b1a4a184b163b45381536153215384924382605254313120541043104210b37582658653425321536352983275327032503240313120 box30493_6_gram139_run0_eq (box30493_6_gram139_run32_eq)

def box30493_6_gram139 : Tree 12 := .close 36 0x76b1761071b5b1a4a1b3b43171204310a3b8b1a4a184b163b45381536153215384924382605254313120541043104210b37582658653425321536352983275327032503240313120
private theorem box30493_6_gram139_checked : box30493_6_gram139.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram137_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram139_run (by decide +kernel)

def box30493_6_gram137 : Tree 12 := .split 9 0x81538160b8536052b3755073865363527532 2 3 (121163355258973) box30493_6_gram138 box30493_6_gram139
private theorem box30493_6_gram137_checked : box30493_6_gram137.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram131_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram137_run box30493_6_gram137_left_eq box30493_6_gram137_right_eq box30493_6_gram138_checked box30493_6_gram139_checked

def box30493_6_gram131 : Tree 12 := .split 1 0x7032 3 5 (-66178721184631) box30493_6_gram132 box30493_6_gram137
private theorem box30493_6_gram131_checked : box30493_6_gram131.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram130_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram131_run box30493_6_gram131_left_eq box30493_6_gram131_right_eq box30493_6_gram132_checked box30493_6_gram137_checked

private def box30493_6_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram130_right.bind (run row30493Orientation.signs 32 0x653263b1b37171b5b1a4a1b3b163a341b4314310b375b1a4a184b163b453815361538492439243827562763154314231712031204310421082655493816386536153215363529832863295327032403121303120))).map Grid.toRows)
private def box30493_6_gram140_run0 : Option (Grid 12) := box30493_6_gram140_run0Rows.map Grid.ofRows
private theorem box30493_6_gram140_run0_eq : (box30493_6_gram130_right.bind (run row30493Orientation.signs 32 0x653263b1b37171b5b1a4a1b3b163a341b4314310b375b1a4a184b163b453815361538492439243827562763154314231712031204310421082655493816386536153215363529832863295327032403121303120)) = box30493_6_gram140_run0 := by decide +kernel

private def box30493_6_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram140_run0.bind (run row30493Orientation.signs 10 0x653263b1b37171b5b1a4a1b3b163a341b4314310))).map Grid.toRows)
private def box30493_6_gram140_run32 : Option (Grid 12) := box30493_6_gram140_run32Rows.map Grid.ofRows
private theorem box30493_6_gram140_run32_eq : (box30493_6_gram140_run0.bind (run row30493Orientation.signs 10 0x653263b1b37171b5b1a4a1b3b163a341b4314310)) = box30493_6_gram140_run32 := by decide +kernel

private theorem box30493_6_gram140_run : box30493_6_gram130_right.bind (run row30493Orientation.signs 42 0x653263b1b37171b5b1a4a1b3b163a341b4314310b375b1a4a184b163b453815361538492439243827562763154314231712031204310421082655493816386536153215363529832863295327032403121303120) = box30493_6_gram140_run32 :=
  run_from_eq row30493Orientation.signs 32 10 0x653263b1b37171b5b1a4a1b3b163a341b4314310b375b1a4a184b163b453815361538492439243827562763154314231712031204310421082655493816386536153215363529832863295327032403121303120 box30493_6_gram140_run0_eq (box30493_6_gram140_run32_eq)

def box30493_6_gram140 : Tree 12 := .close 42 0x653263b1b37171b5b1a4a1b3b163a341b4314310b375b1a4a184b163b453815361538492439243827562763154314231712031204310421082655493816386536153215363529832863295327032403121303120
private theorem box30493_6_gram140_checked : box30493_6_gram140.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram130_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram140_run (by decide +kernel)

def box30493_6_gram130 : Tree 12 := .split 6 0x431040313120b37571532153 2 3 (129107689231437) box30493_6_gram131 box30493_6_gram140
private theorem box30493_6_gram130_checked : box30493_6_gram130.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram129_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram130_run box30493_6_gram130_left_eq box30493_6_gram130_right_eq box30493_6_gram131_checked box30493_6_gram140_checked

private def box30493_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram129_right.bind (run row30493Orientation.signs 1 0x5073))).map Grid.toRows)
private def box30493_6_gram141_run0 : Option (Grid 12) := box30493_6_gram141_run0Rows.map Grid.ofRows
private theorem box30493_6_gram141_run0_eq : (box30493_6_gram129_right.bind (run row30493Orientation.signs 1 0x5073)) = box30493_6_gram141_run0 := by decide +kernel

private theorem box30493_6_gram141_run : box30493_6_gram129_right.bind (run row30493Orientation.signs 1 0x5073) = box30493_6_gram141_run0 :=
  box30493_6_gram141_run0_eq

private def box30493_6_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram141_run0 0 0 2 3 (129107689231437) false).map Grid.toRows)
private def box30493_6_gram141_left : Option (Grid 12) := box30493_6_gram141_leftRows.map Grid.ofRows
private theorem box30493_6_gram141_left_eq : splitChild? row30493Orientation.signs box30493_6_gram141_run0 0 0 2 3 (129107689231437) false = box30493_6_gram141_left := by decide +kernel

private def box30493_6_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram141_run0 0 0 2 3 (129107689231437) true).map Grid.toRows)
private def box30493_6_gram141_right : Option (Grid 12) := box30493_6_gram141_rightRows.map Grid.ofRows
private theorem box30493_6_gram141_right_eq : splitChild? row30493Orientation.signs box30493_6_gram141_run0 0 0 2 3 (129107689231437) true = box30493_6_gram141_right := by decide +kernel

private def box30493_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram141_left.bind (run row30493Orientation.signs 11 0x40313120216060524051b375a0735073753270325032))).map Grid.toRows)
private def box30493_6_gram142_run0 : Option (Grid 12) := box30493_6_gram142_run0Rows.map Grid.ofRows
private theorem box30493_6_gram142_run0_eq : (box30493_6_gram141_left.bind (run row30493Orientation.signs 11 0x40313120216060524051b375a0735073753270325032)) = box30493_6_gram142_run0 := by decide +kernel

private theorem box30493_6_gram142_run : box30493_6_gram141_left.bind (run row30493Orientation.signs 11 0x40313120216060524051b375a0735073753270325032) = box30493_6_gram142_run0 :=
  box30493_6_gram142_run0_eq

private def box30493_6_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram142_run0 0 0 3 5 (-35435645785529) false).map Grid.toRows)
private def box30493_6_gram142_left : Option (Grid 12) := box30493_6_gram142_leftRows.map Grid.ofRows
private theorem box30493_6_gram142_left_eq : splitChild? row30493Orientation.signs box30493_6_gram142_run0 0 0 3 5 (-35435645785529) false = box30493_6_gram142_left := by decide +kernel

private def box30493_6_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram142_run0 0 0 3 5 (-35435645785529) true).map Grid.toRows)
private def box30493_6_gram142_right : Option (Grid 12) := box30493_6_gram142_rightRows.map Grid.ofRows
private theorem box30493_6_gram142_right_eq : splitChild? row30493Orientation.signs box30493_6_gram142_run0 0 0 3 5 (-35435645785529) true = box30493_6_gram142_right := by decide +kernel

private def box30493_6_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram142_left.bind (run row30493Orientation.signs 13 0x4210a7b387b340313120a3b8b3758265b8538653215363527532))).map Grid.toRows)
private def box30493_6_gram143_run0 : Option (Grid 12) := box30493_6_gram143_run0Rows.map Grid.ofRows
private theorem box30493_6_gram143_run0_eq : (box30493_6_gram142_left.bind (run row30493Orientation.signs 13 0x4210a7b387b340313120a3b8b3758265b8538653215363527532)) = box30493_6_gram143_run0 := by decide +kernel

private theorem box30493_6_gram143_run : box30493_6_gram142_left.bind (run row30493Orientation.signs 13 0x4210a7b387b340313120a3b8b3758265b8538653215363527532) = box30493_6_gram143_run0 :=
  box30493_6_gram143_run0_eq

private def box30493_6_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram143_run0 0 0 2 3 (121163355258973) false).map Grid.toRows)
private def box30493_6_gram143_left : Option (Grid 12) := box30493_6_gram143_leftRows.map Grid.ofRows
private theorem box30493_6_gram143_left_eq : splitChild? row30493Orientation.signs box30493_6_gram143_run0 0 0 2 3 (121163355258973) false = box30493_6_gram143_left := by decide +kernel

private def box30493_6_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram143_run0 0 0 2 3 (121163355258973) true).map Grid.toRows)
private def box30493_6_gram143_right : Option (Grid 12) := box30493_6_gram143_rightRows.map Grid.ofRows
private theorem box30493_6_gram143_right_eq : splitChild? row30493Orientation.signs box30493_6_gram143_run0 0 0 2 3 (121163355258973) true = box30493_6_gram143_right := by decide +kernel

private def box30493_6_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram143_left.bind (run row30493Orientation.signs 32 0x321021b771b531b5b1a4a1b3b453b153438254314380712031204210a3b8a17643b540515431a68043807160216031205410b375a0738073875386537653b253825361532153635260528732753270325032))).map Grid.toRows)
private def box30493_6_gram144_run0 : Option (Grid 12) := box30493_6_gram144_run0Rows.map Grid.ofRows
private theorem box30493_6_gram144_run0_eq : (box30493_6_gram143_left.bind (run row30493Orientation.signs 32 0x321021b771b531b5b1a4a1b3b453b153438254314380712031204210a3b8a17643b540515431a68043807160216031205410b375a0738073875386537653b253825361532153635260528732753270325032)) = box30493_6_gram144_run0 := by decide +kernel

private def box30493_6_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram144_run0.bind (run row30493Orientation.signs 9 0x321021b771b531b5b1a4a1b3b453b1534382))).map Grid.toRows)
private def box30493_6_gram144_run32 : Option (Grid 12) := box30493_6_gram144_run32Rows.map Grid.ofRows
private theorem box30493_6_gram144_run32_eq : (box30493_6_gram144_run0.bind (run row30493Orientation.signs 9 0x321021b771b531b5b1a4a1b3b453b1534382)) = box30493_6_gram144_run32 := by decide +kernel

private theorem box30493_6_gram144_run : box30493_6_gram143_left.bind (run row30493Orientation.signs 41 0x321021b771b531b5b1a4a1b3b453b153438254314380712031204210a3b8a17643b540515431a68043807160216031205410b375a0738073875386537653b253825361532153635260528732753270325032) = box30493_6_gram144_run32 :=
  run_from_eq row30493Orientation.signs 32 9 0x321021b771b531b5b1a4a1b3b453b153438254314380712031204210a3b8a17643b540515431a68043807160216031205410b375a0738073875386537653b253825361532153635260528732753270325032 box30493_6_gram144_run0_eq (box30493_6_gram144_run32_eq)

def box30493_6_gram144 : Tree 12 := .close 41 0x321021b771b531b5b1a4a1b3b453b153438254314380712031204210a3b8a17643b540515431a68043807160216031205410b375a0738073875386537653b253825361532153635260528732753270325032
private theorem box30493_6_gram144_checked : box30493_6_gram144.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram143_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram144_run (by decide +kernel)

private def box30493_6_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram143_right.bind (run row30493Orientation.signs 32 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b953b853b4538253b153815321538492a982438240515431872081207120312054104210a3b840b8a2b792b6b975b375b0758265b9839783b273b073807350739563a26387538653b2534253915321538492438263529832873295327532703250323120))).map Grid.toRows)
private def box30493_6_gram145_run0 : Option (Grid 12) := box30493_6_gram145_run0Rows.map Grid.ofRows
private theorem box30493_6_gram145_run0_eq : (box30493_6_gram143_right.bind (run row30493Orientation.signs 32 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b953b853b4538253b153815321538492a982438240515431872081207120312054104210a3b840b8a2b792b6b975b375b0758265b9839783b273b073807350739563a26387538653b2534253915321538492438263529832873295327532703250323120)) = box30493_6_gram145_run0 := by decide +kernel

private def box30493_6_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram145_run0.bind (run row30493Orientation.signs 32 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b953b853b4538253b153815321538492a982438240515431872081207120312054104210))).map Grid.toRows)
private def box30493_6_gram145_run32 : Option (Grid 12) := box30493_6_gram145_run32Rows.map Grid.ofRows
private theorem box30493_6_gram145_run32_eq : (box30493_6_gram145_run0.bind (run row30493Orientation.signs 32 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b953b853b4538253b153815321538492a982438240515431872081207120312054104210)) = box30493_6_gram145_run32 := by decide +kernel

private def box30493_6_gram145_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram145_run32.bind (run row30493Orientation.signs 5 0xb1a4b453b15343825431))).map Grid.toRows)
private def box30493_6_gram145_run64 : Option (Grid 12) := box30493_6_gram145_run64Rows.map Grid.ofRows
private theorem box30493_6_gram145_run64_eq : (box30493_6_gram145_run32.bind (run row30493Orientation.signs 5 0xb1a4b453b15343825431)) = box30493_6_gram145_run64 := by decide +kernel

private theorem box30493_6_gram145_run : box30493_6_gram143_right.bind (run row30493Orientation.signs 69 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b953b853b4538253b153815321538492a982438240515431872081207120312054104210a3b840b8a2b792b6b975b375b0758265b9839783b273b073807350739563a26387538653b2534253915321538492438263529832873295327532703250323120) = box30493_6_gram145_run64 :=
  run_from_eq row30493Orientation.signs 32 37 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b953b853b4538253b153815321538492a982438240515431872081207120312054104210a3b840b8a2b792b6b975b375b0758265b9839783b273b073807350739563a26387538653b2534253915321538492438263529832873295327532703250323120 box30493_6_gram145_run0_eq (run_from_eq row30493Orientation.signs 32 5 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b953b853b4538253b153815321538492a982438240515431872081207120312054104210 box30493_6_gram145_run32_eq (box30493_6_gram145_run64_eq))

def box30493_6_gram145 : Tree 12 := .close 69 0xb1a4b453b15343825431421040b8a19743b571b5a185b37591b4b1a4a184a5b3b9839783b563b953b853b4538253b153815321538492a982438240515431872081207120312054104210a3b840b8a2b792b6b975b375b0758265b9839783b273b073807350739563a26387538653b2534253915321538492438263529832873295327532703250323120
private theorem box30493_6_gram145_checked : box30493_6_gram145.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram143_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram145_run (by decide +kernel)

def box30493_6_gram143 : Tree 12 := .split 13 0x4210a7b387b340313120a3b8b3758265b8538653215363527532 2 3 (121163355258973) box30493_6_gram144 box30493_6_gram145
private theorem box30493_6_gram143_checked : box30493_6_gram143.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram142_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram143_run box30493_6_gram143_left_eq box30493_6_gram143_right_eq box30493_6_gram144_checked box30493_6_gram145_checked

private def box30493_6_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram142_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453b153438254313120421040b88265b1a48073215384924382b07286b0b480312054104210a3b840b892b6a176a7b387b380b3b983b273b073b853b253715361538492b0724051a680216071204210b375507386537653b253425321536352605275325032))).map Grid.toRows)
private def box30493_6_gram146_run0 : Option (Grid 12) := box30493_6_gram146_run0Rows.map Grid.ofRows
private theorem box30493_6_gram146_run0_eq : (box30493_6_gram142_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453b153438254313120421040b88265b1a48073215384924382b07286b0b480312054104210a3b840b892b6a176a7b387b380b3b983b273b073b853b253715361538492b0724051a680216071204210b375507386537653b253425321536352605275325032)) = box30493_6_gram146_run0 := by decide +kernel

private def box30493_6_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram146_run0.bind (run row30493Orientation.signs 21 0xb1a4a1b3b453b153438254313120421040b88265b1a48073215384924382b07286b0b480312054104210))).map Grid.toRows)
private def box30493_6_gram146_run32 : Option (Grid 12) := box30493_6_gram146_run32Rows.map Grid.ofRows
private theorem box30493_6_gram146_run32_eq : (box30493_6_gram146_run0.bind (run row30493Orientation.signs 21 0xb1a4a1b3b453b153438254313120421040b88265b1a48073215384924382b07286b0b480312054104210)) = box30493_6_gram146_run32 := by decide +kernel

private theorem box30493_6_gram146_run : box30493_6_gram142_right.bind (run row30493Orientation.signs 53 0xb1a4a1b3b453b153438254313120421040b88265b1a48073215384924382b07286b0b480312054104210a3b840b892b6a176a7b387b380b3b983b273b073b853b253715361538492b0724051a680216071204210b375507386537653b253425321536352605275325032) = box30493_6_gram146_run32 :=
  run_from_eq row30493Orientation.signs 32 21 0xb1a4a1b3b453b153438254313120421040b88265b1a48073215384924382b07286b0b480312054104210a3b840b892b6a176a7b387b380b3b983b273b073b853b253715361538492b0724051a680216071204210b375507386537653b253425321536352605275325032 box30493_6_gram146_run0_eq (box30493_6_gram146_run32_eq)

def box30493_6_gram146 : Tree 12 := .close 53 0xb1a4a1b3b453b153438254313120421040b88265b1a48073215384924382b07286b0b480312054104210a3b840b892b6a176a7b387b380b3b983b273b073b853b253715361538492b0724051a680216071204210b375507386537653b253425321536352605275325032
private theorem box30493_6_gram146_checked : box30493_6_gram146.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram142_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram146_run (by decide +kernel)

def box30493_6_gram142 : Tree 12 := .split 11 0x40313120216060524051b375a0735073753270325032 3 5 (-35435645785529) box30493_6_gram143 box30493_6_gram146
private theorem box30493_6_gram142_checked : box30493_6_gram142.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram141_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram142_run box30493_6_gram142_left_eq box30493_6_gram142_right_eq box30493_6_gram143_checked box30493_6_gram146_checked

private def box30493_6_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram141_right.bind (run row30493Orientation.signs 7 0x4031312021539832953270322130))).map Grid.toRows)
private def box30493_6_gram147_run0 : Option (Grid 12) := box30493_6_gram147_run0Rows.map Grid.ofRows
private theorem box30493_6_gram147_run0_eq : (box30493_6_gram141_right.bind (run row30493Orientation.signs 7 0x4031312021539832953270322130)) = box30493_6_gram147_run0 := by decide +kernel

private theorem box30493_6_gram147_run : box30493_6_gram141_right.bind (run row30493Orientation.signs 7 0x4031312021539832953270322130) = box30493_6_gram147_run0 :=
  box30493_6_gram147_run0_eq

private def box30493_6_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram147_run0 0 0 3 5 (-35435645785529) false).map Grid.toRows)
private def box30493_6_gram147_left : Option (Grid 12) := box30493_6_gram147_leftRows.map Grid.ofRows
private theorem box30493_6_gram147_left_eq : splitChild? row30493Orientation.signs box30493_6_gram147_run0 0 0 3 5 (-35435645785529) false = box30493_6_gram147_left := by decide +kernel

private def box30493_6_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram147_run0 0 0 3 5 (-35435645785529) true).map Grid.toRows)
private def box30493_6_gram147_right : Option (Grid 12) := box30493_6_gram147_rightRows.map Grid.ofRows
private theorem box30493_6_gram147_right_eq : splitChild? row30493Orientation.signs box30493_6_gram147_run0 0 0 3 5 (-35435645785529) true = box30493_6_gram147_right := by decide +kernel

private def box30493_6_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram147_left.bind (run row30493Orientation.signs 32 0x713071b531b5b1a4a1b3a341b43143b5b375b1a4a184b453b153715384924382756276315431421081634382546140317120312064104210b3758265865376534253615321536352))).map Grid.toRows)
private def box30493_6_gram148_run0 : Option (Grid 12) := box30493_6_gram148_run0Rows.map Grid.ofRows
private theorem box30493_6_gram148_run0_eq : (box30493_6_gram147_left.bind (run row30493Orientation.signs 32 0x713071b531b5b1a4a1b3a341b43143b5b375b1a4a184b453b153715384924382756276315431421081634382546140317120312064104210b3758265865376534253615321536352)) = box30493_6_gram148_run0 := by decide +kernel

private def box30493_6_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram148_run0.bind (run row30493Orientation.signs 4 0x713071b531b5b1a4))).map Grid.toRows)
private def box30493_6_gram148_run32 : Option (Grid 12) := box30493_6_gram148_run32Rows.map Grid.ofRows
private theorem box30493_6_gram148_run32_eq : (box30493_6_gram148_run0.bind (run row30493Orientation.signs 4 0x713071b531b5b1a4)) = box30493_6_gram148_run32 := by decide +kernel

private theorem box30493_6_gram148_run : box30493_6_gram147_left.bind (run row30493Orientation.signs 36 0x713071b531b5b1a4a1b3a341b43143b5b375b1a4a184b453b153715384924382756276315431421081634382546140317120312064104210b3758265865376534253615321536352) = box30493_6_gram148_run32 :=
  run_from_eq row30493Orientation.signs 32 4 0x713071b531b5b1a4a1b3a341b43143b5b375b1a4a184b453b153715384924382756276315431421081634382546140317120312064104210b3758265865376534253615321536352 box30493_6_gram148_run0_eq (box30493_6_gram148_run32_eq)

def box30493_6_gram148 : Tree 12 := .close 36 0x713071b531b5b1a4a1b3a341b43143b5b375b1a4a184b453b153715384924382756276315431421081634382546140317120312064104210b3758265865376534253615321536352
private theorem box30493_6_gram148_checked : box30493_6_gram148.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram147_left = true :=
  Tree.checkToFrom_close_eq box30493_6_gram148_run (by decide +kernel)

private def box30493_6_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram147_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3a192a982b431a3b8a2b792b6b1a4a184a7b3a2b381b3b983b273b853b453b253b15384924382546164104210b37542539153615321536352605275325032))).map Grid.toRows)
private def box30493_6_gram149_run0 : Option (Grid 12) := box30493_6_gram149_run0Rows.map Grid.ofRows
private theorem box30493_6_gram149_run0_eq : (box30493_6_gram147_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3a192a982b431a3b8a2b792b6b1a4a184a7b3a2b381b3b983b273b853b453b253b15384924382546164104210b37542539153615321536352605275325032)) = box30493_6_gram149_run0 := by decide +kernel

private def box30493_6_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram149_run0.bind (run row30493Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box30493_6_gram149_run32 : Option (Grid 12) := box30493_6_gram149_run32Rows.map Grid.ofRows
private theorem box30493_6_gram149_run32_eq : (box30493_6_gram149_run0.bind (run row30493Orientation.signs 1 0xb1a4)) = box30493_6_gram149_run32 := by decide +kernel

private theorem box30493_6_gram149_run : box30493_6_gram147_right.bind (run row30493Orientation.signs 33 0xb1a4a1b3a192a982b431a3b8a2b792b6b1a4a184a7b3a2b381b3b983b273b853b453b253b15384924382546164104210b37542539153615321536352605275325032) = box30493_6_gram149_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0xb1a4a1b3a192a982b431a3b8a2b792b6b1a4a184a7b3a2b381b3b983b273b853b453b253b15384924382546164104210b37542539153615321536352605275325032 box30493_6_gram149_run0_eq (box30493_6_gram149_run32_eq)

def box30493_6_gram149 : Tree 12 := .close 33 0xb1a4a1b3a192a982b431a3b8a2b792b6b1a4a184a7b3a2b381b3b983b273b853b453b253b15384924382546164104210b37542539153615321536352605275325032
private theorem box30493_6_gram149_checked : box30493_6_gram149.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram147_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram149_run (by decide +kernel)

def box30493_6_gram147 : Tree 12 := .split 7 0x4031312021539832953270322130 3 5 (-35435645785529) box30493_6_gram148 box30493_6_gram149
private theorem box30493_6_gram147_checked : box30493_6_gram147.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram141_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram147_run box30493_6_gram147_left_eq box30493_6_gram147_right_eq box30493_6_gram148_checked box30493_6_gram149_checked

def box30493_6_gram141 : Tree 12 := .split 1 0x5073 2 3 (129107689231437) box30493_6_gram142 box30493_6_gram147
private theorem box30493_6_gram141_checked : box30493_6_gram141.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram129_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram141_run box30493_6_gram141_left_eq box30493_6_gram141_right_eq box30493_6_gram142_checked box30493_6_gram147_checked

def box30493_6_gram129 : Tree 12 := .split 1 0x7032 3 5 (-50807183485080) box30493_6_gram130 box30493_6_gram141
private theorem box30493_6_gram129_checked : box30493_6_gram129.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram128_left = true :=
  Tree.checkToFrom_split_eq box30493_6_gram129_run box30493_6_gram129_left_eq box30493_6_gram129_right_eq box30493_6_gram130_checked box30493_6_gram141_checked

private def box30493_6_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram128_right.bind (run row30493Orientation.signs 32 0x70655063607253626352605276b153b150b1b075b1a450b17631b531b431b375b1a443825362b480b8607130421084a9a197b075a98480935073b063b15371538492615270329031403150219130713031204210b375326542532153b072907253626352983286327032403121303120))).map Grid.toRows)
private def box30493_6_gram150_run0 : Option (Grid 12) := box30493_6_gram150_run0Rows.map Grid.ofRows
private theorem box30493_6_gram150_run0_eq : (box30493_6_gram128_right.bind (run row30493Orientation.signs 32 0x70655063607253626352605276b153b150b1b075b1a450b17631b531b431b375b1a443825362b480b8607130421084a9a197b075a98480935073b063b15371538492615270329031403150219130713031204210b375326542532153b072907253626352983286327032403121303120)) = box30493_6_gram150_run0 := by decide +kernel

private def box30493_6_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram150_run0.bind (run row30493Orientation.signs 24 0x70655063607253626352605276b153b150b1b075b1a450b17631b531b431b375b1a443825362b480b8607130421084a9))).map Grid.toRows)
private def box30493_6_gram150_run32 : Option (Grid 12) := box30493_6_gram150_run32Rows.map Grid.ofRows
private theorem box30493_6_gram150_run32_eq : (box30493_6_gram150_run0.bind (run row30493Orientation.signs 24 0x70655063607253626352605276b153b150b1b075b1a450b17631b531b431b375b1a443825362b480b8607130421084a9)) = box30493_6_gram150_run32 := by decide +kernel

private theorem box30493_6_gram150_run : box30493_6_gram128_right.bind (run row30493Orientation.signs 56 0x70655063607253626352605276b153b150b1b075b1a450b17631b531b431b375b1a443825362b480b8607130421084a9a197b075a98480935073b063b15371538492615270329031403150219130713031204210b375326542532153b072907253626352983286327032403121303120) = box30493_6_gram150_run32 :=
  run_from_eq row30493Orientation.signs 32 24 0x70655063607253626352605276b153b150b1b075b1a450b17631b531b431b375b1a443825362b480b8607130421084a9a197b075a98480935073b063b15371538492615270329031403150219130713031204210b375326542532153b072907253626352983286327032403121303120 box30493_6_gram150_run0_eq (box30493_6_gram150_run32_eq)

def box30493_6_gram150 : Tree 12 := .close 56 0x70655063607253626352605276b153b150b1b075b1a450b17631b531b431b375b1a443825362b480b8607130421084a9a197b075a98480935073b063b15371538492615270329031403150219130713031204210b375326542532153b072907253626352983286327032403121303120
private theorem box30493_6_gram150_checked : box30493_6_gram150.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram128_right = true :=
  Tree.checkToFrom_close_eq box30493_6_gram150_run (by decide +kernel)

def box30493_6_gram128 : Tree 12 := .split 1 0x3265 2 3 (144996357176364) box30493_6_gram129 box30493_6_gram150
private theorem box30493_6_gram128_checked : box30493_6_gram128.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram126_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram128_run box30493_6_gram128_left_eq box30493_6_gram128_right_eq box30493_6_gram129_checked box30493_6_gram150_checked

def box30493_6_gram126 : Tree 12 := .split 5 0x21539832b36121303120 3 5 (-81550258884182) box30493_6_gram127 box30493_6_gram128
theorem box30493_6_gram126_checked : box30493_6_gram126.checkToFrom row30493Orientation.signs (fun _ => false) box30493_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30493_6_gram126_run box30493_6_gram126_left_eq box30493_6_gram126_right_eq box30493_6_gram127_checked box30493_6_gram128_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
