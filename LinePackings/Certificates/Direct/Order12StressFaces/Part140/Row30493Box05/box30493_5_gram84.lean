module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box05.Bounds

/-! # Gram checks for row 30493 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_5_gram84_run : box30493_5_gram70_right.bind (run row30493Orientation.signs 0 0x0) = box30493_5_gram70_right :=
  run_from_zero row30493Orientation.signs 0 box30493_5_gram70_right

private def box30493_5_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram70_right 0 0 2 3 (100805217387496) false).map Grid.toRows)
private def box30493_5_gram84_left : Option (Grid 12) := box30493_5_gram84_leftRows.map Grid.ofRows
private theorem box30493_5_gram84_left_eq : splitChild? row30493Orientation.signs box30493_5_gram70_right 0 0 2 3 (100805217387496) false = box30493_5_gram84_left := by decide +kernel

private def box30493_5_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram70_right 0 0 2 3 (100805217387496) true).map Grid.toRows)
private def box30493_5_gram84_right : Option (Grid 12) := box30493_5_gram84_rightRows.map Grid.ofRows
private theorem box30493_5_gram84_right_eq : splitChild? row30493Orientation.signs box30493_5_gram70_right 0 0 2 3 (100805217387496) true = box30493_5_gram84_right := by decide +kernel

private def box30493_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram84_left.bind (run row30493Orientation.signs 4 0x8720b37575327032))).map Grid.toRows)
private def box30493_5_gram85_run0 : Option (Grid 12) := box30493_5_gram85_run0Rows.map Grid.ofRows
private theorem box30493_5_gram85_run0_eq : (box30493_5_gram84_left.bind (run row30493Orientation.signs 4 0x8720b37575327032)) = box30493_5_gram85_run0 := by decide +kernel

private theorem box30493_5_gram85_run : box30493_5_gram84_left.bind (run row30493Orientation.signs 4 0x8720b37575327032) = box30493_5_gram85_run0 :=
  box30493_5_gram85_run0_eq

private def box30493_5_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram85_run0 0 0 3 5 (-77427599344694) false).map Grid.toRows)
private def box30493_5_gram85_left : Option (Grid 12) := box30493_5_gram85_leftRows.map Grid.ofRows
private theorem box30493_5_gram85_left_eq : splitChild? row30493Orientation.signs box30493_5_gram85_run0 0 0 3 5 (-77427599344694) false = box30493_5_gram85_left := by decide +kernel

private def box30493_5_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram85_run0 0 0 3 5 (-77427599344694) true).map Grid.toRows)
private def box30493_5_gram85_right : Option (Grid 12) := box30493_5_gram85_rightRows.map Grid.ofRows
private theorem box30493_5_gram85_right_eq : splitChild? row30493Orientation.signs box30493_5_gram85_run0 0 0 3 5 (-77427599344694) true = box30493_5_gram85_right := by decide +kernel

private def box30493_5_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram85_left.bind (run row30493Orientation.signs 21 0xb175b1537120a3b8a185a5b3b853215381603120a3b8b3758073b8538753865321536352605275325032))).map Grid.toRows)
private def box30493_5_gram86_run0 : Option (Grid 12) := box30493_5_gram86_run0Rows.map Grid.ofRows
private theorem box30493_5_gram86_run0_eq : (box30493_5_gram85_left.bind (run row30493Orientation.signs 21 0xb175b1537120a3b8a185a5b3b853215381603120a3b8b3758073b8538753865321536352605275325032)) = box30493_5_gram86_run0 := by decide +kernel

private theorem box30493_5_gram86_run : box30493_5_gram85_left.bind (run row30493Orientation.signs 21 0xb175b1537120a3b8a185a5b3b853215381603120a3b8b3758073b8538753865321536352605275325032) = box30493_5_gram86_run0 :=
  box30493_5_gram86_run0_eq

private def box30493_5_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram86_run0 0 0 2 3 (94960812876795) false).map Grid.toRows)
private def box30493_5_gram86_left : Option (Grid 12) := box30493_5_gram86_leftRows.map Grid.ofRows
private theorem box30493_5_gram86_left_eq : splitChild? row30493Orientation.signs box30493_5_gram86_run0 0 0 2 3 (94960812876795) false = box30493_5_gram86_left := by decide +kernel

private def box30493_5_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram86_run0 0 0 2 3 (94960812876795) true).map Grid.toRows)
private def box30493_5_gram86_right : Option (Grid 12) := box30493_5_gram86_rightRows.map Grid.ofRows
private theorem box30493_5_gram86_right_eq : splitChild? row30493Orientation.signs box30493_5_gram86_run0 0 0 2 3 (94960812876795) true = box30493_5_gram86_right := by decide +kernel

private def box30493_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram86_left.bind (run row30493Orientation.signs 32 0x81baa1b8b1a4b8a0b860b41040b8b0a8a076b1a4a061a6b0b480816084bab496a076a185b1756175a6b3a5b3a083a041a6b0812071206410a3b86175a7b3a1b3a0838073b953873276324051a0414031a680b860b1608160215071203120a3b8b375b075a1b3956386537653825321536352605295327532703250323120))).map Grid.toRows)
private def box30493_5_gram87_run0 : Option (Grid 12) := box30493_5_gram87_run0Rows.map Grid.ofRows
private theorem box30493_5_gram87_run0_eq : (box30493_5_gram86_left.bind (run row30493Orientation.signs 32 0x81baa1b8b1a4b8a0b860b41040b8b0a8a076b1a4a061a6b0b480816084bab496a076a185b1756175a6b3a5b3a083a041a6b0812071206410a3b86175a7b3a1b3a0838073b953873276324051a0414031a680b860b1608160215071203120a3b8b375b075a1b3956386537653825321536352605295327532703250323120)) = box30493_5_gram87_run0 := by decide +kernel

private def box30493_5_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram87_run0.bind (run row30493Orientation.signs 31 0x81baa1b8b1a4b8a0b860b41040b8b0a8a076b1a4a061a6b0b480816084bab496a076a185b1756175a6b3a5b3a083a041a6b0812071206410a3b86175a7b3))).map Grid.toRows)
private def box30493_5_gram87_run32 : Option (Grid 12) := box30493_5_gram87_run32Rows.map Grid.ofRows
private theorem box30493_5_gram87_run32_eq : (box30493_5_gram87_run0.bind (run row30493Orientation.signs 31 0x81baa1b8b1a4b8a0b860b41040b8b0a8a076b1a4a061a6b0b480816084bab496a076a185b1756175a6b3a5b3a083a041a6b0812071206410a3b86175a7b3)) = box30493_5_gram87_run32 := by decide +kernel

private theorem box30493_5_gram87_run : box30493_5_gram86_left.bind (run row30493Orientation.signs 63 0x81baa1b8b1a4b8a0b860b41040b8b0a8a076b1a4a061a6b0b480816084bab496a076a185b1756175a6b3a5b3a083a041a6b0812071206410a3b86175a7b3a1b3a0838073b953873276324051a0414031a680b860b1608160215071203120a3b8b375b075a1b3956386537653825321536352605295327532703250323120) = box30493_5_gram87_run32 :=
  run_from_eq row30493Orientation.signs 32 31 0x81baa1b8b1a4b8a0b860b41040b8b0a8a076b1a4a061a6b0b480816084bab496a076a185b1756175a6b3a5b3a083a041a6b0812071206410a3b86175a7b3a1b3a0838073b953873276324051a0414031a680b860b1608160215071203120a3b8b375b075a1b3956386537653825321536352605295327532703250323120 box30493_5_gram87_run0_eq (box30493_5_gram87_run32_eq)

def box30493_5_gram87 : Tree 12 := .close 63 0x81baa1b8b1a4b8a0b860b41040b8b0a8a076b1a4a061a6b0b480816084bab496a076a185b1756175a6b3a5b3a083a041a6b0812071206410a3b86175a7b3a1b3a0838073b953873276324051a0414031a680b860b1608160215071203120a3b8b375b075a1b3956386537653825321536352605295327532703250323120
private theorem box30493_5_gram87_checked : box30493_5_gram87.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram86_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram87_run (by decide +kernel)

private def box30493_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram86_right.bind (run row30493Orientation.signs 32 0x821081baa1b8a1b771b5b175b1a4a761a6b0b8a081207120b496a076a6b3a1b3a0632153a761a061a041a6b0b860816031206410a3b8a7b3a1b3a0838073b9536153215387327632a0414031a680b8603120a3b8b375b075a1b38073956386537653825321536352605295327532703250323120))).map Grid.toRows)
private def box30493_5_gram88_run0 : Option (Grid 12) := box30493_5_gram88_run0Rows.map Grid.ofRows
private theorem box30493_5_gram88_run0_eq : (box30493_5_gram86_right.bind (run row30493Orientation.signs 32 0x821081baa1b8a1b771b5b175b1a4a761a6b0b8a081207120b496a076a6b3a1b3a0632153a761a061a041a6b0b860816031206410a3b8a7b3a1b3a0838073b9536153215387327632a0414031a680b8603120a3b8b375b075a1b38073956386537653825321536352605295327532703250323120)) = box30493_5_gram88_run0 := by decide +kernel

private def box30493_5_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram88_run0.bind (run row30493Orientation.signs 26 0x821081baa1b8a1b771b5b175b1a4a761a6b0b8a081207120b496a076a6b3a1b3a0632153a761a061a041a6b0b860816031206410))).map Grid.toRows)
private def box30493_5_gram88_run32 : Option (Grid 12) := box30493_5_gram88_run32Rows.map Grid.ofRows
private theorem box30493_5_gram88_run32_eq : (box30493_5_gram88_run0.bind (run row30493Orientation.signs 26 0x821081baa1b8a1b771b5b175b1a4a761a6b0b8a081207120b496a076a6b3a1b3a0632153a761a061a041a6b0b860816031206410)) = box30493_5_gram88_run32 := by decide +kernel

private theorem box30493_5_gram88_run : box30493_5_gram86_right.bind (run row30493Orientation.signs 58 0x821081baa1b8a1b771b5b175b1a4a761a6b0b8a081207120b496a076a6b3a1b3a0632153a761a061a041a6b0b860816031206410a3b8a7b3a1b3a0838073b9536153215387327632a0414031a680b8603120a3b8b375b075a1b38073956386537653825321536352605295327532703250323120) = box30493_5_gram88_run32 :=
  run_from_eq row30493Orientation.signs 32 26 0x821081baa1b8a1b771b5b175b1a4a761a6b0b8a081207120b496a076a6b3a1b3a0632153a761a061a041a6b0b860816031206410a3b8a7b3a1b3a0838073b9536153215387327632a0414031a680b8603120a3b8b375b075a1b38073956386537653825321536352605295327532703250323120 box30493_5_gram88_run0_eq (box30493_5_gram88_run32_eq)

def box30493_5_gram88 : Tree 12 := .close 58 0x821081baa1b8a1b771b5b175b1a4a761a6b0b8a081207120b496a076a6b3a1b3a0632153a761a061a041a6b0b860816031206410a3b8a7b3a1b3a0838073b9536153215387327632a0414031a680b8603120a3b8b375b075a1b38073956386537653825321536352605295327532703250323120
private theorem box30493_5_gram88_checked : box30493_5_gram88.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram86_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram88_run (by decide +kernel)

def box30493_5_gram86 : Tree 12 := .split 21 0xb175b1537120a3b8a185a5b3b853215381603120a3b8b3758073b8538753865321536352605275325032 2 3 (94960812876795) box30493_5_gram87 box30493_5_gram88
private theorem box30493_5_gram86_checked : box30493_5_gram86.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram85_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram86_run box30493_5_gram86_left_eq box30493_5_gram86_right_eq box30493_5_gram87_checked box30493_5_gram88_checked

private def box30493_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram85_right.bind (run row30493Orientation.signs 9 0x983240513120a3b8b375b853215375325032))).map Grid.toRows)
private def box30493_5_gram89_run0 : Option (Grid 12) := box30493_5_gram89_run0Rows.map Grid.ofRows
private theorem box30493_5_gram89_run0_eq : (box30493_5_gram85_right.bind (run row30493Orientation.signs 9 0x983240513120a3b8b375b853215375325032)) = box30493_5_gram89_run0 := by decide +kernel

private theorem box30493_5_gram89_run : box30493_5_gram85_right.bind (run row30493Orientation.signs 9 0x983240513120a3b8b375b853215375325032) = box30493_5_gram89_run0 :=
  box30493_5_gram89_run0_eq

private def box30493_5_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram89_run0 0 0 3 5 (-71583194833993) false).map Grid.toRows)
private def box30493_5_gram89_left : Option (Grid 12) := box30493_5_gram89_leftRows.map Grid.ofRows
private theorem box30493_5_gram89_left_eq : splitChild? row30493Orientation.signs box30493_5_gram89_run0 0 0 3 5 (-71583194833993) false = box30493_5_gram89_left := by decide +kernel

private def box30493_5_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram89_run0 0 0 3 5 (-71583194833993) true).map Grid.toRows)
private def box30493_5_gram89_right : Option (Grid 12) := box30493_5_gram89_rightRows.map Grid.ofRows
private theorem box30493_5_gram89_right_eq : splitChild? row30493Orientation.signs box30493_5_gram89_run0 0 0 3 5 (-71583194833993) true = box30493_5_gram89_right := by decide +kernel

private def box30493_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram89_left.bind (run row30493Orientation.signs 32 0xb1a4a194b4534392a98243825471a280745071205410421074ba40baa7b8a0b8928671b5b1a4a761a061a6b086b0b8a0a680b480b86084bab0a8b4969175a2b3a08371532153a061a0516410a3b8a6b3a5b3a1b39783b953b8539853b1536153b0724031a68071203120a3b8b375b0757683a08380739563b85387538653b2538253215363526052953275325032))).map Grid.toRows)
private def box30493_5_gram90_run0 : Option (Grid 12) := box30493_5_gram90_run0Rows.map Grid.ofRows
private theorem box30493_5_gram90_run0_eq : (box30493_5_gram89_left.bind (run row30493Orientation.signs 32 0xb1a4a194b4534392a98243825471a280745071205410421074ba40baa7b8a0b8928671b5b1a4a761a061a6b086b0b8a0a680b480b86084bab0a8b4969175a2b3a08371532153a061a0516410a3b8a6b3a5b3a1b39783b953b8539853b1536153b0724031a68071203120a3b8b375b0757683a08380739563b85387538653b2538253215363526052953275325032)) = box30493_5_gram90_run0 := by decide +kernel

private def box30493_5_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram90_run0.bind (run row30493Orientation.signs 32 0xb1a4a194b4534392a98243825471a280745071205410421074ba40baa7b8a0b8928671b5b1a4a761a061a6b086b0b8a0a680b480b86084bab0a8b4969175a2b3a08371532153a061a0516410a3b8))).map Grid.toRows)
private def box30493_5_gram90_run32 : Option (Grid 12) := box30493_5_gram90_run32Rows.map Grid.ofRows
private theorem box30493_5_gram90_run32_eq : (box30493_5_gram90_run0.bind (run row30493Orientation.signs 32 0xb1a4a194b4534392a98243825471a280745071205410421074ba40baa7b8a0b8928671b5b1a4a761a061a6b086b0b8a0a680b480b86084bab0a8b4969175a2b3a08371532153a061a0516410a3b8)) = box30493_5_gram90_run32 := by decide +kernel

private def box30493_5_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram90_run32.bind (run row30493Orientation.signs 7 0xb1a4a194b4534392a98243825471))).map Grid.toRows)
private def box30493_5_gram90_run64 : Option (Grid 12) := box30493_5_gram90_run64Rows.map Grid.ofRows
private theorem box30493_5_gram90_run64_eq : (box30493_5_gram90_run32.bind (run row30493Orientation.signs 7 0xb1a4a194b4534392a98243825471)) = box30493_5_gram90_run64 := by decide +kernel

private theorem box30493_5_gram90_run : box30493_5_gram89_left.bind (run row30493Orientation.signs 71 0xb1a4a194b4534392a98243825471a280745071205410421074ba40baa7b8a0b8928671b5b1a4a761a061a6b086b0b8a0a680b480b86084bab0a8b4969175a2b3a08371532153a061a0516410a3b8a6b3a5b3a1b39783b953b8539853b1536153b0724031a68071203120a3b8b375b0757683a08380739563b85387538653b2538253215363526052953275325032) = box30493_5_gram90_run64 :=
  run_from_eq row30493Orientation.signs 32 39 0xb1a4a194b4534392a98243825471a280745071205410421074ba40baa7b8a0b8928671b5b1a4a761a061a6b086b0b8a0a680b480b86084bab0a8b4969175a2b3a08371532153a061a0516410a3b8a6b3a5b3a1b39783b953b8539853b1536153b0724031a68071203120a3b8b375b0757683a08380739563b85387538653b2538253215363526052953275325032 box30493_5_gram90_run0_eq (run_from_eq row30493Orientation.signs 32 7 0xb1a4a194b4534392a98243825471a280745071205410421074ba40baa7b8a0b8928671b5b1a4a761a061a6b086b0b8a0a680b480b86084bab0a8b4969175a2b3a08371532153a061a0516410a3b8 box30493_5_gram90_run32_eq (box30493_5_gram90_run64_eq))

def box30493_5_gram90 : Tree 12 := .close 71 0xb1a4a194b4534392a98243825471a280745071205410421074ba40baa7b8a0b8928671b5b1a4a761a061a6b086b0b8a0a680b480b86084bab0a8b4969175a2b3a08371532153a061a0516410a3b8a6b3a5b3a1b39783b953b8539853b1536153b0724031a68071203120a3b8b375b0757683a08380739563b85387538653b2538253215363526052953275325032
private theorem box30493_5_gram90_checked : box30493_5_gram90.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram89_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram90_run (by decide +kernel)

private def box30493_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram89_right.bind (run row30493Orientation.signs 32 0x81baa185b194a194a5b3a982a382a28081608120b496a2b3a0b3b1532153b072a061a0516410a3b892b6a076a18561859175a7b3a6b3a5b3a283a083b953b853985397534031a68081607160a3b8b375a08380739563b853875386537653b2538253815361536352605275325032))).map Grid.toRows)
private def box30493_5_gram91_run0 : Option (Grid 12) := box30493_5_gram91_run0Rows.map Grid.ofRows
private theorem box30493_5_gram91_run0_eq : (box30493_5_gram89_right.bind (run row30493Orientation.signs 32 0x81baa185b194a194a5b3a982a382a28081608120b496a2b3a0b3b1532153b072a061a0516410a3b892b6a076a18561859175a7b3a6b3a5b3a283a083b953b853985397534031a68081607160a3b8b375a08380739563b853875386537653b2538253815361536352605275325032)) = box30493_5_gram91_run0 := by decide +kernel

private def box30493_5_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram91_run0.bind (run row30493Orientation.signs 23 0x81baa185b194a194a5b3a982a382a28081608120b496a2b3a0b3b1532153b072a061a0516410a3b892b6a076a185))).map Grid.toRows)
private def box30493_5_gram91_run32 : Option (Grid 12) := box30493_5_gram91_run32Rows.map Grid.ofRows
private theorem box30493_5_gram91_run32_eq : (box30493_5_gram91_run0.bind (run row30493Orientation.signs 23 0x81baa185b194a194a5b3a982a382a28081608120b496a2b3a0b3b1532153b072a061a0516410a3b892b6a076a185)) = box30493_5_gram91_run32 := by decide +kernel

private theorem box30493_5_gram91_run : box30493_5_gram89_right.bind (run row30493Orientation.signs 55 0x81baa185b194a194a5b3a982a382a28081608120b496a2b3a0b3b1532153b072a061a0516410a3b892b6a076a18561859175a7b3a6b3a5b3a283a083b953b853985397534031a68081607160a3b8b375a08380739563b853875386537653b2538253815361536352605275325032) = box30493_5_gram91_run32 :=
  run_from_eq row30493Orientation.signs 32 23 0x81baa185b194a194a5b3a982a382a28081608120b496a2b3a0b3b1532153b072a061a0516410a3b892b6a076a18561859175a7b3a6b3a5b3a283a083b953b853985397534031a68081607160a3b8b375a08380739563b853875386537653b2538253815361536352605275325032 box30493_5_gram91_run0_eq (box30493_5_gram91_run32_eq)

def box30493_5_gram91 : Tree 12 := .close 55 0x81baa185b194a194a5b3a982a382a28081608120b496a2b3a0b3b1532153b072a061a0516410a3b892b6a076a18561859175a7b3a6b3a5b3a283a083b953b853985397534031a68081607160a3b8b375a08380739563b853875386537653b2538253815361536352605275325032
private theorem box30493_5_gram91_checked : box30493_5_gram91.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram89_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram91_run (by decide +kernel)

def box30493_5_gram89 : Tree 12 := .split 9 0x983240513120a3b8b375b853215375325032 3 5 (-71583194833993) box30493_5_gram90 box30493_5_gram91
private theorem box30493_5_gram89_checked : box30493_5_gram89.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram85_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram89_run box30493_5_gram89_left_eq box30493_5_gram89_right_eq box30493_5_gram90_checked box30493_5_gram91_checked

def box30493_5_gram85 : Tree 12 := .split 4 0x8720b37575327032 3 5 (-77427599344694) box30493_5_gram86 box30493_5_gram89
private theorem box30493_5_gram85_checked : box30493_5_gram85.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram84_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram85_run box30493_5_gram85_left_eq box30493_5_gram85_right_eq box30493_5_gram86_checked box30493_5_gram89_checked

private def box30493_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram84_right.bind (run row30493Orientation.signs 6 0x3120b3752153953270322130))).map Grid.toRows)
private def box30493_5_gram92_run0 : Option (Grid 12) := box30493_5_gram92_run0Rows.map Grid.ofRows
private theorem box30493_5_gram92_run0_eq : (box30493_5_gram84_right.bind (run row30493Orientation.signs 6 0x3120b3752153953270322130)) = box30493_5_gram92_run0 := by decide +kernel

private theorem box30493_5_gram92_run : box30493_5_gram84_right.bind (run row30493Orientation.signs 6 0x3120b3752153953270322130) = box30493_5_gram92_run0 :=
  box30493_5_gram92_run0_eq

private def box30493_5_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram92_run0 0 0 3 5 (-77427599344694) false).map Grid.toRows)
private def box30493_5_gram92_left : Option (Grid 12) := box30493_5_gram92_leftRows.map Grid.ofRows
private theorem box30493_5_gram92_left_eq : splitChild? row30493Orientation.signs box30493_5_gram92_run0 0 0 3 5 (-77427599344694) false = box30493_5_gram92_left := by decide +kernel

private def box30493_5_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram92_run0 0 0 3 5 (-77427599344694) true).map Grid.toRows)
private def box30493_5_gram92_right : Option (Grid 12) := box30493_5_gram92_rightRows.map Grid.ofRows
private theorem box30493_5_gram92_right_eq : splitChild? row30493Orientation.signs box30493_5_gram92_run0 0 0 3 5 (-77427599344694) true = box30493_5_gram92_right := by decide +kernel

private def box30493_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram92_left.bind (run row30493Orientation.signs 10 0xb853403187203120b37550737153215395327532))).map Grid.toRows)
private def box30493_5_gram93_run0 : Option (Grid 12) := box30493_5_gram93_run0Rows.map Grid.ofRows
private theorem box30493_5_gram93_run0_eq : (box30493_5_gram92_left.bind (run row30493Orientation.signs 10 0xb853403187203120b37550737153215395327532)) = box30493_5_gram93_run0 := by decide +kernel

private theorem box30493_5_gram93_run : box30493_5_gram92_left.bind (run row30493Orientation.signs 10 0xb853403187203120b37550737153215395327532) = box30493_5_gram93_run0 :=
  box30493_5_gram93_run0_eq

private def box30493_5_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram93_run0 0 0 2 3 (106649621898197) false).map Grid.toRows)
private def box30493_5_gram93_left : Option (Grid 12) := box30493_5_gram93_leftRows.map Grid.ofRows
private theorem box30493_5_gram93_left_eq : splitChild? row30493Orientation.signs box30493_5_gram93_run0 0 0 2 3 (106649621898197) false = box30493_5_gram93_left := by decide +kernel

private def box30493_5_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_5_gram93_run0 0 0 2 3 (106649621898197) true).map Grid.toRows)
private def box30493_5_gram93_right : Option (Grid 12) := box30493_5_gram93_rightRows.map Grid.ofRows
private theorem box30493_5_gram93_right_eq : splitChild? row30493Orientation.signs box30493_5_gram93_run0 0 0 2 3 (106649621898197) true = box30493_5_gram93_right := by decide +kernel

private def box30493_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram93_left.bind (run row30493Orientation.signs 32 0x81a6a186618581658653637276b1a6b086b061b0b8a081baa1b7a07671b5b1a4a6b3a78376b1a3b1b061a061a041a6b071203120b410a3b8b075b1a4a1b3a083807361532153a0414031a680b480b860b560b1608720312084baa3b8b496a185b975b375b075a5b39783a0838073b853985381536153215398327632b860b56081607650872031206410a3b8b375b175b07580739563875386536153215363526052753270325032))).map Grid.toRows)
private def box30493_5_gram94_run0 : Option (Grid 12) := box30493_5_gram94_run0Rows.map Grid.ofRows
private theorem box30493_5_gram94_run0_eq : (box30493_5_gram93_left.bind (run row30493Orientation.signs 32 0x81a6a186618581658653637276b1a6b086b061b0b8a081baa1b7a07671b5b1a4a6b3a78376b1a3b1b061a061a041a6b071203120b410a3b8b075b1a4a1b3a083807361532153a0414031a680b480b860b560b1608720312084baa3b8b496a185b975b375b075a5b39783a0838073b853985381536153215398327632b860b56081607650872031206410a3b8b375b175b07580739563875386536153215363526052753270325032)) = box30493_5_gram94_run0 := by decide +kernel

private def box30493_5_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram94_run0.bind (run row30493Orientation.signs 32 0x81a6a186618581658653637276b1a6b086b061b0b8a081baa1b7a07671b5b1a4a6b3a78376b1a3b1b061a061a041a6b071203120b410a3b8b075b1a4a1b3a083807361532153a0414031a680b480b860b560b1608720312084baa3b8b496a185b975b375b075a5b3))).map Grid.toRows)
private def box30493_5_gram94_run32 : Option (Grid 12) := box30493_5_gram94_run32Rows.map Grid.ofRows
private theorem box30493_5_gram94_run32_eq : (box30493_5_gram94_run0.bind (run row30493Orientation.signs 32 0x81a6a186618581658653637276b1a6b086b061b0b8a081baa1b7a07671b5b1a4a6b3a78376b1a3b1b061a061a041a6b071203120b410a3b8b075b1a4a1b3a083807361532153a0414031a680b480b860b560b1608720312084baa3b8b496a185b975b375b075a5b3)) = box30493_5_gram94_run32 := by decide +kernel

private def box30493_5_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram94_run32.bind (run row30493Orientation.signs 20 0x81a6a186618581658653637276b1a6b086b061b0b8a081baa1b7a07671b5b1a4a6b3a78376b1a3b1))).map Grid.toRows)
private def box30493_5_gram94_run64 : Option (Grid 12) := box30493_5_gram94_run64Rows.map Grid.ofRows
private theorem box30493_5_gram94_run64_eq : (box30493_5_gram94_run32.bind (run row30493Orientation.signs 20 0x81a6a186618581658653637276b1a6b086b061b0b8a081baa1b7a07671b5b1a4a6b3a78376b1a3b1)) = box30493_5_gram94_run64 := by decide +kernel

private theorem box30493_5_gram94_run : box30493_5_gram93_left.bind (run row30493Orientation.signs 84 0x81a6a186618581658653637276b1a6b086b061b0b8a081baa1b7a07671b5b1a4a6b3a78376b1a3b1b061a061a041a6b071203120b410a3b8b075b1a4a1b3a083807361532153a0414031a680b480b860b560b1608720312084baa3b8b496a185b975b375b075a5b39783a0838073b853985381536153215398327632b860b56081607650872031206410a3b8b375b175b07580739563875386536153215363526052753270325032) = box30493_5_gram94_run64 :=
  run_from_eq row30493Orientation.signs 32 52 0x81a6a186618581658653637276b1a6b086b061b0b8a081baa1b7a07671b5b1a4a6b3a78376b1a3b1b061a061a041a6b071203120b410a3b8b075b1a4a1b3a083807361532153a0414031a680b480b860b560b1608720312084baa3b8b496a185b975b375b075a5b39783a0838073b853985381536153215398327632b860b56081607650872031206410a3b8b375b175b07580739563875386536153215363526052753270325032 box30493_5_gram94_run0_eq (run_from_eq row30493Orientation.signs 32 20 0x81a6a186618581658653637276b1a6b086b061b0b8a081baa1b7a07671b5b1a4a6b3a78376b1a3b1b061a061a041a6b071203120b410a3b8b075b1a4a1b3a083807361532153a0414031a680b480b860b560b1608720312084baa3b8b496a185b975b375b075a5b3 box30493_5_gram94_run32_eq (box30493_5_gram94_run64_eq))

def box30493_5_gram94 : Tree 12 := .close 84 0x81a6a186618581658653637276b1a6b086b061b0b8a081baa1b7a07671b5b1a4a6b3a78376b1a3b1b061a061a041a6b071203120b410a3b8b075b1a4a1b3a083807361532153a0414031a680b480b860b560b1608720312084baa3b8b496a185b975b375b075a5b39783a0838073b853985381536153215398327632b860b56081607650872031206410a3b8b375b175b07580739563875386536153215363526052753270325032
private theorem box30493_5_gram94_checked : box30493_5_gram94.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram93_left = true :=
  Tree.checkToFrom_close_eq box30493_5_gram94_run (by decide +kernel)

private def box30493_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram93_right.bind (run row30493Orientation.signs 32 0x81baa1b4a1b38173b163b8536153637276b1b371b531b41071b5b1a4a1b3b480b860b56084baa3b8b1a8b496a185b975b375b075a5b39783817380739853b860b560b160816086506410a3b86072763295714031b86086507650872071203120b375b07580738753215363526052983295327532703250322130))).map Grid.toRows)
private def box30493_5_gram95_run0 : Option (Grid 12) := box30493_5_gram95_run0Rows.map Grid.ofRows
private theorem box30493_5_gram95_run0_eq : (box30493_5_gram93_right.bind (run row30493Orientation.signs 32 0x81baa1b4a1b38173b163b8536153637276b1b371b531b41071b5b1a4a1b3b480b860b56084baa3b8b1a8b496a185b975b375b075a5b39783817380739853b860b560b160816086506410a3b86072763295714031b86086507650872071203120b375b07580738753215363526052983295327532703250322130)) = box30493_5_gram95_run0 := by decide +kernel

private def box30493_5_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram95_run0.bind (run row30493Orientation.signs 29 0x81baa1b4a1b38173b163b8536153637276b1b371b531b41071b5b1a4a1b3b480b860b56084baa3b8b1a8b496a185b975b375b075a5b397838173))).map Grid.toRows)
private def box30493_5_gram95_run32 : Option (Grid 12) := box30493_5_gram95_run32Rows.map Grid.ofRows
private theorem box30493_5_gram95_run32_eq : (box30493_5_gram95_run0.bind (run row30493Orientation.signs 29 0x81baa1b4a1b38173b163b8536153637276b1b371b531b41071b5b1a4a1b3b480b860b56084baa3b8b1a8b496a185b975b375b075a5b397838173)) = box30493_5_gram95_run32 := by decide +kernel

private theorem box30493_5_gram95_run : box30493_5_gram93_right.bind (run row30493Orientation.signs 61 0x81baa1b4a1b38173b163b8536153637276b1b371b531b41071b5b1a4a1b3b480b860b56084baa3b8b1a8b496a185b975b375b075a5b39783817380739853b860b560b160816086506410a3b86072763295714031b86086507650872071203120b375b07580738753215363526052983295327532703250322130) = box30493_5_gram95_run32 :=
  run_from_eq row30493Orientation.signs 32 29 0x81baa1b4a1b38173b163b8536153637276b1b371b531b41071b5b1a4a1b3b480b860b56084baa3b8b1a8b496a185b975b375b075a5b39783817380739853b860b560b160816086506410a3b86072763295714031b86086507650872071203120b375b07580738753215363526052983295327532703250322130 box30493_5_gram95_run0_eq (box30493_5_gram95_run32_eq)

def box30493_5_gram95 : Tree 12 := .close 61 0x81baa1b4a1b38173b163b8536153637276b1b371b531b41071b5b1a4a1b3b480b860b56084baa3b8b1a8b496a185b975b375b075a5b39783817380739853b860b560b160816086506410a3b86072763295714031b86086507650872071203120b375b07580738753215363526052983295327532703250322130
private theorem box30493_5_gram95_checked : box30493_5_gram95.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram93_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram95_run (by decide +kernel)

def box30493_5_gram93 : Tree 12 := .split 10 0xb853403187203120b37550737153215395327532 2 3 (106649621898197) box30493_5_gram94 box30493_5_gram95
private theorem box30493_5_gram93_checked : box30493_5_gram93.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram92_left = true :=
  Tree.checkToFrom_split_eq box30493_5_gram93_run box30493_5_gram93_left_eq box30493_5_gram93_right_eq box30493_5_gram94_checked box30493_5_gram95_checked

private def box30493_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram92_right.bind (run row30493Orientation.signs 32 0xb0a8a061a6b0b860a0b8b0a8a063b061a061a6b0b8a0a3b8b1a4a083b8a0a3b8b496a061a6b0b8a06410a073a0414031a1b3a783a3b143b1b061b1a4a1b3b4966410a3b8a185a5b3b953b853b153615340514031a68081603120a3b8b375b07580739563b85387538653215363526052753250328720))).map Grid.toRows)
private def box30493_5_gram96_run0 : Option (Grid 12) := box30493_5_gram96_run0Rows.map Grid.ofRows
private theorem box30493_5_gram96_run0_eq : (box30493_5_gram92_right.bind (run row30493Orientation.signs 32 0xb0a8a061a6b0b860a0b8b0a8a063b061a061a6b0b8a0a3b8b1a4a083b8a0a3b8b496a061a6b0b8a06410a073a0414031a1b3a783a3b143b1b061b1a4a1b3b4966410a3b8a185a5b3b953b853b153615340514031a68081603120a3b8b375b07580739563b85387538653215363526052753250328720)) = box30493_5_gram96_run0 := by decide +kernel

private def box30493_5_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_5_gram96_run0.bind (run row30493Orientation.signs 27 0xb0a8a061a6b0b860a0b8b0a8a063b061a061a6b0b8a0a3b8b1a4a083b8a0a3b8b496a061a6b0b8a06410a073a0414031a1b3a783a3b1))).map Grid.toRows)
private def box30493_5_gram96_run32 : Option (Grid 12) := box30493_5_gram96_run32Rows.map Grid.ofRows
private theorem box30493_5_gram96_run32_eq : (box30493_5_gram96_run0.bind (run row30493Orientation.signs 27 0xb0a8a061a6b0b860a0b8b0a8a063b061a061a6b0b8a0a3b8b1a4a083b8a0a3b8b496a061a6b0b8a06410a073a0414031a1b3a783a3b1)) = box30493_5_gram96_run32 := by decide +kernel

private theorem box30493_5_gram96_run : box30493_5_gram92_right.bind (run row30493Orientation.signs 59 0xb0a8a061a6b0b860a0b8b0a8a063b061a061a6b0b8a0a3b8b1a4a083b8a0a3b8b496a061a6b0b8a06410a073a0414031a1b3a783a3b143b1b061b1a4a1b3b4966410a3b8a185a5b3b953b853b153615340514031a68081603120a3b8b375b07580739563b85387538653215363526052753250328720) = box30493_5_gram96_run32 :=
  run_from_eq row30493Orientation.signs 32 27 0xb0a8a061a6b0b860a0b8b0a8a063b061a061a6b0b8a0a3b8b1a4a083b8a0a3b8b496a061a6b0b8a06410a073a0414031a1b3a783a3b143b1b061b1a4a1b3b4966410a3b8a185a5b3b953b853b153615340514031a68081603120a3b8b375b07580739563b85387538653215363526052753250328720 box30493_5_gram96_run0_eq (box30493_5_gram96_run32_eq)

def box30493_5_gram96 : Tree 12 := .close 59 0xb0a8a061a6b0b860a0b8b0a8a063b061a061a6b0b8a0a3b8b1a4a083b8a0a3b8b496a061a6b0b8a06410a073a0414031a1b3a783a3b143b1b061b1a4a1b3b4966410a3b8a185a5b3b953b853b153615340514031a68081603120a3b8b375b07580739563b85387538653215363526052753250328720
private theorem box30493_5_gram96_checked : box30493_5_gram96.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram92_right = true :=
  Tree.checkToFrom_close_eq box30493_5_gram96_run (by decide +kernel)

def box30493_5_gram92 : Tree 12 := .split 6 0x3120b3752153953270322130 3 5 (-77427599344694) box30493_5_gram93 box30493_5_gram96
private theorem box30493_5_gram92_checked : box30493_5_gram92.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram84_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram92_run box30493_5_gram92_left_eq box30493_5_gram92_right_eq box30493_5_gram93_checked box30493_5_gram96_checked

def box30493_5_gram84 : Tree 12 := .split 0 0x0 2 3 (100805217387496) box30493_5_gram85 box30493_5_gram92
theorem box30493_5_gram84_checked : box30493_5_gram84.checkToFrom row30493Orientation.signs (fun _ => false) box30493_5_gram70_right = true :=
  Tree.checkToFrom_split_eq box30493_5_gram84_run box30493_5_gram84_left_eq box30493_5_gram84_right_eq box30493_5_gram85_checked box30493_5_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
