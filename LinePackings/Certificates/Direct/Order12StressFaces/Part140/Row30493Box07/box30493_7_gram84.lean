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
private theorem box30493_7_gram84_run : box30493_7_gram74_right.bind (run row30493Orientation.signs 0 0x0) = box30493_7_gram74_right :=
  run_from_zero row30493Orientation.signs 0 box30493_7_gram74_right

private def box30493_7_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram74_right 0 0 2 3 (102345187875803) false).map Grid.toRows)
private def box30493_7_gram84_left : Option (Grid 12) := box30493_7_gram84_leftRows.map Grid.ofRows
private theorem box30493_7_gram84_left_eq : splitChild? row30493Orientation.signs box30493_7_gram74_right 0 0 2 3 (102345187875803) false = box30493_7_gram84_left := by decide +kernel

private def box30493_7_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram74_right 0 0 2 3 (102345187875803) true).map Grid.toRows)
private def box30493_7_gram84_right : Option (Grid 12) := box30493_7_gram84_rightRows.map Grid.ofRows
private theorem box30493_7_gram84_right_eq : splitChild? row30493Orientation.signs box30493_7_gram74_right 0 0 2 3 (102345187875803) true = box30493_7_gram84_right := by decide +kernel

private def box30493_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram84_left.bind (run row30493Orientation.signs 2 0x87207032))).map Grid.toRows)
private def box30493_7_gram85_run0 : Option (Grid 12) := box30493_7_gram85_run0Rows.map Grid.ofRows
private theorem box30493_7_gram85_run0_eq : (box30493_7_gram84_left.bind (run row30493Orientation.signs 2 0x87207032)) = box30493_7_gram85_run0 := by decide +kernel

private theorem box30493_7_gram85_run : box30493_7_gram84_left.bind (run row30493Orientation.signs 2 0x87207032) = box30493_7_gram85_run0 :=
  box30493_7_gram85_run0_eq

private def box30493_7_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram85_run0 0 0 3 5 (-79145591760654) false).map Grid.toRows)
private def box30493_7_gram85_left : Option (Grid 12) := box30493_7_gram85_leftRows.map Grid.ofRows
private theorem box30493_7_gram85_left_eq : splitChild? row30493Orientation.signs box30493_7_gram85_run0 0 0 3 5 (-79145591760654) false = box30493_7_gram85_left := by decide +kernel

private def box30493_7_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram85_run0 0 0 3 5 (-79145591760654) true).map Grid.toRows)
private def box30493_7_gram85_right : Option (Grid 12) := box30493_7_gram85_rightRows.map Grid.ofRows
private theorem box30493_7_gram85_right_eq : splitChild? row30493Orientation.signs box30493_7_gram85_run0 0 0 3 5 (-79145591760654) true = box30493_7_gram85_right := by decide +kernel

private def box30493_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram85_left.bind (run row30493Orientation.signs 5 0xb8532153b375b1537532))).map Grid.toRows)
private def box30493_7_gram86_run0 : Option (Grid 12) := box30493_7_gram86_run0Rows.map Grid.ofRows
private theorem box30493_7_gram86_run0_eq : (box30493_7_gram85_left.bind (run row30493Orientation.signs 5 0xb8532153b375b1537532)) = box30493_7_gram86_run0 := by decide +kernel

private theorem box30493_7_gram86_run : box30493_7_gram85_left.bind (run row30493Orientation.signs 5 0xb8532153b375b1537532) = box30493_7_gram86_run0 :=
  box30493_7_gram86_run0_eq

private def box30493_7_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram86_run0 0 0 2 3 (96545288847015) false).map Grid.toRows)
private def box30493_7_gram86_left : Option (Grid 12) := box30493_7_gram86_leftRows.map Grid.ofRows
private theorem box30493_7_gram86_left_eq : splitChild? row30493Orientation.signs box30493_7_gram86_run0 0 0 2 3 (96545288847015) false = box30493_7_gram86_left := by decide +kernel

private def box30493_7_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram86_run0 0 0 2 3 (96545288847015) true).map Grid.toRows)
private def box30493_7_gram86_right : Option (Grid 12) := box30493_7_gram86_rightRows.map Grid.ofRows
private theorem box30493_7_gram86_right_eq : splitChild? row30493Orientation.signs box30493_7_gram86_run0 0 0 2 3 (96545288847015) true = box30493_7_gram86_right := by decide +kernel

private def box30493_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram86_left.bind (run row30493Orientation.signs 32 0xb8a0b860b0a8b075a061a6b0b860b560a0b8b0a8a063a061a6b0b8a0a3b8a076a061a6b0b8a0a760a061a6b0a083a041a680a1b340313120a3b8a185a5b3b860b160816076502150a3b8b375b075768380738753865363526052753270325032))).map Grid.toRows)
private def box30493_7_gram87_run0 : Option (Grid 12) := box30493_7_gram87_run0Rows.map Grid.ofRows
private theorem box30493_7_gram87_run0_eq : (box30493_7_gram86_left.bind (run row30493Orientation.signs 32 0xb8a0b860b0a8b075a061a6b0b860b560a0b8b0a8a063a061a6b0b8a0a3b8a076a061a6b0b8a0a760a061a6b0a083a041a680a1b340313120a3b8a185a5b3b860b160816076502150a3b8b375b075768380738753865363526052753270325032)) = box30493_7_gram87_run0 := by decide +kernel

private def box30493_7_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram87_run0.bind (run row30493Orientation.signs 16 0xb8a0b860b0a8b075a061a6b0b860b560a0b8b0a8a063a061a6b0b8a0a3b8a076))).map Grid.toRows)
private def box30493_7_gram87_run32 : Option (Grid 12) := box30493_7_gram87_run32Rows.map Grid.ofRows
private theorem box30493_7_gram87_run32_eq : (box30493_7_gram87_run0.bind (run row30493Orientation.signs 16 0xb8a0b860b0a8b075a061a6b0b860b560a0b8b0a8a063a061a6b0b8a0a3b8a076)) = box30493_7_gram87_run32 := by decide +kernel

private theorem box30493_7_gram87_run : box30493_7_gram86_left.bind (run row30493Orientation.signs 48 0xb8a0b860b0a8b075a061a6b0b860b560a0b8b0a8a063a061a6b0b8a0a3b8a076a061a6b0b8a0a760a061a6b0a083a041a680a1b340313120a3b8a185a5b3b860b160816076502150a3b8b375b075768380738753865363526052753270325032) = box30493_7_gram87_run32 :=
  run_from_eq row30493Orientation.signs 32 16 0xb8a0b860b0a8b075a061a6b0b860b560a0b8b0a8a063a061a6b0b8a0a3b8a076a061a6b0b8a0a760a061a6b0a083a041a680a1b340313120a3b8a185a5b3b860b160816076502150a3b8b375b075768380738753865363526052753270325032 box30493_7_gram87_run0_eq (box30493_7_gram87_run32_eq)

def box30493_7_gram87 : Tree 12 := .close 48 0xb8a0b860b0a8b075a061a6b0b860b560a0b8b0a8a063a061a6b0b8a0a3b8a076a061a6b0b8a0a760a061a6b0a083a041a680a1b340313120a3b8a185a5b3b860b160816076502150a3b8b375b075768380738753865363526052753270325032
private theorem box30493_7_gram87_checked : box30493_7_gram87.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram86_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram87_run (by decide +kernel)

private def box30493_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram86_right.bind (run row30493Orientation.signs 32 0xa0b6b0a6b075a061a6b0a680b560a0b8b0a8a086a063a061a6b0b8a0a3b8a076a063a761a061a6b0b8a0a063a041a6b0a3b8b075a1b3b8a0a0414031a680b860b560b16071203120b375b075a7b3a1b3a0832153b560b1603120a3b8a185b375b075a5b38073b853215387327632b860b560816076503120a3b8b375b07580738753865382532153635260527532703250323120))).map Grid.toRows)
private def box30493_7_gram88_run0 : Option (Grid 12) := box30493_7_gram88_run0Rows.map Grid.ofRows
private theorem box30493_7_gram88_run0_eq : (box30493_7_gram86_right.bind (run row30493Orientation.signs 32 0xa0b6b0a6b075a061a6b0a680b560a0b8b0a8a086a063a061a6b0b8a0a3b8a076a063a761a061a6b0b8a0a063a041a6b0a3b8b075a1b3b8a0a0414031a680b860b560b16071203120b375b075a7b3a1b3a0832153b560b1603120a3b8a185b375b075a5b38073b853215387327632b860b560816076503120a3b8b375b07580738753865382532153635260527532703250323120)) = box30493_7_gram88_run0 := by decide +kernel

private def box30493_7_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram88_run0.bind (run row30493Orientation.signs 32 0xa0b6b0a6b075a061a6b0a680b560a0b8b0a8a086a063a061a6b0b8a0a3b8a076a063a761a061a6b0b8a0a063a041a6b0a3b8b075a1b3b8a0a0414031a680b860b560b16071203120b375b075a7b3a1b3a0832153))).map Grid.toRows)
private def box30493_7_gram88_run32 : Option (Grid 12) := box30493_7_gram88_run32Rows.map Grid.ofRows
private theorem box30493_7_gram88_run32_eq : (box30493_7_gram88_run0.bind (run row30493Orientation.signs 32 0xa0b6b0a6b075a061a6b0a680b560a0b8b0a8a086a063a061a6b0b8a0a3b8a076a063a761a061a6b0b8a0a063a041a6b0a3b8b075a1b3b8a0a0414031a680b860b560b16071203120b375b075a7b3a1b3a0832153)) = box30493_7_gram88_run32 := by decide +kernel

private def box30493_7_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram88_run32.bind (run row30493Orientation.signs 10 0xa0b6b0a6b075a061a6b0a680b560a0b8b0a8a086))).map Grid.toRows)
private def box30493_7_gram88_run64 : Option (Grid 12) := box30493_7_gram88_run64Rows.map Grid.ofRows
private theorem box30493_7_gram88_run64_eq : (box30493_7_gram88_run32.bind (run row30493Orientation.signs 10 0xa0b6b0a6b075a061a6b0a680b560a0b8b0a8a086)) = box30493_7_gram88_run64 := by decide +kernel

private theorem box30493_7_gram88_run : box30493_7_gram86_right.bind (run row30493Orientation.signs 74 0xa0b6b0a6b075a061a6b0a680b560a0b8b0a8a086a063a061a6b0b8a0a3b8a076a063a761a061a6b0b8a0a063a041a6b0a3b8b075a1b3b8a0a0414031a680b860b560b16071203120b375b075a7b3a1b3a0832153b560b1603120a3b8a185b375b075a5b38073b853215387327632b860b560816076503120a3b8b375b07580738753865382532153635260527532703250323120) = box30493_7_gram88_run64 :=
  run_from_eq row30493Orientation.signs 32 42 0xa0b6b0a6b075a061a6b0a680b560a0b8b0a8a086a063a061a6b0b8a0a3b8a076a063a761a061a6b0b8a0a063a041a6b0a3b8b075a1b3b8a0a0414031a680b860b560b16071203120b375b075a7b3a1b3a0832153b560b1603120a3b8a185b375b075a5b38073b853215387327632b860b560816076503120a3b8b375b07580738753865382532153635260527532703250323120 box30493_7_gram88_run0_eq (run_from_eq row30493Orientation.signs 32 10 0xa0b6b0a6b075a061a6b0a680b560a0b8b0a8a086a063a061a6b0b8a0a3b8a076a063a761a061a6b0b8a0a063a041a6b0a3b8b075a1b3b8a0a0414031a680b860b560b16071203120b375b075a7b3a1b3a0832153 box30493_7_gram88_run32_eq (box30493_7_gram88_run64_eq))

def box30493_7_gram88 : Tree 12 := .close 74 0xa0b6b0a6b075a061a6b0a680b560a0b8b0a8a086a063a061a6b0b8a0a3b8a076a063a761a061a6b0b8a0a063a041a6b0a3b8b075a1b3b8a0a0414031a680b860b560b16071203120b375b075a7b3a1b3a0832153b560b1603120a3b8a185b375b075a5b38073b853215387327632b860b560816076503120a3b8b375b07580738753865382532153635260527532703250323120
private theorem box30493_7_gram88_checked : box30493_7_gram88.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram86_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram88_run (by decide +kernel)

def box30493_7_gram86 : Tree 12 := .split 5 0xb8532153b375b1537532 2 3 (96545288847015) box30493_7_gram87 box30493_7_gram88
private theorem box30493_7_gram86_checked : box30493_7_gram86.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram85_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram86_run box30493_7_gram86_left_eq box30493_7_gram86_right_eq box30493_7_gram87_checked box30493_7_gram88_checked

private def box30493_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram85_right.bind (run row30493Orientation.signs 24 0xa1b3a185b175a5b37120a3b8b85321539832405181603120b3758073875386534253b153715321536352605275325032))).map Grid.toRows)
private def box30493_7_gram89_run0 : Option (Grid 12) := box30493_7_gram89_run0Rows.map Grid.ofRows
private theorem box30493_7_gram89_run0_eq : (box30493_7_gram85_right.bind (run row30493Orientation.signs 24 0xa1b3a185b175a5b37120a3b8b85321539832405181603120b3758073875386534253b153715321536352605275325032)) = box30493_7_gram89_run0 := by decide +kernel

private theorem box30493_7_gram89_run : box30493_7_gram85_right.bind (run row30493Orientation.signs 24 0xa1b3a185b175a5b37120a3b8b85321539832405181603120b3758073875386534253b153715321536352605275325032) = box30493_7_gram89_run0 :=
  box30493_7_gram89_run0_eq

private def box30493_7_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram89_run0 0 0 2 3 (96545288847015) false).map Grid.toRows)
private def box30493_7_gram89_left : Option (Grid 12) := box30493_7_gram89_leftRows.map Grid.ofRows
private theorem box30493_7_gram89_left_eq : splitChild? row30493Orientation.signs box30493_7_gram89_run0 0 0 2 3 (96545288847015) false = box30493_7_gram89_left := by decide +kernel

private def box30493_7_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram89_run0 0 0 2 3 (96545288847015) true).map Grid.toRows)
private def box30493_7_gram89_right : Option (Grid 12) := box30493_7_gram89_rightRows.map Grid.ofRows
private theorem box30493_7_gram89_right_eq : splitChild? row30493Orientation.signs box30493_7_gram89_run0 0 0 2 3 (96545288847015) true = box30493_7_gram89_right := by decide +kernel

private def box30493_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram89_left.bind (run row30493Orientation.signs 32 0x605464934392605254717451425140515041218071606410421043ba81ba40baa3b8a0b85497b496928674b571b5749563856185b975b375b0758265b1a47683b583b4534392a38243825471a061a6b086b0b8a0a280b860a160745064105410421074ba40baa0b8b0a8b481a061a6b0b8a0a780a76084baa076b1a4a761a061b431a6b0a076b1756175b194a6b34382a761a061a041a6b0a680816071203120b49691756175a7b3a2b3a1b3a0832153a0414031716081207120312064104210a3b8a1b397838073b953b8539853b153615321538732763240514031b86021503120a3b892b6b975b375b175b0759563875386537653b2538253215363526052753270325032))).map Grid.toRows)
private def box30493_7_gram90_run0 : Option (Grid 12) := box30493_7_gram90_run0Rows.map Grid.ofRows
private theorem box30493_7_gram90_run0_eq : (box30493_7_gram89_left.bind (run row30493Orientation.signs 32 0x605464934392605254717451425140515041218071606410421043ba81ba40baa3b8a0b85497b496928674b571b5749563856185b975b375b0758265b1a47683b583b4534392a38243825471a061a6b086b0b8a0a280b860a160745064105410421074ba40baa0b8b0a8b481a061a6b0b8a0a780a76084baa076b1a4a761a061b431a6b0a076b1756175b194a6b34382a761a061a041a6b0a680816071203120b49691756175a7b3a2b3a1b3a0832153a0414031716081207120312064104210a3b8a1b397838073b953b8539853b153615321538732763240514031b86021503120a3b892b6b975b375b175b0759563875386537653b2538253215363526052753270325032)) = box30493_7_gram90_run0 := by decide +kernel

private def box30493_7_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram90_run0.bind (run row30493Orientation.signs 32 0x605464934392605254717451425140515041218071606410421043ba81ba40baa3b8a0b85497b496928674b571b5749563856185b975b375b0758265b1a47683b583b4534392a38243825471a061a6b086b0b8a0a280b860a160745064105410421074ba40baa0b8b0a8b481a061a6b0b8a0a780a76084baa076b1a4a761a061b431a6b0a076b1756175b194a6b34382a761a061a041a6b0a680816071203120b49691756175a7b3a2b3a1b3a0832153a0414031716081207120312064104210a3b8a1b39783))).map Grid.toRows)
private def box30493_7_gram90_run32 : Option (Grid 12) := box30493_7_gram90_run32Rows.map Grid.ofRows
private theorem box30493_7_gram90_run32_eq : (box30493_7_gram90_run0.bind (run row30493Orientation.signs 32 0x605464934392605254717451425140515041218071606410421043ba81ba40baa3b8a0b85497b496928674b571b5749563856185b975b375b0758265b1a47683b583b4534392a38243825471a061a6b086b0b8a0a280b860a160745064105410421074ba40baa0b8b0a8b481a061a6b0b8a0a780a76084baa076b1a4a761a061b431a6b0a076b1756175b194a6b34382a761a061a041a6b0a680816071203120b49691756175a7b3a2b3a1b3a0832153a0414031716081207120312064104210a3b8a1b39783)) = box30493_7_gram90_run32 := by decide +kernel

private def box30493_7_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram90_run32.bind (run row30493Orientation.signs 32 0x605464934392605254717451425140515041218071606410421043ba81ba40baa3b8a0b85497b496928674b571b5749563856185b975b375b0758265b1a47683b583b4534392a38243825471a061a6b086b0b8a0a280b860a160745064105410421074ba40baa0b8b0a8b481a061a6b0b8a0a780a76084baa076b1a4a761a061b431a6b0a076))).map Grid.toRows)
private def box30493_7_gram90_run64 : Option (Grid 12) := box30493_7_gram90_run64Rows.map Grid.ofRows
private theorem box30493_7_gram90_run64_eq : (box30493_7_gram90_run32.bind (run row30493Orientation.signs 32 0x605464934392605254717451425140515041218071606410421043ba81ba40baa3b8a0b85497b496928674b571b5749563856185b975b375b0758265b1a47683b583b4534392a38243825471a061a6b086b0b8a0a280b860a160745064105410421074ba40baa0b8b0a8b481a061a6b0b8a0a780a76084baa076b1a4a761a061b431a6b0a076)) = box30493_7_gram90_run64 := by decide +kernel

private def box30493_7_gram90_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram90_run64.bind (run row30493Orientation.signs 32 0x605464934392605254717451425140515041218071606410421043ba81ba40baa3b8a0b85497b496928674b571b5749563856185b975b375b0758265b1a47683b583b4534392))).map Grid.toRows)
private def box30493_7_gram90_run96 : Option (Grid 12) := box30493_7_gram90_run96Rows.map Grid.ofRows
private theorem box30493_7_gram90_run96_eq : (box30493_7_gram90_run64.bind (run row30493Orientation.signs 32 0x605464934392605254717451425140515041218071606410421043ba81ba40baa3b8a0b85497b496928674b571b5749563856185b975b375b0758265b1a47683b583b4534392)) = box30493_7_gram90_run96 := by decide +kernel

private def box30493_7_gram90_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram90_run96.bind (run row30493Orientation.signs 3 0x605464934392))).map Grid.toRows)
private def box30493_7_gram90_run128 : Option (Grid 12) := box30493_7_gram90_run128Rows.map Grid.ofRows
private theorem box30493_7_gram90_run128_eq : (box30493_7_gram90_run96.bind (run row30493Orientation.signs 3 0x605464934392)) = box30493_7_gram90_run128 := by decide +kernel

private theorem box30493_7_gram90_run : box30493_7_gram89_left.bind (run row30493Orientation.signs 131 0x605464934392605254717451425140515041218071606410421043ba81ba40baa3b8a0b85497b496928674b571b5749563856185b975b375b0758265b1a47683b583b4534392a38243825471a061a6b086b0b8a0a280b860a160745064105410421074ba40baa0b8b0a8b481a061a6b0b8a0a780a76084baa076b1a4a761a061b431a6b0a076b1756175b194a6b34382a761a061a041a6b0a680816071203120b49691756175a7b3a2b3a1b3a0832153a0414031716081207120312064104210a3b8a1b397838073b953b8539853b153615321538732763240514031b86021503120a3b892b6b975b375b175b0759563875386537653b2538253215363526052753270325032) = box30493_7_gram90_run128 :=
  run_from_eq row30493Orientation.signs 32 99 0x605464934392605254717451425140515041218071606410421043ba81ba40baa3b8a0b85497b496928674b571b5749563856185b975b375b0758265b1a47683b583b4534392a38243825471a061a6b086b0b8a0a280b860a160745064105410421074ba40baa0b8b0a8b481a061a6b0b8a0a780a76084baa076b1a4a761a061b431a6b0a076b1756175b194a6b34382a761a061a041a6b0a680816071203120b49691756175a7b3a2b3a1b3a0832153a0414031716081207120312064104210a3b8a1b397838073b953b8539853b153615321538732763240514031b86021503120a3b892b6b975b375b175b0759563875386537653b2538253215363526052753270325032 box30493_7_gram90_run0_eq (run_from_eq row30493Orientation.signs 32 67 0x605464934392605254717451425140515041218071606410421043ba81ba40baa3b8a0b85497b496928674b571b5749563856185b975b375b0758265b1a47683b583b4534392a38243825471a061a6b086b0b8a0a280b860a160745064105410421074ba40baa0b8b0a8b481a061a6b0b8a0a780a76084baa076b1a4a761a061b431a6b0a076b1756175b194a6b34382a761a061a041a6b0a680816071203120b49691756175a7b3a2b3a1b3a0832153a0414031716081207120312064104210a3b8a1b39783 box30493_7_gram90_run32_eq (run_from_eq row30493Orientation.signs 32 35 0x605464934392605254717451425140515041218071606410421043ba81ba40baa3b8a0b85497b496928674b571b5749563856185b975b375b0758265b1a47683b583b4534392a38243825471a061a6b086b0b8a0a280b860a160745064105410421074ba40baa0b8b0a8b481a061a6b0b8a0a780a76084baa076b1a4a761a061b431a6b0a076 box30493_7_gram90_run64_eq (run_from_eq row30493Orientation.signs 32 3 0x605464934392605254717451425140515041218071606410421043ba81ba40baa3b8a0b85497b496928674b571b5749563856185b975b375b0758265b1a47683b583b4534392 box30493_7_gram90_run96_eq (box30493_7_gram90_run128_eq))))

def box30493_7_gram90 : Tree 12 := .close 131 0x605464934392605254717451425140515041218071606410421043ba81ba40baa3b8a0b85497b496928674b571b5749563856185b975b375b0758265b1a47683b583b4534392a38243825471a061a6b086b0b8a0a280b860a160745064105410421074ba40baa0b8b0a8b481a061a6b0b8a0a780a76084baa076b1a4a761a061b431a6b0a076b1756175b194a6b34382a761a061a041a6b0a680816071203120b49691756175a7b3a2b3a1b3a0832153a0414031716081207120312064104210a3b8a1b397838073b953b8539853b153615321538732763240514031b86021503120a3b892b6b975b375b175b0759563875386537653b2538253215363526052753270325032
private theorem box30493_7_gram90_checked : box30493_7_gram90.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram89_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram90_run (by decide +kernel)

private def box30493_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram89_right.bind (run row30493Orientation.signs 32 0xb8a0b860b0a8a061a6b0a0b8b0a8a087a076a761a061a6b0b8a0a076a083a761a061a041a760a6b3a1b3b853b1536153a6b0a68071203120a3b8b375b0757683a0838073875386537653215363526052753270325032a04140313120))).map Grid.toRows)
private def box30493_7_gram91_run0 : Option (Grid 12) := box30493_7_gram91_run0Rows.map Grid.ofRows
private theorem box30493_7_gram91_run0_eq : (box30493_7_gram89_right.bind (run row30493Orientation.signs 32 0xb8a0b860b0a8a061a6b0a0b8b0a8a087a076a761a061a6b0b8a0a076a083a761a061a041a760a6b3a1b3b853b1536153a6b0a68071203120a3b8b375b0757683a0838073875386537653215363526052753270325032a04140313120)) = box30493_7_gram91_run0 := by decide +kernel

private def box30493_7_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram91_run0.bind (run row30493Orientation.signs 14 0xb8a0b860b0a8a061a6b0a0b8b0a8a087a076a761a061a6b0b8a0a076))).map Grid.toRows)
private def box30493_7_gram91_run32 : Option (Grid 12) := box30493_7_gram91_run32Rows.map Grid.ofRows
private theorem box30493_7_gram91_run32_eq : (box30493_7_gram91_run0.bind (run row30493Orientation.signs 14 0xb8a0b860b0a8a061a6b0a0b8b0a8a087a076a761a061a6b0b8a0a076)) = box30493_7_gram91_run32 := by decide +kernel

private theorem box30493_7_gram91_run : box30493_7_gram89_right.bind (run row30493Orientation.signs 46 0xb8a0b860b0a8a061a6b0a0b8b0a8a087a076a761a061a6b0b8a0a076a083a761a061a041a760a6b3a1b3b853b1536153a6b0a68071203120a3b8b375b0757683a0838073875386537653215363526052753270325032a04140313120) = box30493_7_gram91_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0xb8a0b860b0a8a061a6b0a0b8b0a8a087a076a761a061a6b0b8a0a076a083a761a061a041a760a6b3a1b3b853b1536153a6b0a68071203120a3b8b375b0757683a0838073875386537653215363526052753270325032a04140313120 box30493_7_gram91_run0_eq (box30493_7_gram91_run32_eq)

def box30493_7_gram91 : Tree 12 := .close 46 0xb8a0b860b0a8a061a6b0a0b8b0a8a087a076a761a061a6b0b8a0a076a083a761a061a041a760a6b3a1b3b853b1536153a6b0a68071203120a3b8b375b0757683a0838073875386537653215363526052753270325032a04140313120
private theorem box30493_7_gram91_checked : box30493_7_gram91.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram89_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram91_run (by decide +kernel)

def box30493_7_gram89 : Tree 12 := .split 24 0xa1b3a185b175a5b37120a3b8b85321539832405181603120b3758073875386534253b153715321536352605275325032 2 3 (96545288847015) box30493_7_gram90 box30493_7_gram91
private theorem box30493_7_gram89_checked : box30493_7_gram89.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram85_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram89_run box30493_7_gram89_left_eq box30493_7_gram89_right_eq box30493_7_gram90_checked box30493_7_gram91_checked

def box30493_7_gram85 : Tree 12 := .split 2 0x87207032 3 5 (-79145591760654) box30493_7_gram86 box30493_7_gram89
private theorem box30493_7_gram85_checked : box30493_7_gram85.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram84_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram85_run box30493_7_gram85_left_eq box30493_7_gram85_right_eq box30493_7_gram86_checked box30493_7_gram89_checked

private def box30493_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram84_right.bind (run row30493Orientation.signs 9 0x816031208653215363529832953270322130))).map Grid.toRows)
private def box30493_7_gram92_run0 : Option (Grid 12) := box30493_7_gram92_run0Rows.map Grid.ofRows
private theorem box30493_7_gram92_run0_eq : (box30493_7_gram84_right.bind (run row30493Orientation.signs 9 0x816031208653215363529832953270322130)) = box30493_7_gram92_run0 := by decide +kernel

private theorem box30493_7_gram92_run : box30493_7_gram84_right.bind (run row30493Orientation.signs 9 0x816031208653215363529832953270322130) = box30493_7_gram92_run0 :=
  box30493_7_gram92_run0_eq

private def box30493_7_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram92_run0 0 0 3 5 (-79145591760654) false).map Grid.toRows)
private def box30493_7_gram92_left : Option (Grid 12) := box30493_7_gram92_leftRows.map Grid.ofRows
private theorem box30493_7_gram92_left_eq : splitChild? row30493Orientation.signs box30493_7_gram92_run0 0 0 3 5 (-79145591760654) false = box30493_7_gram92_left := by decide +kernel

private def box30493_7_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram92_run0 0 0 3 5 (-79145591760654) true).map Grid.toRows)
private def box30493_7_gram92_right : Option (Grid 12) := box30493_7_gram92_rightRows.map Grid.ofRows
private theorem box30493_7_gram92_right_eq : splitChild? row30493Orientation.signs box30493_7_gram92_run0 0 0 3 5 (-79145591760654) true = box30493_7_gram92_right := by decide +kernel

private def box30493_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram92_left.bind (run row30493Orientation.signs 19 0x872080738720807387208073872043108073875387627632312086537653b153215363529532))).map Grid.toRows)
private def box30493_7_gram93_run0 : Option (Grid 12) := box30493_7_gram93_run0Rows.map Grid.ofRows
private theorem box30493_7_gram93_run0_eq : (box30493_7_gram92_left.bind (run row30493Orientation.signs 19 0x872080738720807387208073872043108073875387627632312086537653b153215363529532)) = box30493_7_gram93_run0 := by decide +kernel

private theorem box30493_7_gram93_run : box30493_7_gram92_left.bind (run row30493Orientation.signs 19 0x872080738720807387208073872043108073875387627632312086537653b153215363529532) = box30493_7_gram93_run0 :=
  box30493_7_gram93_run0_eq

private def box30493_7_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram93_run0 0 0 2 3 (108145086904590) false).map Grid.toRows)
private def box30493_7_gram93_left : Option (Grid 12) := box30493_7_gram93_leftRows.map Grid.ofRows
private theorem box30493_7_gram93_left_eq : splitChild? row30493Orientation.signs box30493_7_gram93_run0 0 0 2 3 (108145086904590) false = box30493_7_gram93_left := by decide +kernel

private def box30493_7_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram93_run0 0 0 2 3 (108145086904590) true).map Grid.toRows)
private def box30493_7_gram93_right : Option (Grid 12) := box30493_7_gram93_rightRows.map Grid.ofRows
private theorem box30493_7_gram93_right_eq : splitChild? row30493Orientation.signs box30493_7_gram93_run0 0 0 2 3 (108145086904590) true = box30493_7_gram93_right := by decide +kernel

private def box30493_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram93_left.bind (run row30493Orientation.signs 32 0xa0b6b0a6a086b0756072756276b1b061a061a6b061b0a680b560b1a48073a063b061a061a6b08720b410a3b8b075b1a4a1b3a083a0414031b8a0a680b480b860b56084baa3b8b375b075a1b3a0834392a0414231b8a0b480b860b560b160865084baa3b8b375b075b1a4a1b3a0838073b853a041b860b560b1608650b4508720a3b8b375b075b1a4a1b38073b8535481b860b560b16081608650b4508720a3b8a185b375b075a5b381738073b85384924031b860b5608160865087204210a3b85497b375b075749397838073b85398538253439260727632957142314031b860b560865087207120b375b07582738073875343926072635276327532703250324231))).map Grid.toRows)
private def box30493_7_gram94_run0 : Option (Grid 12) := box30493_7_gram94_run0Rows.map Grid.ofRows
private theorem box30493_7_gram94_run0_eq : (box30493_7_gram93_left.bind (run row30493Orientation.signs 32 0xa0b6b0a6a086b0756072756276b1b061a061a6b061b0a680b560b1a48073a063b061a061a6b08720b410a3b8b075b1a4a1b3a083a0414031b8a0a680b480b860b56084baa3b8b375b075a1b3a0834392a0414231b8a0b480b860b560b160865084baa3b8b375b075b1a4a1b3a0838073b853a041b860b560b1608650b4508720a3b8b375b075b1a4a1b38073b8535481b860b560b16081608650b4508720a3b8a185b375b075a5b381738073b85384924031b860b5608160865087204210a3b85497b375b075749397838073b85398538253439260727632957142314031b860b560865087207120b375b07582738073875343926072635276327532703250324231)) = box30493_7_gram94_run0 := by decide +kernel

private def box30493_7_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram94_run0.bind (run row30493Orientation.signs 32 0xa0b6b0a6a086b0756072756276b1b061a061a6b061b0a680b560b1a48073a063b061a061a6b08720b410a3b8b075b1a4a1b3a083a0414031b8a0a680b480b860b56084baa3b8b375b075a1b3a0834392a0414231b8a0b480b860b560b160865084baa3b8b375b075b1a4a1b3a0838073b853a041b860b560b1608650b4508720a3b8b375b075b1a4a1b38073b8535481b860b560b16081608650b4508720a3b8a185b375b075a5b381738073b85384924031b860b5608160865087204210a3b85497))).map Grid.toRows)
private def box30493_7_gram94_run32 : Option (Grid 12) := box30493_7_gram94_run32Rows.map Grid.ofRows
private theorem box30493_7_gram94_run32_eq : (box30493_7_gram94_run0.bind (run row30493Orientation.signs 32 0xa0b6b0a6a086b0756072756276b1b061a061a6b061b0a680b560b1a48073a063b061a061a6b08720b410a3b8b075b1a4a1b3a083a0414031b8a0a680b480b860b56084baa3b8b375b075a1b3a0834392a0414231b8a0b480b860b560b160865084baa3b8b375b075b1a4a1b3a0838073b853a041b860b560b1608650b4508720a3b8b375b075b1a4a1b38073b8535481b860b560b16081608650b4508720a3b8a185b375b075a5b381738073b85384924031b860b5608160865087204210a3b85497)) = box30493_7_gram94_run32 := by decide +kernel

private def box30493_7_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram94_run32.bind (run row30493Orientation.signs 32 0xa0b6b0a6a086b0756072756276b1b061a061a6b061b0a680b560b1a48073a063b061a061a6b08720b410a3b8b075b1a4a1b3a083a0414031b8a0a680b480b860b56084baa3b8b375b075a1b3a0834392a0414231b8a0b480b860b560b160865084baa3b8b375b075b1a4a1b3a0838073b853a041b860b560b1608650b4508720a3b8))).map Grid.toRows)
private def box30493_7_gram94_run64 : Option (Grid 12) := box30493_7_gram94_run64Rows.map Grid.ofRows
private theorem box30493_7_gram94_run64_eq : (box30493_7_gram94_run32.bind (run row30493Orientation.signs 32 0xa0b6b0a6a086b0756072756276b1b061a061a6b061b0a680b560b1a48073a063b061a061a6b08720b410a3b8b075b1a4a1b3a083a0414031b8a0a680b480b860b56084baa3b8b375b075a1b3a0834392a0414231b8a0b480b860b560b160865084baa3b8b375b075b1a4a1b3a0838073b853a041b860b560b1608650b4508720a3b8)) = box30493_7_gram94_run64 := by decide +kernel

private def box30493_7_gram94_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram94_run64.bind (run row30493Orientation.signs 32 0xa0b6b0a6a086b0756072756276b1b061a061a6b061b0a680b560b1a48073a063b061a061a6b08720b410a3b8b075b1a4a1b3a083a0414031b8a0a680b480b860b560))).map Grid.toRows)
private def box30493_7_gram94_run96 : Option (Grid 12) := box30493_7_gram94_run96Rows.map Grid.ofRows
private theorem box30493_7_gram94_run96_eq : (box30493_7_gram94_run64.bind (run row30493Orientation.signs 32 0xa0b6b0a6a086b0756072756276b1b061a061a6b061b0a680b560b1a48073a063b061a061a6b08720b410a3b8b075b1a4a1b3a083a0414031b8a0a680b480b860b560)) = box30493_7_gram94_run96 := by decide +kernel

private def box30493_7_gram94_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram94_run96.bind (run row30493Orientation.signs 1 0xa0b6))).map Grid.toRows)
private def box30493_7_gram94_run128 : Option (Grid 12) := box30493_7_gram94_run128Rows.map Grid.ofRows
private theorem box30493_7_gram94_run128_eq : (box30493_7_gram94_run96.bind (run row30493Orientation.signs 1 0xa0b6)) = box30493_7_gram94_run128 := by decide +kernel

private theorem box30493_7_gram94_run : box30493_7_gram93_left.bind (run row30493Orientation.signs 129 0xa0b6b0a6a086b0756072756276b1b061a061a6b061b0a680b560b1a48073a063b061a061a6b08720b410a3b8b075b1a4a1b3a083a0414031b8a0a680b480b860b56084baa3b8b375b075a1b3a0834392a0414231b8a0b480b860b560b160865084baa3b8b375b075b1a4a1b3a0838073b853a041b860b560b1608650b4508720a3b8b375b075b1a4a1b38073b8535481b860b560b16081608650b4508720a3b8a185b375b075a5b381738073b85384924031b860b5608160865087204210a3b85497b375b075749397838073b85398538253439260727632957142314031b860b560865087207120b375b07582738073875343926072635276327532703250324231) = box30493_7_gram94_run128 :=
  run_from_eq row30493Orientation.signs 32 97 0xa0b6b0a6a086b0756072756276b1b061a061a6b061b0a680b560b1a48073a063b061a061a6b08720b410a3b8b075b1a4a1b3a083a0414031b8a0a680b480b860b56084baa3b8b375b075a1b3a0834392a0414231b8a0b480b860b560b160865084baa3b8b375b075b1a4a1b3a0838073b853a041b860b560b1608650b4508720a3b8b375b075b1a4a1b38073b8535481b860b560b16081608650b4508720a3b8a185b375b075a5b381738073b85384924031b860b5608160865087204210a3b85497b375b075749397838073b85398538253439260727632957142314031b860b560865087207120b375b07582738073875343926072635276327532703250324231 box30493_7_gram94_run0_eq (run_from_eq row30493Orientation.signs 32 65 0xa0b6b0a6a086b0756072756276b1b061a061a6b061b0a680b560b1a48073a063b061a061a6b08720b410a3b8b075b1a4a1b3a083a0414031b8a0a680b480b860b56084baa3b8b375b075a1b3a0834392a0414231b8a0b480b860b560b160865084baa3b8b375b075b1a4a1b3a0838073b853a041b860b560b1608650b4508720a3b8b375b075b1a4a1b38073b8535481b860b560b16081608650b4508720a3b8a185b375b075a5b381738073b85384924031b860b5608160865087204210a3b85497 box30493_7_gram94_run32_eq (run_from_eq row30493Orientation.signs 32 33 0xa0b6b0a6a086b0756072756276b1b061a061a6b061b0a680b560b1a48073a063b061a061a6b08720b410a3b8b075b1a4a1b3a083a0414031b8a0a680b480b860b56084baa3b8b375b075a1b3a0834392a0414231b8a0b480b860b560b160865084baa3b8b375b075b1a4a1b3a0838073b853a041b860b560b1608650b4508720a3b8 box30493_7_gram94_run64_eq (run_from_eq row30493Orientation.signs 32 1 0xa0b6b0a6a086b0756072756276b1b061a061a6b061b0a680b560b1a48073a063b061a061a6b08720b410a3b8b075b1a4a1b3a083a0414031b8a0a680b480b860b560 box30493_7_gram94_run96_eq (box30493_7_gram94_run128_eq))))

def box30493_7_gram94 : Tree 12 := .close 129 0xa0b6b0a6a086b0756072756276b1b061a061a6b061b0a680b560b1a48073a063b061a061a6b08720b410a3b8b075b1a4a1b3a083a0414031b8a0a680b480b860b56084baa3b8b375b075a1b3a0834392a0414231b8a0b480b860b560b160865084baa3b8b375b075b1a4a1b3a0838073b853a041b860b560b1608650b4508720a3b8b375b075b1a4a1b38073b8535481b860b560b16081608650b4508720a3b8a185b375b075a5b381738073b85384924031b860b5608160865087204210a3b85497b375b075749397838073b85398538253439260727632957142314031b860b560865087207120b375b07582738073875343926072635276327532703250324231
private theorem box30493_7_gram94_checked : box30493_7_gram94.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram93_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram94_run (by decide +kernel)

private def box30493_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram93_right.bind (run row30493Orientation.signs 32 0xa386a3b5b375a6b3a5b3a683a583b563a65386536372756276b1a3b1b371b361b53161b0b160a3b871b5b375b075b1a4b054a5b3a1b3b85354714031b480b860b560b1608650745084baa3b874b5b475b375b0758073b853749254314231b860b560865074507430872043105496b375b07580735073875343926072756276324231403187207120312064108073215343926072635276329532703250324231403121303120))).map Grid.toRows)
private def box30493_7_gram95_run0 : Option (Grid 12) := box30493_7_gram95_run0Rows.map Grid.ofRows
private theorem box30493_7_gram95_run0_eq : (box30493_7_gram93_right.bind (run row30493Orientation.signs 32 0xa386a3b5b375a6b3a5b3a683a583b563a65386536372756276b1a3b1b371b361b53161b0b160a3b871b5b375b075b1a4b054a5b3a1b3b85354714031b480b860b560b1608650745084baa3b874b5b475b375b0758073b853749254314231b860b560865074507430872043105496b375b07580735073875343926072756276324231403187207120312064108073215343926072635276329532703250324231403121303120)) = box30493_7_gram95_run0 := by decide +kernel

private def box30493_7_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram95_run0.bind (run row30493Orientation.signs 32 0xa386a3b5b375a6b3a5b3a683a583b563a65386536372756276b1a3b1b371b361b53161b0b160a3b871b5b375b075b1a4b054a5b3a1b3b85354714031b480b860b560b1608650745084baa3b874b5b475b375b0758073b853749254314231b860b56086507450))).map Grid.toRows)
private def box30493_7_gram95_run32 : Option (Grid 12) := box30493_7_gram95_run32Rows.map Grid.ofRows
private theorem box30493_7_gram95_run32_eq : (box30493_7_gram95_run0.bind (run row30493Orientation.signs 32 0xa386a3b5b375a6b3a5b3a683a583b563a65386536372756276b1a3b1b371b361b53161b0b160a3b871b5b375b075b1a4b054a5b3a1b3b85354714031b480b860b560b1608650745084baa3b874b5b475b375b0758073b853749254314231b860b56086507450)) = box30493_7_gram95_run32 := by decide +kernel

private def box30493_7_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram95_run32.bind (run row30493Orientation.signs 19 0xa386a3b5b375a6b3a5b3a683a583b563a65386536372756276b1a3b1b371b361b53161b0b160))).map Grid.toRows)
private def box30493_7_gram95_run64 : Option (Grid 12) := box30493_7_gram95_run64Rows.map Grid.ofRows
private theorem box30493_7_gram95_run64_eq : (box30493_7_gram95_run32.bind (run row30493Orientation.signs 19 0xa386a3b5b375a6b3a5b3a683a583b563a65386536372756276b1a3b1b371b361b53161b0b160)) = box30493_7_gram95_run64 := by decide +kernel

private theorem box30493_7_gram95_run : box30493_7_gram93_right.bind (run row30493Orientation.signs 83 0xa386a3b5b375a6b3a5b3a683a583b563a65386536372756276b1a3b1b371b361b53161b0b160a3b871b5b375b075b1a4b054a5b3a1b3b85354714031b480b860b560b1608650745084baa3b874b5b475b375b0758073b853749254314231b860b560865074507430872043105496b375b07580735073875343926072756276324231403187207120312064108073215343926072635276329532703250324231403121303120) = box30493_7_gram95_run64 :=
  run_from_eq row30493Orientation.signs 32 51 0xa386a3b5b375a6b3a5b3a683a583b563a65386536372756276b1a3b1b371b361b53161b0b160a3b871b5b375b075b1a4b054a5b3a1b3b85354714031b480b860b560b1608650745084baa3b874b5b475b375b0758073b853749254314231b860b560865074507430872043105496b375b07580735073875343926072756276324231403187207120312064108073215343926072635276329532703250324231403121303120 box30493_7_gram95_run0_eq (run_from_eq row30493Orientation.signs 32 19 0xa386a3b5b375a6b3a5b3a683a583b563a65386536372756276b1a3b1b371b361b53161b0b160a3b871b5b375b075b1a4b054a5b3a1b3b85354714031b480b860b560b1608650745084baa3b874b5b475b375b0758073b853749254314231b860b56086507450 box30493_7_gram95_run32_eq (box30493_7_gram95_run64_eq))

def box30493_7_gram95 : Tree 12 := .close 83 0xa386a3b5b375a6b3a5b3a683a583b563a65386536372756276b1a3b1b371b361b53161b0b160a3b871b5b375b075b1a4b054a5b3a1b3b85354714031b480b860b560b1608650745084baa3b874b5b475b375b0758073b853749254314231b860b560865074507430872043105496b375b07580735073875343926072756276324231403187207120312064108073215343926072635276329532703250324231403121303120
private theorem box30493_7_gram95_checked : box30493_7_gram95.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram93_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram95_run (by decide +kernel)

def box30493_7_gram93 : Tree 12 := .split 19 0x872080738720807387208073872043108073875387627632312086537653b153215363529532 2 3 (108145086904590) box30493_7_gram94 box30493_7_gram95
private theorem box30493_7_gram93_checked : box30493_7_gram93.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram92_left = true :=
  Tree.checkToFrom_split_eq box30493_7_gram93_run box30493_7_gram93_left_eq box30493_7_gram93_right_eq box30493_7_gram94_checked box30493_7_gram95_checked

private def box30493_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram92_right.bind (run row30493Orientation.signs 24 0x64104210a185a5b382538153615340313120a3b88273b85387532153875171203120b375815321536352605275325032))).map Grid.toRows)
private def box30493_7_gram96_run0 : Option (Grid 12) := box30493_7_gram96_run0Rows.map Grid.ofRows
private theorem box30493_7_gram96_run0_eq : (box30493_7_gram92_right.bind (run row30493Orientation.signs 24 0x64104210a185a5b382538153615340313120a3b88273b85387532153875171203120b375815321536352605275325032)) = box30493_7_gram96_run0 := by decide +kernel

private theorem box30493_7_gram96_run : box30493_7_gram92_right.bind (run row30493Orientation.signs 24 0x64104210a185a5b382538153615340313120a3b88273b85387532153875171203120b375815321536352605275325032) = box30493_7_gram96_run0 :=
  box30493_7_gram96_run0_eq

private def box30493_7_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram96_run0 0 0 2 3 (108145086904590) false).map Grid.toRows)
private def box30493_7_gram96_left : Option (Grid 12) := box30493_7_gram96_leftRows.map Grid.ofRows
private theorem box30493_7_gram96_left_eq : splitChild? row30493Orientation.signs box30493_7_gram96_run0 0 0 2 3 (108145086904590) false = box30493_7_gram96_left := by decide +kernel

private def box30493_7_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram96_run0 0 0 2 3 (108145086904590) true).map Grid.toRows)
private def box30493_7_gram96_right : Option (Grid 12) := box30493_7_gram96_rightRows.map Grid.ofRows
private theorem box30493_7_gram96_right_eq : splitChild? row30493Orientation.signs box30493_7_gram96_run0 0 0 2 3 (108145086904590) true = box30493_7_gram96_right := by decide +kernel

private def box30493_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram96_left.bind (run row30493Orientation.signs 32 0x81baa1b771b5b175b1a4a783756276b1a3b1b8a0b860b56081608120b41071b5b1a4b061a0417120b496b975b1a4a1b39783a08380739853b15361532153872031206410a3b8b496b975b375b07597838073986395638753865376536153215363526052753270325032))).map Grid.toRows)
private def box30493_7_gram97_run0 : Option (Grid 12) := box30493_7_gram97_run0Rows.map Grid.ofRows
private theorem box30493_7_gram97_run0_eq : (box30493_7_gram96_left.bind (run row30493Orientation.signs 32 0x81baa1b771b5b175b1a4a783756276b1a3b1b8a0b860b56081608120b41071b5b1a4b061a0417120b496b975b1a4a1b39783a08380739853b15361532153872031206410a3b8b496b975b375b07597838073986395638753865376536153215363526052753270325032)) = box30493_7_gram97_run0 := by decide +kernel

private def box30493_7_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram97_run0.bind (run row30493Orientation.signs 21 0x81baa1b771b5b175b1a4a783756276b1a3b1b8a0b860b56081608120b41071b5b1a4b061a0417120b496))).map Grid.toRows)
private def box30493_7_gram97_run32 : Option (Grid 12) := box30493_7_gram97_run32Rows.map Grid.ofRows
private theorem box30493_7_gram97_run32_eq : (box30493_7_gram97_run0.bind (run row30493Orientation.signs 21 0x81baa1b771b5b175b1a4a783756276b1a3b1b8a0b860b56081608120b41071b5b1a4b061a0417120b496)) = box30493_7_gram97_run32 := by decide +kernel

private theorem box30493_7_gram97_run : box30493_7_gram96_left.bind (run row30493Orientation.signs 53 0x81baa1b771b5b175b1a4a783756276b1a3b1b8a0b860b56081608120b41071b5b1a4b061a0417120b496b975b1a4a1b39783a08380739853b15361532153872031206410a3b8b496b975b375b07597838073986395638753865376536153215363526052753270325032) = box30493_7_gram97_run32 :=
  run_from_eq row30493Orientation.signs 32 21 0x81baa1b771b5b175b1a4a783756276b1a3b1b8a0b860b56081608120b41071b5b1a4b061a0417120b496b975b1a4a1b39783a08380739853b15361532153872031206410a3b8b496b975b375b07597838073986395638753865376536153215363526052753270325032 box30493_7_gram97_run0_eq (box30493_7_gram97_run32_eq)

def box30493_7_gram97 : Tree 12 := .close 53 0x81baa1b771b5b175b1a4a783756276b1a3b1b8a0b860b56081608120b41071b5b1a4b061a0417120b496b975b1a4a1b39783a08380739853b15361532153872031206410a3b8b496b975b375b07597838073986395638753865376536153215363526052753270325032
private theorem box30493_7_gram97_checked : box30493_7_gram97.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram96_left = true :=
  Tree.checkToFrom_close_eq box30493_7_gram97_run (by decide +kernel)

private def box30493_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram96_right.bind (run row30493Orientation.signs 32 0x10b6b1756175b0757165b1a461b3b5636072756276b163b1b371b361b0617631b41071b5b1a47120b410b1a4a1b3b153615321534031b480b45031205410a3b8b375b07580732153849263529832753270325032423140313120))).map Grid.toRows)
private def box30493_7_gram98_run0 : Option (Grid 12) := box30493_7_gram98_run0Rows.map Grid.ofRows
private theorem box30493_7_gram98_run0_eq : (box30493_7_gram96_right.bind (run row30493Orientation.signs 32 0x10b6b1756175b0757165b1a461b3b5636072756276b163b1b371b361b0617631b41071b5b1a47120b410b1a4a1b3b153615321534031b480b45031205410a3b8b375b07580732153849263529832753270325032423140313120)) = box30493_7_gram98_run0 := by decide +kernel

private def box30493_7_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram98_run0.bind (run row30493Orientation.signs 13 0x10b6b1756175b0757165b1a461b3b5636072756276b163b1b371))).map Grid.toRows)
private def box30493_7_gram98_run32 : Option (Grid 12) := box30493_7_gram98_run32Rows.map Grid.ofRows
private theorem box30493_7_gram98_run32_eq : (box30493_7_gram98_run0.bind (run row30493Orientation.signs 13 0x10b6b1756175b0757165b1a461b3b5636072756276b163b1b371)) = box30493_7_gram98_run32 := by decide +kernel

private theorem box30493_7_gram98_run : box30493_7_gram96_right.bind (run row30493Orientation.signs 45 0x10b6b1756175b0757165b1a461b3b5636072756276b163b1b371b361b0617631b41071b5b1a47120b410b1a4a1b3b153615321534031b480b45031205410a3b8b375b07580732153849263529832753270325032423140313120) = box30493_7_gram98_run32 :=
  run_from_eq row30493Orientation.signs 32 13 0x10b6b1756175b0757165b1a461b3b5636072756276b163b1b371b361b0617631b41071b5b1a47120b410b1a4a1b3b153615321534031b480b45031205410a3b8b375b07580732153849263529832753270325032423140313120 box30493_7_gram98_run0_eq (box30493_7_gram98_run32_eq)

def box30493_7_gram98 : Tree 12 := .close 45 0x10b6b1756175b0757165b1a461b3b5636072756276b163b1b371b361b0617631b41071b5b1a47120b410b1a4a1b3b153615321534031b480b45031205410a3b8b375b07580732153849263529832753270325032423140313120
private theorem box30493_7_gram98_checked : box30493_7_gram98.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram96_right = true :=
  Tree.checkToFrom_close_eq box30493_7_gram98_run (by decide +kernel)

def box30493_7_gram96 : Tree 12 := .split 24 0x64104210a185a5b382538153615340313120a3b88273b85387532153875171203120b375815321536352605275325032 2 3 (108145086904590) box30493_7_gram97 box30493_7_gram98
private theorem box30493_7_gram96_checked : box30493_7_gram96.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram92_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram96_run box30493_7_gram96_left_eq box30493_7_gram96_right_eq box30493_7_gram97_checked box30493_7_gram98_checked

def box30493_7_gram92 : Tree 12 := .split 9 0x816031208653215363529832953270322130 3 5 (-79145591760654) box30493_7_gram93 box30493_7_gram96
private theorem box30493_7_gram92_checked : box30493_7_gram92.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram84_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram92_run box30493_7_gram92_left_eq box30493_7_gram92_right_eq box30493_7_gram93_checked box30493_7_gram96_checked

def box30493_7_gram84 : Tree 12 := .split 0 0x0 2 3 (102345187875803) box30493_7_gram85 box30493_7_gram92
theorem box30493_7_gram84_checked : box30493_7_gram84.checkToFrom row30493Orientation.signs (fun _ => false) box30493_7_gram74_right = true :=
  Tree.checkToFrom_split_eq box30493_7_gram84_run box30493_7_gram84_left_eq box30493_7_gram84_right_eq box30493_7_gram85_checked box30493_7_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
