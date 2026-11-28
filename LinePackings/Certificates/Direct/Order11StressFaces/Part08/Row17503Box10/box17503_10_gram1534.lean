module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1533_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram1534_run0 : Option (Grid 11) := box17503_10_gram1534_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1534_run0_eq : (box17503_10_gram1533_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram1534_run0 := by decide +kernel

private theorem box17503_10_gram1534_run : box17503_10_gram1533_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram1534_run0 :=
  box17503_10_gram1534_run0_eq

private def box17503_10_gram1534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1534_run0 0 0 8 10 (-11066392646451) false).map Grid.toRows)
private def box17503_10_gram1534_left : Option (Grid 11) := box17503_10_gram1534_leftRows.map Grid.ofRows
private theorem box17503_10_gram1534_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1534_run0 0 0 8 10 (-11066392646451) false = box17503_10_gram1534_left := by decide +kernel

private def box17503_10_gram1534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1534_run0 0 0 8 10 (-11066392646451) true).map Grid.toRows)
private def box17503_10_gram1534_right : Option (Grid 11) := box17503_10_gram1534_rightRows.map Grid.ofRows
private theorem box17503_10_gram1534_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1534_run0 0 0 8 10 (-11066392646451) true = box17503_10_gram1534_right := by decide +kernel

private def box17503_10_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1534_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_10_gram1535_run0 : Option (Grid 11) := box17503_10_gram1535_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1535_run0_eq : (box17503_10_gram1534_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_10_gram1535_run0 := by decide +kernel

private theorem box17503_10_gram1535_run : box17503_10_gram1534_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_10_gram1535_run0 :=
  box17503_10_gram1535_run0_eq

private def box17503_10_gram1535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1535_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram1535_left : Option (Grid 11) := box17503_10_gram1535_leftRows.map Grid.ofRows
private theorem box17503_10_gram1535_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1535_run0 0 0 1 10 (136319630653016) false = box17503_10_gram1535_left := by decide +kernel

private def box17503_10_gram1535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1535_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram1535_right : Option (Grid 11) := box17503_10_gram1535_rightRows.map Grid.ofRows
private theorem box17503_10_gram1535_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1535_run0 0 0 1 10 (136319630653016) true = box17503_10_gram1535_right := by decide +kernel

private def box17503_10_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1535_left.bind (run row17503Orientation.signs 8 0x87a1725175a887a5918375a154a151a8918484a1))).map Grid.toRows)
private def box17503_10_gram1536_run0 : Option (Grid 11) := box17503_10_gram1536_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1536_run0_eq : (box17503_10_gram1535_left.bind (run row17503Orientation.signs 8 0x87a1725175a887a5918375a154a151a8918484a1)) = box17503_10_gram1536_run0 := by decide +kernel

private def box17503_10_gram1536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1536_run0.bind (run row17503Orientation.signs 2 0x87a17251))).map Grid.toRows)
private def box17503_10_gram1536_run8 : Option (Grid 11) := box17503_10_gram1536_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1536_run8_eq : (box17503_10_gram1536_run0.bind (run row17503Orientation.signs 2 0x87a17251)) = box17503_10_gram1536_run8 := by decide +kernel

private theorem box17503_10_gram1536_run : box17503_10_gram1535_left.bind (run row17503Orientation.signs 10 0x87a1725175a887a5918375a154a151a8918484a1) = box17503_10_gram1536_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x87a1725175a887a5918375a154a151a8918484a1 box17503_10_gram1536_run0_eq (box17503_10_gram1536_run8_eq)

private def box17503_10_gram1536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1536_run8 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1536_left : Option (Grid 11) := box17503_10_gram1536_leftRows.map Grid.ofRows
private theorem box17503_10_gram1536_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1536_run8 0 0 1 8 (162490318342379) false = box17503_10_gram1536_left := by decide +kernel

private def box17503_10_gram1536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1536_run8 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1536_right : Option (Grid 11) := box17503_10_gram1536_rightRows.map Grid.ofRows
private theorem box17503_10_gram1536_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1536_run8 0 0 1 8 (162490318342379) true = box17503_10_gram1536_right := by decide +kernel

private def box17503_10_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1536_left.bind (run row17503Orientation.signs 8 0x932121303210219772969276918497819381923184a03270723071a870a8a0879184918387a184a19381a08140818031))).map Grid.toRows)
private def box17503_10_gram1537_run0 : Option (Grid 11) := box17503_10_gram1537_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1537_run0_eq : (box17503_10_gram1536_left.bind (run row17503Orientation.signs 8 0x932121303210219772969276918497819381923184a03270723071a870a8a0879184918387a184a19381a08140818031)) = box17503_10_gram1537_run0 := by decide +kernel

private def box17503_10_gram1537_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1537_run0.bind (run row17503Orientation.signs 8 0x932121303210219772969276918497819381923184a03270723071a870a8a087))).map Grid.toRows)
private def box17503_10_gram1537_run8 : Option (Grid 11) := box17503_10_gram1537_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1537_run8_eq : (box17503_10_gram1537_run0.bind (run row17503Orientation.signs 8 0x932121303210219772969276918497819381923184a03270723071a870a8a087)) = box17503_10_gram1537_run8 := by decide +kernel

private def box17503_10_gram1537_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1537_run8.bind (run row17503Orientation.signs 8 0x93212130321021977296927691849781))).map Grid.toRows)
private def box17503_10_gram1537_run16 : Option (Grid 11) := box17503_10_gram1537_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1537_run16_eq : (box17503_10_gram1537_run8.bind (run row17503Orientation.signs 8 0x93212130321021977296927691849781)) = box17503_10_gram1537_run16 := by decide +kernel

private theorem box17503_10_gram1537_run : box17503_10_gram1536_left.bind (run row17503Orientation.signs 24 0x932121303210219772969276918497819381923184a03270723071a870a8a0879184918387a184a19381a08140818031) = box17503_10_gram1537_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x932121303210219772969276918497819381923184a03270723071a870a8a0879184918387a184a19381a08140818031 box17503_10_gram1537_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x932121303210219772969276918497819381923184a03270723071a870a8a087 box17503_10_gram1537_run8_eq (box17503_10_gram1537_run16_eq))

def box17503_10_gram1537 : Tree 11 := .close 24 0x932121303210219772969276918497819381923184a03270723071a870a8a0879184918387a184a19381a08140818031
private theorem box17503_10_gram1537_checked : box17503_10_gram1537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1536_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1537_run (by decide +kernel)

private def box17503_10_gram1538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1536_right.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a83285918491834081a251a94184a082a0213093a850a8a0873254918354a19381438190814081a2514251a94153a851a870a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1538_run0 : Option (Grid 11) := box17503_10_gram1538_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1538_run0_eq : (box17503_10_gram1536_right.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a83285918491834081a251a94184a082a0213093a850a8a0873254918354a19381438190814081a2514251a94153a851a870a89184918384a1a3819381a0818031)) = box17503_10_gram1538_run0 := by decide +kernel

private def box17503_10_gram1538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1538_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a83285918491834081a251a94184a082a0213093a850a8a0873254918354a19381438190814081a2514251a94153a851a8))).map Grid.toRows)
private def box17503_10_gram1538_run8 : Option (Grid 11) := box17503_10_gram1538_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1538_run8_eq : (box17503_10_gram1538_run0.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a83285918491834081a251a94184a082a0213093a850a8a0873254918354a19381438190814081a2514251a94153a851a8)) = box17503_10_gram1538_run8 := by decide +kernel

private def box17503_10_gram1538_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1538_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a83285918491834081a251a94184a082a0213093a850a8a0873254918354a19381))).map Grid.toRows)
private def box17503_10_gram1538_run16 : Option (Grid 11) := box17503_10_gram1538_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1538_run16_eq : (box17503_10_gram1538_run8.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a83285918491834081a251a94184a082a0213093a850a8a0873254918354a19381)) = box17503_10_gram1538_run16 := by decide +kernel

private def box17503_10_gram1538_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1538_run16.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a83285918491834081a251a94184a082a0))).map Grid.toRows)
private def box17503_10_gram1538_run24 : Option (Grid 11) := box17503_10_gram1538_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1538_run24_eq : (box17503_10_gram1538_run16.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a83285918491834081a251a94184a082a0)) = box17503_10_gram1538_run24 := by decide +kernel

private def box17503_10_gram1538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1538_run24.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a8))).map Grid.toRows)
private def box17503_10_gram1538_run32 : Option (Grid 11) := box17503_10_gram1538_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1538_run32_eq : (box17503_10_gram1538_run24.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a8)) = box17503_10_gram1538_run32 := by decide +kernel

private def box17503_10_gram1538_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1538_run32.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a832859184))).map Grid.toRows)
private def box17503_10_gram1538_run40 : Option (Grid 11) := box17503_10_gram1538_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1538_run40_eq : (box17503_10_gram1538_run32.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a832859184)) = box17503_10_gram1538_run40 := by decide +kernel

private def box17503_10_gram1538_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1538_run40.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981))).map Grid.toRows)
private def box17503_10_gram1538_run48 : Option (Grid 11) := box17503_10_gram1538_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1538_run48_eq : (box17503_10_gram1538_run40.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981)) = box17503_10_gram1538_run48 := by decide +kernel

private def box17503_10_gram1538_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1538_run48.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072))).map Grid.toRows)
private def box17503_10_gram1538_run56 : Option (Grid 11) := box17503_10_gram1538_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1538_run56_eq : (box17503_10_gram1538_run48.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072)) = box17503_10_gram1538_run56 := by decide +kernel

private def box17503_10_gram1538_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1538_run56.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a9809580918040989076))).map Grid.toRows)
private def box17503_10_gram1538_run64 : Option (Grid 11) := box17503_10_gram1538_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1538_run64_eq : (box17503_10_gram1538_run56.bind (run row17503Orientation.signs 8 0x905295a192a190a150a1a251a941a041a9809580918040989076)) = box17503_10_gram1538_run64 := by decide +kernel

private def box17503_10_gram1538_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1538_run64.bind (run row17503Orientation.signs 5 0x905295a192a190a150a1))).map Grid.toRows)
private def box17503_10_gram1538_run72 : Option (Grid 11) := box17503_10_gram1538_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1538_run72_eq : (box17503_10_gram1538_run64.bind (run row17503Orientation.signs 5 0x905295a192a190a150a1)) = box17503_10_gram1538_run72 := by decide +kernel

private theorem box17503_10_gram1538_run : box17503_10_gram1536_right.bind (run row17503Orientation.signs 77 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a83285918491834081a251a94184a082a0213093a850a8a0873254918354a19381438190814081a2514251a94153a851a870a89184918384a1a3819381a0818031) = box17503_10_gram1538_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a83285918491834081a251a94184a082a0213093a850a8a0873254918354a19381438190814081a2514251a94153a851a870a89184918384a1a3819381a0818031 box17503_10_gram1538_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a83285918491834081a251a94184a082a0213093a850a8a0873254918354a19381438190814081a2514251a94153a851a8 box17503_10_gram1538_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a83285918491834081a251a94184a082a0213093a850a8a0873254918354a19381 box17503_10_gram1538_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a83285918491834081a251a94184a082a0 box17503_10_gram1538_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a8 box17503_10_gram1538_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a832859184 box17503_10_gram1538_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981 box17503_10_gram1538_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072 box17503_10_gram1538_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x905295a192a190a150a1a251a941a041a9809580918040989076 box17503_10_gram1538_run64_eq (box17503_10_gram1538_run72_eq)))))))))

def box17503_10_gram1538 : Tree 11 := .close 77 0x905295a192a190a150a1a251a941a041a980958091804098907691a46072a98097a890a8729690766072a9419231213097a8729632859183a981a941923182a0213097a893a8328591849183a981a251a94184a082a0213093a83285918491834081a251a94184a082a0213093a850a8a0873254918354a19381438190814081a2514251a94153a851a870a89184918384a1a3819381a0818031
private theorem box17503_10_gram1538_checked : box17503_10_gram1538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1536_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1538_run (by decide +kernel)

def box17503_10_gram1536 : Tree 11 := .split 10 0x87a1725175a887a5918375a154a151a8918484a1 1 8 (162490318342379) box17503_10_gram1537 box17503_10_gram1538
private theorem box17503_10_gram1536_checked : box17503_10_gram1536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1535_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1536_run box17503_10_gram1536_left_eq box17503_10_gram1536_right_eq box17503_10_gram1537_checked box17503_10_gram1538_checked

private def box17503_10_gram1539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1535_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_10_gram1539_run0 : Option (Grid 11) := box17503_10_gram1539_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1539_run0_eq : (box17503_10_gram1535_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_10_gram1539_run0 := by decide +kernel

private theorem box17503_10_gram1539_run : box17503_10_gram1535_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_10_gram1539_run0 :=
  box17503_10_gram1539_run0_eq

private def box17503_10_gram1539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1539_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1539_left : Option (Grid 11) := box17503_10_gram1539_leftRows.map Grid.ofRows
private theorem box17503_10_gram1539_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1539_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1539_left := by decide +kernel

private def box17503_10_gram1539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1539_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1539_right : Option (Grid 11) := box17503_10_gram1539_rightRows.map Grid.ofRows
private theorem box17503_10_gram1539_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1539_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1539_right := by decide +kernel

private def box17503_10_gram1540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1539_left.bind (run row17503Orientation.signs 8 0x906292319031213032102193918360723240213093a84298729697814251a9419231403182a032a02130a285328591849183438184a082a093a8a2854081a94184a082a0918387a154a193814081a25153a851a870a8918487a3918384a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1540_run0 : Option (Grid 11) := box17503_10_gram1540_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1540_run0_eq : (box17503_10_gram1539_left.bind (run row17503Orientation.signs 8 0x906292319031213032102193918360723240213093a84298729697814251a9419231403182a032a02130a285328591849183438184a082a093a8a2854081a94184a082a0918387a154a193814081a25153a851a870a8918487a3918384a1a381a0818031)) = box17503_10_gram1540_run0 := by decide +kernel

private def box17503_10_gram1540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1540_run0.bind (run row17503Orientation.signs 8 0x906292319031213032102193918360723240213093a84298729697814251a9419231403182a032a02130a285328591849183438184a082a093a8a2854081a94184a082a0918387a154a193814081a25153a851a8))).map Grid.toRows)
private def box17503_10_gram1540_run8 : Option (Grid 11) := box17503_10_gram1540_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1540_run8_eq : (box17503_10_gram1540_run0.bind (run row17503Orientation.signs 8 0x906292319031213032102193918360723240213093a84298729697814251a9419231403182a032a02130a285328591849183438184a082a093a8a2854081a94184a082a0918387a154a193814081a25153a851a8)) = box17503_10_gram1540_run8 := by decide +kernel

private def box17503_10_gram1540_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1540_run8.bind (run row17503Orientation.signs 8 0x906292319031213032102193918360723240213093a84298729697814251a9419231403182a032a02130a285328591849183438184a082a093a8a2854081a94184a082a0))).map Grid.toRows)
private def box17503_10_gram1540_run16 : Option (Grid 11) := box17503_10_gram1540_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1540_run16_eq : (box17503_10_gram1540_run8.bind (run row17503Orientation.signs 8 0x906292319031213032102193918360723240213093a84298729697814251a9419231403182a032a02130a285328591849183438184a082a093a8a2854081a94184a082a0)) = box17503_10_gram1540_run16 := by decide +kernel

private def box17503_10_gram1540_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1540_run16.bind (run row17503Orientation.signs 8 0x906292319031213032102193918360723240213093a84298729697814251a9419231403182a032a02130a2853285918491834381))).map Grid.toRows)
private def box17503_10_gram1540_run24 : Option (Grid 11) := box17503_10_gram1540_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1540_run24_eq : (box17503_10_gram1540_run16.bind (run row17503Orientation.signs 8 0x906292319031213032102193918360723240213093a84298729697814251a9419231403182a032a02130a2853285918491834381)) = box17503_10_gram1540_run24 := by decide +kernel

private def box17503_10_gram1540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1540_run24.bind (run row17503Orientation.signs 8 0x906292319031213032102193918360723240213093a84298729697814251a94192314031))).map Grid.toRows)
private def box17503_10_gram1540_run32 : Option (Grid 11) := box17503_10_gram1540_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1540_run32_eq : (box17503_10_gram1540_run24.bind (run row17503Orientation.signs 8 0x906292319031213032102193918360723240213093a84298729697814251a94192314031)) = box17503_10_gram1540_run32 := by decide +kernel

private def box17503_10_gram1540_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1540_run32.bind (run row17503Orientation.signs 8 0x9062923190312130321021939183607232402130))).map Grid.toRows)
private def box17503_10_gram1540_run40 : Option (Grid 11) := box17503_10_gram1540_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1540_run40_eq : (box17503_10_gram1540_run32.bind (run row17503Orientation.signs 8 0x9062923190312130321021939183607232402130)) = box17503_10_gram1540_run40 := by decide +kernel

private def box17503_10_gram1540_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1540_run40.bind (run row17503Orientation.signs 2 0x90629231))).map Grid.toRows)
private def box17503_10_gram1540_run48 : Option (Grid 11) := box17503_10_gram1540_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1540_run48_eq : (box17503_10_gram1540_run40.bind (run row17503Orientation.signs 2 0x90629231)) = box17503_10_gram1540_run48 := by decide +kernel

private theorem box17503_10_gram1540_run : box17503_10_gram1539_left.bind (run row17503Orientation.signs 50 0x906292319031213032102193918360723240213093a84298729697814251a9419231403182a032a02130a285328591849183438184a082a093a8a2854081a94184a082a0918387a154a193814081a25153a851a870a8918487a3918384a1a381a0818031) = box17503_10_gram1540_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x906292319031213032102193918360723240213093a84298729697814251a9419231403182a032a02130a285328591849183438184a082a093a8a2854081a94184a082a0918387a154a193814081a25153a851a870a8918487a3918384a1a381a0818031 box17503_10_gram1540_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x906292319031213032102193918360723240213093a84298729697814251a9419231403182a032a02130a285328591849183438184a082a093a8a2854081a94184a082a0918387a154a193814081a25153a851a8 box17503_10_gram1540_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x906292319031213032102193918360723240213093a84298729697814251a9419231403182a032a02130a285328591849183438184a082a093a8a2854081a94184a082a0 box17503_10_gram1540_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x906292319031213032102193918360723240213093a84298729697814251a9419231403182a032a02130a2853285918491834381 box17503_10_gram1540_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x906292319031213032102193918360723240213093a84298729697814251a94192314031 box17503_10_gram1540_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x9062923190312130321021939183607232402130 box17503_10_gram1540_run40_eq (box17503_10_gram1540_run48_eq))))))

def box17503_10_gram1540 : Tree 11 := .close 50 0x906292319031213032102193918360723240213093a84298729697814251a9419231403182a032a02130a285328591849183438184a082a093a8a2854081a94184a082a0918387a154a193814081a25153a851a870a8918487a3918384a1a381a0818031
private theorem box17503_10_gram1540_checked : box17503_10_gram1540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1539_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1540_run (by decide +kernel)

private def box17503_10_gram1541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1539_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393814381908151a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1541_run0 : Option (Grid 11) := box17503_10_gram1541_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1541_run0_eq : (box17503_10_gram1539_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393814381908151a8918487a384a1a381a0818031)) = box17503_10_gram1541_run0 := by decide +kernel

private def box17503_10_gram1541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1541_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393814381))).map Grid.toRows)
private def box17503_10_gram1541_run8 : Option (Grid 11) := box17503_10_gram1541_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1541_run8_eq : (box17503_10_gram1541_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393814381)) = box17503_10_gram1541_run8 := by decide +kernel

private def box17503_10_gram1541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1541_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_10_gram1541_run16 : Option (Grid 11) := box17503_10_gram1541_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1541_run16_eq : (box17503_10_gram1541_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_10_gram1541_run16 := by decide +kernel

private theorem box17503_10_gram1541_run : box17503_10_gram1539_right.bind (run row17503Orientation.signs 17 0x918393a8a941918393a8a941918393814381908151a8918487a384a1a381a0818031) = box17503_10_gram1541_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x918393a8a941918393a8a941918393814381908151a8918487a384a1a381a0818031 box17503_10_gram1541_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x918393a8a941918393a8a941918393814381 box17503_10_gram1541_run8_eq (box17503_10_gram1541_run16_eq))

private def box17503_10_gram1541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1541_run16 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram1541_left : Option (Grid 11) := box17503_10_gram1541_leftRows.map Grid.ofRows
private theorem box17503_10_gram1541_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1541_run16 0 0 1 10 (142582292553344) false = box17503_10_gram1541_left := by decide +kernel

private def box17503_10_gram1541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1541_run16 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram1541_right : Option (Grid 11) := box17503_10_gram1541_rightRows.map Grid.ofRows
private theorem box17503_10_gram1541_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1541_run16 0 0 1 10 (142582292553344) true = box17503_10_gram1541_right := by decide +kernel

private def box17503_10_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1541_left.bind (run row17503Orientation.signs 8 0x40988094906292a090a8a28560729062a94182a07296928591836072a25182a0213097a893a8729692853254954354a1a2514251a94182a097a853a851a870a84398918487a184a154a140a1a981a381a081a251a941))).map Grid.toRows)
private def box17503_10_gram1542_run0 : Option (Grid 11) := box17503_10_gram1542_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1542_run0_eq : (box17503_10_gram1541_left.bind (run row17503Orientation.signs 8 0x40988094906292a090a8a28560729062a94182a07296928591836072a25182a0213097a893a8729692853254954354a1a2514251a94182a097a853a851a870a84398918487a184a154a140a1a981a381a081a251a941)) = box17503_10_gram1542_run0 := by decide +kernel

private def box17503_10_gram1542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1542_run0.bind (run row17503Orientation.signs 8 0x40988094906292a090a8a28560729062a94182a07296928591836072a25182a0213097a893a8729692853254954354a1a2514251a94182a097a853a851a870a84398918487a1))).map Grid.toRows)
private def box17503_10_gram1542_run8 : Option (Grid 11) := box17503_10_gram1542_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1542_run8_eq : (box17503_10_gram1542_run0.bind (run row17503Orientation.signs 8 0x40988094906292a090a8a28560729062a94182a07296928591836072a25182a0213097a893a8729692853254954354a1a2514251a94182a097a853a851a870a84398918487a1)) = box17503_10_gram1542_run8 := by decide +kernel

private def box17503_10_gram1542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1542_run8.bind (run row17503Orientation.signs 8 0x40988094906292a090a8a28560729062a94182a07296928591836072a25182a0213097a893a8729692853254954354a1a2514251a941))).map Grid.toRows)
private def box17503_10_gram1542_run16 : Option (Grid 11) := box17503_10_gram1542_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1542_run16_eq : (box17503_10_gram1542_run8.bind (run row17503Orientation.signs 8 0x40988094906292a090a8a28560729062a94182a07296928591836072a25182a0213097a893a8729692853254954354a1a2514251a941)) = box17503_10_gram1542_run16 := by decide +kernel

private def box17503_10_gram1542_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1542_run16.bind (run row17503Orientation.signs 8 0x40988094906292a090a8a28560729062a94182a07296928591836072a25182a0213097a893a8))).map Grid.toRows)
private def box17503_10_gram1542_run24 : Option (Grid 11) := box17503_10_gram1542_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1542_run24_eq : (box17503_10_gram1542_run16.bind (run row17503Orientation.signs 8 0x40988094906292a090a8a28560729062a94182a07296928591836072a25182a0213097a893a8)) = box17503_10_gram1542_run24 := by decide +kernel

private def box17503_10_gram1542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1542_run24.bind (run row17503Orientation.signs 8 0x40988094906292a090a8a28560729062a94182a07296))).map Grid.toRows)
private def box17503_10_gram1542_run32 : Option (Grid 11) := box17503_10_gram1542_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1542_run32_eq : (box17503_10_gram1542_run24.bind (run row17503Orientation.signs 8 0x40988094906292a090a8a28560729062a94182a07296)) = box17503_10_gram1542_run32 := by decide +kernel

private def box17503_10_gram1542_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1542_run32.bind (run row17503Orientation.signs 3 0x409880949062))).map Grid.toRows)
private def box17503_10_gram1542_run40 : Option (Grid 11) := box17503_10_gram1542_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1542_run40_eq : (box17503_10_gram1542_run32.bind (run row17503Orientation.signs 3 0x409880949062)) = box17503_10_gram1542_run40 := by decide +kernel

private theorem box17503_10_gram1542_run : box17503_10_gram1541_left.bind (run row17503Orientation.signs 43 0x40988094906292a090a8a28560729062a94182a07296928591836072a25182a0213097a893a8729692853254954354a1a2514251a94182a097a853a851a870a84398918487a184a154a140a1a981a381a081a251a941) = box17503_10_gram1542_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x40988094906292a090a8a28560729062a94182a07296928591836072a25182a0213097a893a8729692853254954354a1a2514251a94182a097a853a851a870a84398918487a184a154a140a1a981a381a081a251a941 box17503_10_gram1542_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x40988094906292a090a8a28560729062a94182a07296928591836072a25182a0213097a893a8729692853254954354a1a2514251a94182a097a853a851a870a84398918487a1 box17503_10_gram1542_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x40988094906292a090a8a28560729062a94182a07296928591836072a25182a0213097a893a8729692853254954354a1a2514251a941 box17503_10_gram1542_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x40988094906292a090a8a28560729062a94182a07296928591836072a25182a0213097a893a8 box17503_10_gram1542_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x40988094906292a090a8a28560729062a94182a07296 box17503_10_gram1542_run32_eq (box17503_10_gram1542_run40_eq)))))

def box17503_10_gram1542 : Tree 11 := .close 43 0x40988094906292a090a8a28560729062a94182a07296928591836072a25182a0213097a893a8729692853254954354a1a2514251a94182a097a853a851a870a84398918487a184a154a140a1a981a381a081a251a941
private theorem box17503_10_gram1542_checked : box17503_10_gram1542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1541_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1542_run (by decide +kernel)

private def box17503_10_gram1543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1541_right.bind (run row17503Orientation.signs 8 0xa8408410a0984098906292a890a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a1a94182a09183a25193a853a851a870a851a4918487a384a154a140a1a381a941a041))).map Grid.toRows)
private def box17503_10_gram1543_run0 : Option (Grid 11) := box17503_10_gram1543_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1543_run0_eq : (box17503_10_gram1541_right.bind (run row17503Orientation.signs 8 0xa8408410a0984098906292a890a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a1a94182a09183a25193a853a851a870a851a4918487a384a154a140a1a381a941a041)) = box17503_10_gram1543_run0 := by decide +kernel

private def box17503_10_gram1543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1543_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098906292a890a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a1a94182a09183a25193a853a851a870a851a4))).map Grid.toRows)
private def box17503_10_gram1543_run8 : Option (Grid 11) := box17503_10_gram1543_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1543_run8_eq : (box17503_10_gram1543_run0.bind (run row17503Orientation.signs 8 0xa8408410a0984098906292a890a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a1a94182a09183a25193a853a851a870a851a4)) = box17503_10_gram1543_run8 := by decide +kernel

private def box17503_10_gram1543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1543_run8.bind (run row17503Orientation.signs 8 0xa8408410a0984098906292a890a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a1a941))).map Grid.toRows)
private def box17503_10_gram1543_run16 : Option (Grid 11) := box17503_10_gram1543_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1543_run16_eq : (box17503_10_gram1543_run8.bind (run row17503Orientation.signs 8 0xa8408410a0984098906292a890a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a1a941)) = box17503_10_gram1543_run16 := by decide +kernel

private def box17503_10_gram1543_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1543_run16.bind (run row17503Orientation.signs 8 0xa8408410a0984098906292a890a8a2856072a94182a07296a285928591839543))).map Grid.toRows)
private def box17503_10_gram1543_run24 : Option (Grid 11) := box17503_10_gram1543_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1543_run24_eq : (box17503_10_gram1543_run16.bind (run row17503Orientation.signs 8 0xa8408410a0984098906292a890a8a2856072a94182a07296a285928591839543)) = box17503_10_gram1543_run24 := by decide +kernel

private def box17503_10_gram1543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1543_run24.bind (run row17503Orientation.signs 8 0xa8408410a0984098906292a890a8a285))).map Grid.toRows)
private def box17503_10_gram1543_run32 : Option (Grid 11) := box17503_10_gram1543_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1543_run32_eq : (box17503_10_gram1543_run24.bind (run row17503Orientation.signs 8 0xa8408410a0984098906292a890a8a285)) = box17503_10_gram1543_run32 := by decide +kernel

private theorem box17503_10_gram1543_run : box17503_10_gram1541_right.bind (run row17503Orientation.signs 40 0xa8408410a0984098906292a890a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a1a94182a09183a25193a853a851a870a851a4918487a384a154a140a1a381a941a041) = box17503_10_gram1543_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa8408410a0984098906292a890a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a1a94182a09183a25193a853a851a870a851a4918487a384a154a140a1a381a941a041 box17503_10_gram1543_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa8408410a0984098906292a890a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a1a94182a09183a25193a853a851a870a851a4 box17503_10_gram1543_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa8408410a0984098906292a890a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a1a941 box17503_10_gram1543_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa8408410a0984098906292a890a8a2856072a94182a07296a285928591839543 box17503_10_gram1543_run24_eq (box17503_10_gram1543_run32_eq))))

def box17503_10_gram1543 : Tree 11 := .close 40 0xa8408410a0984098906292a890a8a2856072a94182a07296a28592859183954354a182a097a893a8a28551a454a1a94182a09183a25193a853a851a870a851a4918487a384a154a140a1a381a941a041
private theorem box17503_10_gram1543_checked : box17503_10_gram1543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1541_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1543_run (by decide +kernel)

def box17503_10_gram1541 : Tree 11 := .split 17 0x918393a8a941918393a8a941918393814381908151a8918487a384a1a381a0818031 1 10 (142582292553344) box17503_10_gram1542 box17503_10_gram1543
private theorem box17503_10_gram1541_checked : box17503_10_gram1541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1539_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1541_run box17503_10_gram1541_left_eq box17503_10_gram1541_right_eq box17503_10_gram1542_checked box17503_10_gram1543_checked

def box17503_10_gram1539 : Tree 11 := .split 1 0xa041 1 8 (162490318342379) box17503_10_gram1540 box17503_10_gram1541
private theorem box17503_10_gram1539_checked : box17503_10_gram1539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1535_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1539_run box17503_10_gram1539_left_eq box17503_10_gram1539_right_eq box17503_10_gram1540_checked box17503_10_gram1541_checked

def box17503_10_gram1535 : Tree 11 := .split 1 0xa285 1 10 (136319630653016) box17503_10_gram1536 box17503_10_gram1539
private theorem box17503_10_gram1535_checked : box17503_10_gram1535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1534_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1535_run box17503_10_gram1535_left_eq box17503_10_gram1535_right_eq box17503_10_gram1536_checked box17503_10_gram1539_checked

private def box17503_10_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1534_right.bind (run row17503Orientation.signs 5 0x93814381a285918484a1))).map Grid.toRows)
private def box17503_10_gram1544_run0 : Option (Grid 11) := box17503_10_gram1544_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1544_run0_eq : (box17503_10_gram1534_right.bind (run row17503Orientation.signs 5 0x93814381a285918484a1)) = box17503_10_gram1544_run0 := by decide +kernel

private theorem box17503_10_gram1544_run : box17503_10_gram1534_right.bind (run row17503Orientation.signs 5 0x93814381a285918484a1) = box17503_10_gram1544_run0 :=
  box17503_10_gram1544_run0_eq

private def box17503_10_gram1544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1544_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram1544_left : Option (Grid 11) := box17503_10_gram1544_leftRows.map Grid.ofRows
private theorem box17503_10_gram1544_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1544_run0 0 0 1 10 (136319630653016) false = box17503_10_gram1544_left := by decide +kernel

private def box17503_10_gram1544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1544_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram1544_right : Option (Grid 11) := box17503_10_gram1544_rightRows.map Grid.ofRows
private theorem box17503_10_gram1544_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1544_run0 0 0 1 10 (136319630653016) true = box17503_10_gram1544_right := by decide +kernel

private def box17503_10_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1544_left.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a8439884a04031439884a02130a08732a5918440a1a371a94184a075a871a870a8a0879183708387a187a575a19381a251403153a851a850a84398918484a1a381a081))).map Grid.toRows)
private def box17503_10_gram1545_run0 : Option (Grid 11) := box17503_10_gram1545_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1545_run0_eq : (box17503_10_gram1544_left.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a8439884a04031439884a02130a08732a5918440a1a371a94184a075a871a870a8a0879183708387a187a575a19381a251403153a851a850a84398918484a1a381a081)) = box17503_10_gram1545_run0 := by decide +kernel

private def box17503_10_gram1545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1545_run0.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a8439884a04031439884a02130a08732a5918440a1a371a94184a075a871a870a8a0879183708387a187a575a19381a2514031))).map Grid.toRows)
private def box17503_10_gram1545_run8 : Option (Grid 11) := box17503_10_gram1545_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1545_run8_eq : (box17503_10_gram1545_run0.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a8439884a04031439884a02130a08732a5918440a1a371a94184a075a871a870a8a0879183708387a187a575a19381a2514031)) = box17503_10_gram1545_run8 := by decide +kernel

private def box17503_10_gram1545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1545_run8.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a8439884a04031439884a02130a08732a5918440a1a371a94184a075a871a870a8a087))).map Grid.toRows)
private def box17503_10_gram1545_run16 : Option (Grid 11) := box17503_10_gram1545_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1545_run16_eq : (box17503_10_gram1545_run8.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a8439884a04031439884a02130a08732a5918440a1a371a94184a075a871a870a8a087)) = box17503_10_gram1545_run16 := by decide +kernel

private def box17503_10_gram1545_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1545_run16.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a8439884a04031439884a02130a08732a59184))).map Grid.toRows)
private def box17503_10_gram1545_run24 : Option (Grid 11) := box17503_10_gram1545_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1545_run24_eq : (box17503_10_gram1545_run16.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a8439884a04031439884a02130a08732a59184)) = box17503_10_gram1545_run24 := by decide +kernel

private def box17503_10_gram1545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1545_run24.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a84398))).map Grid.toRows)
private def box17503_10_gram1545_run32 : Option (Grid 11) := box17503_10_gram1545_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1545_run32_eq : (box17503_10_gram1545_run24.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a84398)) = box17503_10_gram1545_run32 := by decide +kernel

private def box17503_10_gram1545_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1545_run32.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8))).map Grid.toRows)
private def box17503_10_gram1545_run40 : Option (Grid 11) := box17503_10_gram1545_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1545_run40_eq : (box17503_10_gram1545_run32.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8)) = box17503_10_gram1545_run40 := by decide +kernel

private def box17503_10_gram1545_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1545_run40.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a843988694))).map Grid.toRows)
private def box17503_10_gram1545_run48 : Option (Grid 11) := box17503_10_gram1545_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1545_run48_eq : (box17503_10_gram1545_run40.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a843988694)) = box17503_10_gram1545_run48 := by decide +kernel

private def box17503_10_gram1545_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1545_run48.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251))).map Grid.toRows)
private def box17503_10_gram1545_run56 : Option (Grid 11) := box17503_10_gram1545_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1545_run56_eq : (box17503_10_gram1545_run48.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251)) = box17503_10_gram1545_run56 := by decide +kernel

private def box17503_10_gram1545_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1545_run56.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a0))).map Grid.toRows)
private def box17503_10_gram1545_run64 : Option (Grid 11) := box17503_10_gram1545_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1545_run64_eq : (box17503_10_gram1545_run56.bind (run row17503Orientation.signs 8 0x4398907654a893a860a88694918432549183a98197814251a941903184a0)) = box17503_10_gram1545_run64 := by decide +kernel

private def box17503_10_gram1545_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1545_run64.bind (run row17503Orientation.signs 7 0x4398907654a893a860a886949184))).map Grid.toRows)
private def box17503_10_gram1545_run72 : Option (Grid 11) := box17503_10_gram1545_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1545_run72_eq : (box17503_10_gram1545_run64.bind (run row17503Orientation.signs 7 0x4398907654a893a860a886949184)) = box17503_10_gram1545_run72 := by decide +kernel

private theorem box17503_10_gram1545_run : box17503_10_gram1544_left.bind (run row17503Orientation.signs 79 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a8439884a04031439884a02130a08732a5918440a1a371a94184a075a871a870a8a0879183708387a187a575a19381a251403153a851a850a84398918484a1a381a081) = box17503_10_gram1545_run72 :=
  run_from_eq row17503Orientation.signs 8 71 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a8439884a04031439884a02130a08732a5918440a1a371a94184a075a871a870a8a0879183708387a187a575a19381a251403153a851a850a84398918484a1a381a081 box17503_10_gram1545_run0_eq (run_from_eq row17503Orientation.signs 8 63 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a8439884a04031439884a02130a08732a5918440a1a371a94184a075a871a870a8a0879183708387a187a575a19381a2514031 box17503_10_gram1545_run8_eq (run_from_eq row17503Orientation.signs 8 55 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a8439884a04031439884a02130a08732a5918440a1a371a94184a075a871a870a8a087 box17503_10_gram1545_run16_eq (run_from_eq row17503Orientation.signs 8 47 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a8439884a04031439884a02130a08732a59184 box17503_10_gram1545_run24_eq (run_from_eq row17503Orientation.signs 8 39 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a84398 box17503_10_gram1545_run32_eq (run_from_eq row17503Orientation.signs 8 31 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8 box17503_10_gram1545_run40_eq (run_from_eq row17503Orientation.signs 8 23 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a843988694 box17503_10_gram1545_run48_eq (run_from_eq row17503Orientation.signs 8 15 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251 box17503_10_gram1545_run56_eq (run_from_eq row17503Orientation.signs 8 7 0x4398907654a893a860a88694918432549183a98197814251a941903184a0 box17503_10_gram1545_run64_eq (box17503_10_gram1545_run72_eq)))))))))

private def box17503_10_gram1545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1545_run72 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1545_left : Option (Grid 11) := box17503_10_gram1545_leftRows.map Grid.ofRows
private theorem box17503_10_gram1545_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1545_run72 0 0 1 8 (162490318342379) false = box17503_10_gram1545_left := by decide +kernel

private def box17503_10_gram1545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1545_run72 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1545_right : Option (Grid 11) := box17503_10_gram1545_rightRows.map Grid.ofRows
private theorem box17503_10_gram1545_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1545_run72 0 0 1 8 (162490318342379) true = box17503_10_gram1545_right := by decide +kernel

private def box17503_10_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1545_left.bind (run row17503Orientation.signs 8 0x90629231903121a03270723093a870a860a891a4869484a1a981a381a0818031))).map Grid.toRows)
private def box17503_10_gram1546_run0 : Option (Grid 11) := box17503_10_gram1546_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1546_run0_eq : (box17503_10_gram1545_left.bind (run row17503Orientation.signs 8 0x90629231903121a03270723093a870a860a891a4869484a1a981a381a0818031)) = box17503_10_gram1546_run0 := by decide +kernel

private def box17503_10_gram1546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1546_run0.bind (run row17503Orientation.signs 8 0x90629231903121a03270723093a870a8))).map Grid.toRows)
private def box17503_10_gram1546_run8 : Option (Grid 11) := box17503_10_gram1546_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1546_run8_eq : (box17503_10_gram1546_run0.bind (run row17503Orientation.signs 8 0x90629231903121a03270723093a870a8)) = box17503_10_gram1546_run8 := by decide +kernel

private theorem box17503_10_gram1546_run : box17503_10_gram1545_left.bind (run row17503Orientation.signs 16 0x90629231903121a03270723093a870a860a891a4869484a1a981a381a0818031) = box17503_10_gram1546_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90629231903121a03270723093a870a860a891a4869484a1a981a381a0818031 box17503_10_gram1546_run0_eq (box17503_10_gram1546_run8_eq)

def box17503_10_gram1546 : Tree 11 := .close 16 0x90629231903121a03270723093a870a860a891a4869484a1a981a381a0818031
private theorem box17503_10_gram1546_checked : box17503_10_gram1546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1545_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1546_run (by decide +kernel)

private def box17503_10_gram1547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1545_right.bind (run row17503Orientation.signs 8 0x809490629231403184a021a032707230213093a870a860a84398a0877296869491843254918384a19781a3814381a08140814251a94192318031a98064502130))).map Grid.toRows)
private def box17503_10_gram1547_run0 : Option (Grid 11) := box17503_10_gram1547_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1547_run0_eq : (box17503_10_gram1545_right.bind (run row17503Orientation.signs 8 0x809490629231403184a021a032707230213093a870a860a84398a0877296869491843254918384a19781a3814381a08140814251a94192318031a98064502130)) = box17503_10_gram1547_run0 := by decide +kernel

private def box17503_10_gram1547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1547_run0.bind (run row17503Orientation.signs 8 0x809490629231403184a021a032707230213093a870a860a84398a0877296869491843254918384a19781a3814381a081))).map Grid.toRows)
private def box17503_10_gram1547_run8 : Option (Grid 11) := box17503_10_gram1547_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1547_run8_eq : (box17503_10_gram1547_run0.bind (run row17503Orientation.signs 8 0x809490629231403184a021a032707230213093a870a860a84398a0877296869491843254918384a19781a3814381a081)) = box17503_10_gram1547_run8 := by decide +kernel

private def box17503_10_gram1547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1547_run8.bind (run row17503Orientation.signs 8 0x809490629231403184a021a032707230213093a870a860a84398a08772968694))).map Grid.toRows)
private def box17503_10_gram1547_run16 : Option (Grid 11) := box17503_10_gram1547_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1547_run16_eq : (box17503_10_gram1547_run8.bind (run row17503Orientation.signs 8 0x809490629231403184a021a032707230213093a870a860a84398a08772968694)) = box17503_10_gram1547_run16 := by decide +kernel

private def box17503_10_gram1547_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1547_run16.bind (run row17503Orientation.signs 8 0x809490629231403184a021a032707230))).map Grid.toRows)
private def box17503_10_gram1547_run24 : Option (Grid 11) := box17503_10_gram1547_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1547_run24_eq : (box17503_10_gram1547_run16.bind (run row17503Orientation.signs 8 0x809490629231403184a021a032707230)) = box17503_10_gram1547_run24 := by decide +kernel

private theorem box17503_10_gram1547_run : box17503_10_gram1545_right.bind (run row17503Orientation.signs 32 0x809490629231403184a021a032707230213093a870a860a84398a0877296869491843254918384a19781a3814381a08140814251a94192318031a98064502130) = box17503_10_gram1547_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x809490629231403184a021a032707230213093a870a860a84398a0877296869491843254918384a19781a3814381a08140814251a94192318031a98064502130 box17503_10_gram1547_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x809490629231403184a021a032707230213093a870a860a84398a0877296869491843254918384a19781a3814381a081 box17503_10_gram1547_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x809490629231403184a021a032707230213093a870a860a84398a08772968694 box17503_10_gram1547_run16_eq (box17503_10_gram1547_run24_eq)))

def box17503_10_gram1547 : Tree 11 := .close 32 0x809490629231403184a021a032707230213093a870a860a84398a0877296869491843254918384a19781a3814381a08140814251a94192318031a98064502130
private theorem box17503_10_gram1547_checked : box17503_10_gram1547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1545_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1547_run (by decide +kernel)

def box17503_10_gram1545 : Tree 11 := .split 79 0x4398907654a893a860a88694918432549183a98197814251a941903184a06450213093a832549183a98165714251a9414031612054a893a860a84398869491849183a981a94184a0645054a893a8918491836571a9414031612093a8439884a04031439884a02130a08732a5918440a1a371a94184a075a871a870a8a0879183708387a187a575a19381a251403153a851a850a84398918484a1a381a081 1 8 (162490318342379) box17503_10_gram1546 box17503_10_gram1547
private theorem box17503_10_gram1545_checked : box17503_10_gram1545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1544_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1545_run box17503_10_gram1545_left_eq box17503_10_gram1545_right_eq box17503_10_gram1546_checked box17503_10_gram1547_checked

private def box17503_10_gram1548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1544_right.bind (run row17503Orientation.signs 8 0x918375a854a851a851a487a384a1a041))).map Grid.toRows)
private def box17503_10_gram1548_run0 : Option (Grid 11) := box17503_10_gram1548_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1548_run0_eq : (box17503_10_gram1544_right.bind (run row17503Orientation.signs 8 0x918375a854a851a851a487a384a1a041)) = box17503_10_gram1548_run0 := by decide +kernel

private theorem box17503_10_gram1548_run : box17503_10_gram1544_right.bind (run row17503Orientation.signs 8 0x918375a854a851a851a487a384a1a041) = box17503_10_gram1548_run0 :=
  box17503_10_gram1548_run0_eq

private def box17503_10_gram1548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1548_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1548_left : Option (Grid 11) := box17503_10_gram1548_leftRows.map Grid.ofRows
private theorem box17503_10_gram1548_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1548_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1548_left := by decide +kernel

private def box17503_10_gram1548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1548_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1548_right : Option (Grid 11) := box17503_10_gram1548_rightRows.map Grid.ofRows
private theorem box17503_10_gram1548_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1548_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1548_right := by decide +kernel

private def box17503_10_gram1549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1548_left.bind (run row17503Orientation.signs 8 0x9062923190312130321093a860a886949184a94184a021a0645050a8918484a140a1a981a381a081657180316120))).map Grid.toRows)
private def box17503_10_gram1549_run0 : Option (Grid 11) := box17503_10_gram1549_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1549_run0_eq : (box17503_10_gram1548_left.bind (run row17503Orientation.signs 8 0x9062923190312130321093a860a886949184a94184a021a0645050a8918484a140a1a981a381a081657180316120)) = box17503_10_gram1549_run0 := by decide +kernel

private def box17503_10_gram1549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1549_run0.bind (run row17503Orientation.signs 8 0x9062923190312130321093a860a886949184a94184a021a0645050a89184))).map Grid.toRows)
private def box17503_10_gram1549_run8 : Option (Grid 11) := box17503_10_gram1549_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1549_run8_eq : (box17503_10_gram1549_run0.bind (run row17503Orientation.signs 8 0x9062923190312130321093a860a886949184a94184a021a0645050a89184)) = box17503_10_gram1549_run8 := by decide +kernel

private def box17503_10_gram1549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1549_run8.bind (run row17503Orientation.signs 7 0x9062923190312130321093a860a8))).map Grid.toRows)
private def box17503_10_gram1549_run16 : Option (Grid 11) := box17503_10_gram1549_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1549_run16_eq : (box17503_10_gram1549_run8.bind (run row17503Orientation.signs 7 0x9062923190312130321093a860a8)) = box17503_10_gram1549_run16 := by decide +kernel

private theorem box17503_10_gram1549_run : box17503_10_gram1548_left.bind (run row17503Orientation.signs 23 0x9062923190312130321093a860a886949184a94184a021a0645050a8918484a140a1a981a381a081657180316120) = box17503_10_gram1549_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9062923190312130321093a860a886949184a94184a021a0645050a8918484a140a1a981a381a081657180316120 box17503_10_gram1549_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9062923190312130321093a860a886949184a94184a021a0645050a89184 box17503_10_gram1549_run8_eq (box17503_10_gram1549_run16_eq))

def box17503_10_gram1549 : Tree 11 := .close 23 0x9062923190312130321093a860a886949184a94184a021a0645050a8918484a140a1a981a381a081657180316120
private theorem box17503_10_gram1549_checked : box17503_10_gram1549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1548_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1549_run (by decide +kernel)

private def box17503_10_gram1550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1548_right.bind (run row17503Orientation.signs 8 0x906292313240213090a860a842968694a9419231645091843254918354a165714031612093a853a851a850a8439884a1a3814381a0814251a94190318031))).map Grid.toRows)
private def box17503_10_gram1550_run0 : Option (Grid 11) := box17503_10_gram1550_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1550_run0_eq : (box17503_10_gram1548_right.bind (run row17503Orientation.signs 8 0x906292313240213090a860a842968694a9419231645091843254918354a165714031612093a853a851a850a8439884a1a3814381a0814251a94190318031)) = box17503_10_gram1550_run0 := by decide +kernel

private def box17503_10_gram1550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1550_run0.bind (run row17503Orientation.signs 8 0x906292313240213090a860a842968694a9419231645091843254918354a165714031612093a853a851a850a84398))).map Grid.toRows)
private def box17503_10_gram1550_run8 : Option (Grid 11) := box17503_10_gram1550_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1550_run8_eq : (box17503_10_gram1550_run0.bind (run row17503Orientation.signs 8 0x906292313240213090a860a842968694a9419231645091843254918354a165714031612093a853a851a850a84398)) = box17503_10_gram1550_run8 := by decide +kernel

private def box17503_10_gram1550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1550_run8.bind (run row17503Orientation.signs 8 0x906292313240213090a860a842968694a9419231645091843254918354a1))).map Grid.toRows)
private def box17503_10_gram1550_run16 : Option (Grid 11) := box17503_10_gram1550_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1550_run16_eq : (box17503_10_gram1550_run8.bind (run row17503Orientation.signs 8 0x906292313240213090a860a842968694a9419231645091843254918354a1)) = box17503_10_gram1550_run16 := by decide +kernel

private def box17503_10_gram1550_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1550_run16.bind (run row17503Orientation.signs 7 0x906292313240213090a860a84296))).map Grid.toRows)
private def box17503_10_gram1550_run24 : Option (Grid 11) := box17503_10_gram1550_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1550_run24_eq : (box17503_10_gram1550_run16.bind (run row17503Orientation.signs 7 0x906292313240213090a860a84296)) = box17503_10_gram1550_run24 := by decide +kernel

private theorem box17503_10_gram1550_run : box17503_10_gram1548_right.bind (run row17503Orientation.signs 31 0x906292313240213090a860a842968694a9419231645091843254918354a165714031612093a853a851a850a8439884a1a3814381a0814251a94190318031) = box17503_10_gram1550_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x906292313240213090a860a842968694a9419231645091843254918354a165714031612093a853a851a850a8439884a1a3814381a0814251a94190318031 box17503_10_gram1550_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x906292313240213090a860a842968694a9419231645091843254918354a165714031612093a853a851a850a84398 box17503_10_gram1550_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x906292313240213090a860a842968694a9419231645091843254918354a1 box17503_10_gram1550_run16_eq (box17503_10_gram1550_run24_eq)))

def box17503_10_gram1550 : Tree 11 := .close 31 0x906292313240213090a860a842968694a9419231645091843254918354a165714031612093a853a851a850a8439884a1a3814381a0814251a94190318031
private theorem box17503_10_gram1550_checked : box17503_10_gram1550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1548_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1550_run (by decide +kernel)

def box17503_10_gram1548 : Tree 11 := .split 8 0x918375a854a851a851a487a384a1a041 1 8 (162490318342379) box17503_10_gram1549 box17503_10_gram1550
private theorem box17503_10_gram1548_checked : box17503_10_gram1548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1544_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1548_run box17503_10_gram1548_left_eq box17503_10_gram1548_right_eq box17503_10_gram1549_checked box17503_10_gram1550_checked

def box17503_10_gram1544 : Tree 11 := .split 5 0x93814381a285918484a1 1 10 (136319630653016) box17503_10_gram1545 box17503_10_gram1548
private theorem box17503_10_gram1544_checked : box17503_10_gram1544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1534_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1544_run box17503_10_gram1544_left_eq box17503_10_gram1544_right_eq box17503_10_gram1545_checked box17503_10_gram1548_checked

def box17503_10_gram1534 : Tree 11 := .split 1 0x8031 8 10 (-11066392646451) box17503_10_gram1535 box17503_10_gram1544
theorem box17503_10_gram1534_checked : box17503_10_gram1534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1533_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1534_run box17503_10_gram1534_left_eq box17503_10_gram1534_right_eq box17503_10_gram1535_checked box17503_10_gram1544_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
