module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

/-! # Gram checks for row 12133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_14_gram195_run : box12133_14_gram169_right.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram169_right :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram169_right

private def box12133_14_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram169_right 0 0 1 8 (187252933878527) false).map Grid.toRows)
private def box12133_14_gram195_left : Option (Grid 12) := box12133_14_gram195_leftRows.map Grid.ofRows
private theorem box12133_14_gram195_left_eq : splitChild? row12133Orientation.signs box12133_14_gram169_right 0 0 1 8 (187252933878527) false = box12133_14_gram195_left := by decide +kernel

private def box12133_14_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram169_right 0 0 1 8 (187252933878527) true).map Grid.toRows)
private def box12133_14_gram195_right : Option (Grid 12) := box12133_14_gram195_rightRows.map Grid.ofRows
private theorem box12133_14_gram195_right_eq : splitChild? row12133Orientation.signs box12133_14_gram169_right 0 0 1 8 (187252933878527) true = box12133_14_gram195_right := by decide +kernel

private def box12133_14_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram195_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031))).map Grid.toRows)
private def box12133_14_gram196_run0 : Option (Grid 12) := box12133_14_gram196_run0Rows.map Grid.ofRows
private theorem box12133_14_gram196_run0_eq : (box12133_14_gram195_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031)) = box12133_14_gram196_run0 := by decide +kernel

private theorem box12133_14_gram196_run : box12133_14_gram195_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031) = box12133_14_gram196_run0 :=
  box12133_14_gram196_run0_eq

private def box12133_14_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram196_run0 0 0 4 8 (86717954804777) false).map Grid.toRows)
private def box12133_14_gram196_left : Option (Grid 12) := box12133_14_gram196_leftRows.map Grid.ofRows
private theorem box12133_14_gram196_left_eq : splitChild? row12133Orientation.signs box12133_14_gram196_run0 0 0 4 8 (86717954804777) false = box12133_14_gram196_left := by decide +kernel

private def box12133_14_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram196_run0 0 0 4 8 (86717954804777) true).map Grid.toRows)
private def box12133_14_gram196_right : Option (Grid 12) := box12133_14_gram196_rightRows.map Grid.ofRows
private theorem box12133_14_gram196_right_eq : splitChild? row12133Orientation.signs box12133_14_gram196_run0 0 0 4 8 (86717954804777) true = box12133_14_gram196_right := by decide +kernel

private def box12133_14_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram196_left.bind (run row12133Orientation.signs 32 0x321032b421a442b3a25142512130321021bab1a451a4b38443b154a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51531054b85398509851a493849084518343b1b5a1ba519031403154b8539851a4b3849384518343b1b5a154b85398ba8551a4b384938443b1b5a1ba4154b8ba8551a4b384b1845183b58054b8b4985398b198ba8493849184b08443814081a841))).map Grid.toRows)
private def box12133_14_gram197_run0 : Option (Grid 12) := box12133_14_gram197_run0Rows.map Grid.ofRows
private theorem box12133_14_gram197_run0_eq : (box12133_14_gram196_left.bind (run row12133Orientation.signs 32 0x321032b421a442b3a25142512130321021bab1a451a4b38443b154a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51531054b85398509851a493849084518343b1b5a1ba519031403154b8539851a4b3849384518343b1b5a154b85398ba8551a4b384938443b1b5a1ba4154b8ba8551a4b384b1845183b58054b8b4985398b198ba8493849184b08443814081a841)) = box12133_14_gram197_run0 := by decide +kernel

private def box12133_14_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram197_run0.bind (run row12133Orientation.signs 32 0x321032b421a442b3a25142512130321021bab1a451a4b38443b154a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51531054b85398509851a493849084518343b1b5a1ba519031403154b8539851a4))).map Grid.toRows)
private def box12133_14_gram197_run32 : Option (Grid 12) := box12133_14_gram197_run32Rows.map Grid.ofRows
private theorem box12133_14_gram197_run32_eq : (box12133_14_gram197_run0.bind (run row12133Orientation.signs 32 0x321032b421a442b3a25142512130321021bab1a451a4b38443b154a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51531054b85398509851a493849084518343b1b5a1ba519031403154b8539851a4)) = box12133_14_gram197_run32 := by decide +kernel

private def box12133_14_gram197_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram197_run32.bind (run row12133Orientation.signs 8 0x321032b421a442b3a251425121303210))).map Grid.toRows)
private def box12133_14_gram197_run64 : Option (Grid 12) := box12133_14_gram197_run64Rows.map Grid.ofRows
private theorem box12133_14_gram197_run64_eq : (box12133_14_gram197_run32.bind (run row12133Orientation.signs 8 0x321032b421a442b3a251425121303210)) = box12133_14_gram197_run64 := by decide +kernel

private theorem box12133_14_gram197_run : box12133_14_gram196_left.bind (run row12133Orientation.signs 72 0x321032b421a442b3a25142512130321021bab1a451a4b38443b154a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51531054b85398509851a493849084518343b1b5a1ba519031403154b8539851a4b3849384518343b1b5a154b85398ba8551a4b384938443b1b5a1ba4154b8ba8551a4b384b1845183b58054b8b4985398b198ba8493849184b08443814081a841) = box12133_14_gram197_run64 :=
  run_from_eq row12133Orientation.signs 32 40 0x321032b421a442b3a25142512130321021bab1a451a4b38443b154a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51531054b85398509851a493849084518343b1b5a1ba519031403154b8539851a4b3849384518343b1b5a154b85398ba8551a4b384938443b1b5a1ba4154b8ba8551a4b384b1845183b58054b8b4985398b198ba8493849184b08443814081a841 box12133_14_gram197_run0_eq (run_from_eq row12133Orientation.signs 32 8 0x321032b421a442b3a25142512130321021bab1a451a4b38443b154a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51531054b85398509851a493849084518343b1b5a1ba519031403154b8539851a4 box12133_14_gram197_run32_eq (box12133_14_gram197_run64_eq))

def box12133_14_gram197 : Tree 12 := .close 72 0x321032b421a442b3a25142512130321021bab1a451a4b38443b154a1b2a1ba51a251ba4154b8b1a451a45183b5a1ba51531054b85398509851a493849084518343b1b5a1ba519031403154b8539851a4b3849384518343b1b5a154b85398ba8551a4b384938443b1b5a1ba4154b8ba8551a4b384b1845183b58054b8b4985398b198ba8493849184b08443814081a841
private theorem box12133_14_gram197_checked : box12133_14_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram196_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram197_run (by decide +kernel)

private def box12133_14_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram196_right.bind (run row12133Orientation.signs 32 0x54b851a4b5a1ba5154b851a4b5a1ba5154b851a4b5a154b8ba8551a45183b5a154b85398ba8551a49384518343b1b5a154b85398ba8551a4b3849384518343b1b5a154b85398ba8551a4b5a154b8ba85b3849384518343b1b5a15398ba85b3849384518343b1b5a15398ba85b3849384518343b1b5a1538053985098ba85b38493849084518343b1ba419031b580b4985398b198ba84b38493849184b08443814081a841))).map Grid.toRows)
private def box12133_14_gram198_run0 : Option (Grid 12) := box12133_14_gram198_run0Rows.map Grid.ofRows
private theorem box12133_14_gram198_run0_eq : (box12133_14_gram196_right.bind (run row12133Orientation.signs 32 0x54b851a4b5a1ba5154b851a4b5a1ba5154b851a4b5a154b8ba8551a45183b5a154b85398ba8551a49384518343b1b5a154b85398ba8551a4b3849384518343b1b5a154b85398ba8551a4b5a154b8ba85b3849384518343b1b5a15398ba85b3849384518343b1b5a15398ba85b3849384518343b1b5a1538053985098ba85b38493849084518343b1ba419031b580b4985398b198ba84b38493849184b08443814081a841)) = box12133_14_gram198_run0 := by decide +kernel

private def box12133_14_gram198_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram198_run0.bind (run row12133Orientation.signs 32 0x54b851a4b5a1ba5154b851a4b5a1ba5154b851a4b5a154b8ba8551a45183b5a154b85398ba8551a49384518343b1b5a154b85398ba8551a4b3849384518343b1b5a154b85398ba8551a4b5a154b8ba85b3849384518343b1b5a15398ba85b38493845183))).map Grid.toRows)
private def box12133_14_gram198_run32 : Option (Grid 12) := box12133_14_gram198_run32Rows.map Grid.ofRows
private theorem box12133_14_gram198_run32_eq : (box12133_14_gram198_run0.bind (run row12133Orientation.signs 32 0x54b851a4b5a1ba5154b851a4b5a1ba5154b851a4b5a154b8ba8551a45183b5a154b85398ba8551a49384518343b1b5a154b85398ba8551a4b3849384518343b1b5a154b85398ba8551a4b5a154b8ba85b3849384518343b1b5a15398ba85b38493845183)) = box12133_14_gram198_run32 := by decide +kernel

private def box12133_14_gram198_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram198_run32.bind (run row12133Orientation.signs 18 0x54b851a4b5a1ba5154b851a4b5a1ba5154b851a4b5a154b8ba8551a45183b5a154b85398))).map Grid.toRows)
private def box12133_14_gram198_run64 : Option (Grid 12) := box12133_14_gram198_run64Rows.map Grid.ofRows
private theorem box12133_14_gram198_run64_eq : (box12133_14_gram198_run32.bind (run row12133Orientation.signs 18 0x54b851a4b5a1ba5154b851a4b5a1ba5154b851a4b5a154b8ba8551a45183b5a154b85398)) = box12133_14_gram198_run64 := by decide +kernel

private theorem box12133_14_gram198_run : box12133_14_gram196_right.bind (run row12133Orientation.signs 82 0x54b851a4b5a1ba5154b851a4b5a1ba5154b851a4b5a154b8ba8551a45183b5a154b85398ba8551a49384518343b1b5a154b85398ba8551a4b3849384518343b1b5a154b85398ba8551a4b5a154b8ba85b3849384518343b1b5a15398ba85b3849384518343b1b5a15398ba85b3849384518343b1b5a1538053985098ba85b38493849084518343b1ba419031b580b4985398b198ba84b38493849184b08443814081a841) = box12133_14_gram198_run64 :=
  run_from_eq row12133Orientation.signs 32 50 0x54b851a4b5a1ba5154b851a4b5a1ba5154b851a4b5a154b8ba8551a45183b5a154b85398ba8551a49384518343b1b5a154b85398ba8551a4b3849384518343b1b5a154b85398ba8551a4b5a154b8ba85b3849384518343b1b5a15398ba85b3849384518343b1b5a15398ba85b3849384518343b1b5a1538053985098ba85b38493849084518343b1ba419031b580b4985398b198ba84b38493849184b08443814081a841 box12133_14_gram198_run0_eq (run_from_eq row12133Orientation.signs 32 18 0x54b851a4b5a1ba5154b851a4b5a1ba5154b851a4b5a154b8ba8551a45183b5a154b85398ba8551a49384518343b1b5a154b85398ba8551a4b3849384518343b1b5a154b85398ba8551a4b5a154b8ba85b3849384518343b1b5a15398ba85b38493845183 box12133_14_gram198_run32_eq (box12133_14_gram198_run64_eq))

private def box12133_14_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram198_run64 0 0 1 10 (62631685911921) false).map Grid.toRows)
private def box12133_14_gram198_left : Option (Grid 12) := box12133_14_gram198_leftRows.map Grid.ofRows
private theorem box12133_14_gram198_left_eq : splitChild? row12133Orientation.signs box12133_14_gram198_run64 0 0 1 10 (62631685911921) false = box12133_14_gram198_left := by decide +kernel

private def box12133_14_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram198_run64 0 0 1 10 (62631685911921) true).map Grid.toRows)
private def box12133_14_gram198_right : Option (Grid 12) := box12133_14_gram198_rightRows.map Grid.ofRows
private theorem box12133_14_gram198_right_eq : splitChild? row12133Orientation.signs box12133_14_gram198_run64 0 0 1 10 (62631685911921) true = box12133_14_gram198_right := by decide +kernel

private def box12133_14_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram198_left.bind (run row12133Orientation.signs 32 0xb3212130321021bab1a4b384b1a243b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b384518343b1b7a1b2a1ba51a251ba41531054b853985098a6b7b7a6b1a451a4b3849384518343b1b7a1b5a1ba51ba41531095b854b85098a6b7b7a6b1a451a45183b7a1b5a1ba51531095b854b85098a6b751a4b5a195b854b8ba8551a4b5a1ba51ba41a841))).map Grid.toRows)
private def box12133_14_gram199_run0 : Option (Grid 12) := box12133_14_gram199_run0Rows.map Grid.ofRows
private theorem box12133_14_gram199_run0_eq : (box12133_14_gram198_left.bind (run row12133Orientation.signs 32 0xb3212130321021bab1a4b384b1a243b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b384518343b1b7a1b2a1ba51a251ba41531054b853985098a6b7b7a6b1a451a4b3849384518343b1b7a1b5a1ba51ba41531095b854b85098a6b7b7a6b1a451a45183b7a1b5a1ba51531095b854b85098a6b751a4b5a195b854b8ba8551a4b5a1ba51ba41a841)) = box12133_14_gram199_run0 := by decide +kernel

private def box12133_14_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram199_run0.bind (run row12133Orientation.signs 32 0xb3212130321021bab1a4b384b1a243b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b384518343b1b7a1b2a1ba51a251ba41531054b853985098a6b7b7a6b1a451a4b38493845183))).map Grid.toRows)
private def box12133_14_gram199_run32 : Option (Grid 12) := box12133_14_gram199_run32Rows.map Grid.ofRows
private theorem box12133_14_gram199_run32_eq : (box12133_14_gram199_run0.bind (run row12133Orientation.signs 32 0xb3212130321021bab1a4b384b1a243b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b384518343b1b7a1b2a1ba51a251ba41531054b853985098a6b7b7a6b1a451a4b38493845183)) = box12133_14_gram199_run32 := by decide +kernel

private def box12133_14_gram199_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram199_run32.bind (run row12133Orientation.signs 7 0xb3212130321021bab1a4b384b1a2))).map Grid.toRows)
private def box12133_14_gram199_run64 : Option (Grid 12) := box12133_14_gram199_run64Rows.map Grid.ofRows
private theorem box12133_14_gram199_run64_eq : (box12133_14_gram199_run32.bind (run row12133Orientation.signs 7 0xb3212130321021bab1a4b384b1a2)) = box12133_14_gram199_run64 := by decide +kernel

private theorem box12133_14_gram199_run : box12133_14_gram198_left.bind (run row12133Orientation.signs 71 0xb3212130321021bab1a4b384b1a243b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b384518343b1b7a1b2a1ba51a251ba41531054b853985098a6b7b7a6b1a451a4b3849384518343b1b7a1b5a1ba51ba41531095b854b85098a6b7b7a6b1a451a45183b7a1b5a1ba51531095b854b85098a6b751a4b5a195b854b8ba8551a4b5a1ba51ba41a841) = box12133_14_gram199_run64 :=
  run_from_eq row12133Orientation.signs 32 39 0xb3212130321021bab1a4b384b1a243b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b384518343b1b7a1b2a1ba51a251ba41531054b853985098a6b7b7a6b1a451a4b3849384518343b1b7a1b5a1ba51ba41531095b854b85098a6b7b7a6b1a451a45183b7a1b5a1ba51531095b854b85098a6b751a4b5a195b854b8ba8551a4b5a1ba51ba41a841 box12133_14_gram199_run0_eq (run_from_eq row12133Orientation.signs 32 7 0xb3212130321021bab1a4b384b1a243b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b384518343b1b7a1b2a1ba51a251ba41531054b853985098a6b7b7a6b1a451a4b38493845183 box12133_14_gram199_run32_eq (box12133_14_gram199_run64_eq))

def box12133_14_gram199 : Tree 12 := .close 71 0xb3212130321021bab1a4b384b1a243b1a2b1b2a1ba51a251ba412130321021b772b6b7a6b1a451a4b384518343b1b7a1b2a1ba51a251ba41531054b853985098a6b7b7a6b1a451a4b3849384518343b1b7a1b5a1ba51ba41531095b854b85098a6b7b7a6b1a451a45183b7a1b5a1ba51531095b854b85098a6b751a4b5a195b854b8ba8551a4b5a1ba51ba41a841
private theorem box12133_14_gram199_checked : box12133_14_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram198_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram199_run (by decide +kernel)

private def box12133_14_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram198_right.bind (run row12133Orientation.signs 17 0xb2a1ba51a2512130321021b5b1a451a4b5a1b2a1ba5154b8b1a451a4b5a1ba51ba41))).map Grid.toRows)
private def box12133_14_gram200_run0 : Option (Grid 12) := box12133_14_gram200_run0Rows.map Grid.ofRows
private theorem box12133_14_gram200_run0_eq : (box12133_14_gram198_right.bind (run row12133Orientation.signs 17 0xb2a1ba51a2512130321021b5b1a451a4b5a1b2a1ba5154b8b1a451a4b5a1ba51ba41)) = box12133_14_gram200_run0 := by decide +kernel

private theorem box12133_14_gram200_run : box12133_14_gram198_right.bind (run row12133Orientation.signs 17 0xb2a1ba51a2512130321021b5b1a451a4b5a1b2a1ba5154b8b1a451a4b5a1ba51ba41) = box12133_14_gram200_run0 :=
  box12133_14_gram200_run0_eq

def box12133_14_gram200 : Tree 12 := .close 17 0xb2a1ba51a2512130321021b5b1a451a4b5a1b2a1ba5154b8b1a451a4b5a1ba51ba41
private theorem box12133_14_gram200_checked : box12133_14_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram198_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram200_run (by decide +kernel)

def box12133_14_gram198 : Tree 12 := .split 82 0x54b851a4b5a1ba5154b851a4b5a1ba5154b851a4b5a154b8ba8551a45183b5a154b85398ba8551a49384518343b1b5a154b85398ba8551a4b3849384518343b1b5a154b85398ba8551a4b5a154b8ba85b3849384518343b1b5a15398ba85b3849384518343b1b5a15398ba85b3849384518343b1b5a1538053985098ba85b38493849084518343b1ba419031b580b4985398b198ba84b38493849184b08443814081a841 1 10 (62631685911921) box12133_14_gram199 box12133_14_gram200
private theorem box12133_14_gram198_checked : box12133_14_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram196_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram198_run box12133_14_gram198_left_eq box12133_14_gram198_right_eq box12133_14_gram199_checked box12133_14_gram200_checked

def box12133_14_gram196 : Tree 12 := .split 5 0xb580b084403143818031 4 8 (86717954804777) box12133_14_gram197 box12133_14_gram198
private theorem box12133_14_gram196_checked : box12133_14_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram195_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram196_run box12133_14_gram196_left_eq box12133_14_gram196_right_eq box12133_14_gram197_checked box12133_14_gram198_checked

private def box12133_14_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram195_right.bind (run row12133Orientation.signs 12 0xb580b043403143b19041b198b38491844083438140818031))).map Grid.toRows)
private def box12133_14_gram201_run0 : Option (Grid 12) := box12133_14_gram201_run0Rows.map Grid.ofRows
private theorem box12133_14_gram201_run0_eq : (box12133_14_gram195_right.bind (run row12133Orientation.signs 12 0xb580b043403143b19041b198b38491844083438140818031)) = box12133_14_gram201_run0 := by decide +kernel

private theorem box12133_14_gram201_run : box12133_14_gram195_right.bind (run row12133Orientation.signs 12 0xb580b043403143b19041b198b38491844083438140818031) = box12133_14_gram201_run0 :=
  box12133_14_gram201_run0_eq

private def box12133_14_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram201_run0 0 0 4 8 (86717954804777) false).map Grid.toRows)
private def box12133_14_gram201_left : Option (Grid 12) := box12133_14_gram201_leftRows.map Grid.ofRows
private theorem box12133_14_gram201_left_eq : splitChild? row12133Orientation.signs box12133_14_gram201_run0 0 0 4 8 (86717954804777) false = box12133_14_gram201_left := by decide +kernel

private def box12133_14_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram201_run0 0 0 4 8 (86717954804777) true).map Grid.toRows)
private def box12133_14_gram201_right : Option (Grid 12) := box12133_14_gram201_rightRows.map Grid.ofRows
private theorem box12133_14_gram201_right_eq : splitChild? row12133Orientation.signs box12133_14_gram201_run0 0 0 4 8 (86717954804777) true = box12133_14_gram201_right := by decide +kernel

private def box12133_14_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram201_left.bind (run row12133Orientation.signs 19 0x108551a454b8b5a1ba51ba41b580b1985198ba8551a4ba84b043a84154b8b498b384b1848143))).map Grid.toRows)
private def box12133_14_gram202_run0 : Option (Grid 12) := box12133_14_gram202_run0Rows.map Grid.ofRows
private theorem box12133_14_gram202_run0_eq : (box12133_14_gram201_left.bind (run row12133Orientation.signs 19 0x108551a454b8b5a1ba51ba41b580b1985198ba8551a4ba84b043a84154b8b498b384b1848143)) = box12133_14_gram202_run0 := by decide +kernel

private theorem box12133_14_gram202_run : box12133_14_gram201_left.bind (run row12133Orientation.signs 19 0x108551a454b8b5a1ba51ba41b580b1985198ba8551a4ba84b043a84154b8b498b384b1848143) = box12133_14_gram202_run0 :=
  box12133_14_gram202_run0_eq

def box12133_14_gram202 : Tree 12 := .close 19 0x108551a454b8b5a1ba51ba41b580b1985198ba8551a4ba84b043a84154b8b498b384b1848143
private theorem box12133_14_gram202_checked : box12133_14_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram201_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram202_run (by decide +kernel)

private def box12133_14_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram201_right.bind (run row12133Orientation.signs 32 0xb32121303210b19821b581b4b1a451a4b384518343b1b5a1b2a1ba51a251ba412130531054b8539850983295a1b4b1a451a493849084518343b1b5a1ba51ba4140319280531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4938443b1b5a1ba51ba4154b8b1a451a4b5a154b8ba85a8b451a45183b580538054b853985098ba85a8b493849084b04343b1ba414031b580ba85ba84b384b184b04343b1b580b498b198b3849184b084a841))).map Grid.toRows)
private def box12133_14_gram203_run0 : Option (Grid 12) := box12133_14_gram203_run0Rows.map Grid.ofRows
private theorem box12133_14_gram203_run0_eq : (box12133_14_gram201_right.bind (run row12133Orientation.signs 32 0xb32121303210b19821b581b4b1a451a4b384518343b1b5a1b2a1ba51a251ba412130531054b8539850983295a1b4b1a451a493849084518343b1b5a1ba51ba4140319280531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4938443b1b5a1ba51ba4154b8b1a451a4b5a154b8ba85a8b451a45183b580538054b853985098ba85a8b493849084b04343b1ba414031b580ba85ba84b384b184b04343b1b580b498b198b3849184b084a841)) = box12133_14_gram203_run0 := by decide +kernel

private def box12133_14_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram203_run0.bind (run row12133Orientation.signs 32 0xb32121303210b19821b581b4b1a451a4b384518343b1b5a1b2a1ba51a251ba412130531054b8539850983295a1b4b1a451a493849084518343b1b5a1ba51ba4140319280531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4938443b1b5a1ba51ba4154b8b1a451a4b5a1))).map Grid.toRows)
private def box12133_14_gram203_run32 : Option (Grid 12) := box12133_14_gram203_run32Rows.map Grid.ofRows
private theorem box12133_14_gram203_run32_eq : (box12133_14_gram203_run0.bind (run row12133Orientation.signs 32 0xb32121303210b19821b581b4b1a451a4b384518343b1b5a1b2a1ba51a251ba412130531054b8539850983295a1b4b1a451a493849084518343b1b5a1ba51ba4140319280531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4938443b1b5a1ba51ba4154b8b1a451a4b5a1)) = box12133_14_gram203_run32 := by decide +kernel

private def box12133_14_gram203_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram203_run32.bind (run row12133Orientation.signs 27 0xb32121303210b19821b581b4b1a451a4b384518343b1b5a1b2a1ba51a251ba412130531054b8539850983295a1b4b1a451a493849084))).map Grid.toRows)
private def box12133_14_gram203_run64 : Option (Grid 12) := box12133_14_gram203_run64Rows.map Grid.ofRows
private theorem box12133_14_gram203_run64_eq : (box12133_14_gram203_run32.bind (run row12133Orientation.signs 27 0xb32121303210b19821b581b4b1a451a4b384518343b1b5a1b2a1ba51a251ba412130531054b8539850983295a1b4b1a451a493849084)) = box12133_14_gram203_run64 := by decide +kernel

private theorem box12133_14_gram203_run : box12133_14_gram201_right.bind (run row12133Orientation.signs 91 0xb32121303210b19821b581b4b1a451a4b384518343b1b5a1b2a1ba51a251ba412130531054b8539850983295a1b4b1a451a493849084518343b1b5a1ba51ba4140319280531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4938443b1b5a1ba51ba4154b8b1a451a4b5a154b8ba85a8b451a45183b580538054b853985098ba85a8b493849084b04343b1ba414031b580ba85ba84b384b184b04343b1b580b498b198b3849184b084a841) = box12133_14_gram203_run64 :=
  run_from_eq row12133Orientation.signs 32 59 0xb32121303210b19821b581b4b1a451a4b384518343b1b5a1b2a1ba51a251ba412130531054b8539850983295a1b4b1a451a493849084518343b1b5a1ba51ba4140319280531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4938443b1b5a1ba51ba4154b8b1a451a4b5a154b8ba85a8b451a45183b580538054b853985098ba85a8b493849084b04343b1ba414031b580ba85ba84b384b184b04343b1b580b498b198b3849184b084a841 box12133_14_gram203_run0_eq (run_from_eq row12133Orientation.signs 32 27 0xb32121303210b19821b581b4b1a451a4b384518343b1b5a1b2a1ba51a251ba412130531054b8539850983295a1b4b1a451a493849084518343b1b5a1ba51ba4140319280531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4938443b1b5a1ba51ba4154b8b1a451a4b5a1 box12133_14_gram203_run32_eq (box12133_14_gram203_run64_eq))

def box12133_14_gram203 : Tree 12 := .close 91 0xb32121303210b19821b581b4b1a451a4b384518343b1b5a1b2a1ba51a251ba412130531054b8539850983295a1b4b1a451a493849084518343b1b5a1ba51ba4140319280531054b85398b1a451a4b3849384518343b1b5a1ba51ba4154b85398b1a451a4938443b1b5a1ba51ba4154b8b1a451a4b5a154b8ba85a8b451a45183b580538054b853985098ba85a8b493849084b04343b1ba414031b580ba85ba84b384b184b04343b1b580b498b198b3849184b084a841
private theorem box12133_14_gram203_checked : box12133_14_gram203.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram201_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram203_run (by decide +kernel)

def box12133_14_gram201 : Tree 12 := .split 12 0xb580b043403143b19041b198b38491844083438140818031 4 8 (86717954804777) box12133_14_gram202 box12133_14_gram203
private theorem box12133_14_gram201_checked : box12133_14_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram195_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram201_run box12133_14_gram201_left_eq box12133_14_gram201_right_eq box12133_14_gram202_checked box12133_14_gram203_checked

def box12133_14_gram195 : Tree 12 := .split 0 0x0 1 8 (187252933878527) box12133_14_gram196 box12133_14_gram201
theorem box12133_14_gram195_checked : box12133_14_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram169_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram195_run box12133_14_gram195_left_eq box12133_14_gram195_right_eq box12133_14_gram196_checked box12133_14_gram201_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
