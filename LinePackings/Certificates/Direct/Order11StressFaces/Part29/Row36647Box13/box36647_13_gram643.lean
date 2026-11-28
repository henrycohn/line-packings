module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram642_left.bind (run row36647Orientation.signs 3 0x9154a4514051))).map Grid.toRows)
private def box36647_13_gram643_run0 : Option (Grid 11) := box36647_13_gram643_run0Rows.map Grid.ofRows
private theorem box36647_13_gram643_run0_eq : (box36647_13_gram642_left.bind (run row36647Orientation.signs 3 0x9154a4514051)) = box36647_13_gram643_run0 := by decide +kernel

private theorem box36647_13_gram643_run : box36647_13_gram642_left.bind (run row36647Orientation.signs 3 0x9154a4514051) = box36647_13_gram643_run0 :=
  box36647_13_gram643_run0_eq

private def box36647_13_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram643_run0 0 0 4 6 (-175480232555113) false).map Grid.toRows)
private def box36647_13_gram643_left : Option (Grid 11) := box36647_13_gram643_leftRows.map Grid.ofRows
private theorem box36647_13_gram643_left_eq : splitChild? row36647Orientation.signs box36647_13_gram643_run0 0 0 4 6 (-175480232555113) false = box36647_13_gram643_left := by decide +kernel

private def box36647_13_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram643_run0 0 0 4 6 (-175480232555113) true).map Grid.toRows)
private def box36647_13_gram643_right : Option (Grid 11) := box36647_13_gram643_rightRows.map Grid.ofRows
private theorem box36647_13_gram643_right_eq : splitChild? row36647Orientation.signs box36647_13_gram643_run0 0 0 4 6 (-175480232555113) true = box36647_13_gram643_right := by decide +kernel

private def box36647_13_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram643_left.bind (run row36647Orientation.signs 3 0x749686946194))).map Grid.toRows)
private def box36647_13_gram644_run0 : Option (Grid 11) := box36647_13_gram644_run0Rows.map Grid.ofRows
private theorem box36647_13_gram644_run0_eq : (box36647_13_gram643_left.bind (run row36647Orientation.signs 3 0x749686946194)) = box36647_13_gram644_run0 := by decide +kernel

private theorem box36647_13_gram644_run : box36647_13_gram643_left.bind (run row36647Orientation.signs 3 0x749686946194) = box36647_13_gram644_run0 :=
  box36647_13_gram644_run0_eq

private def box36647_13_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram644_run0 0 0 5 6 (187858038704699) false).map Grid.toRows)
private def box36647_13_gram644_left : Option (Grid 11) := box36647_13_gram644_leftRows.map Grid.ofRows
private theorem box36647_13_gram644_left_eq : splitChild? row36647Orientation.signs box36647_13_gram644_run0 0 0 5 6 (187858038704699) false = box36647_13_gram644_left := by decide +kernel

private def box36647_13_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram644_run0 0 0 5 6 (187858038704699) true).map Grid.toRows)
private def box36647_13_gram644_right : Option (Grid 11) := box36647_13_gram644_rightRows.map Grid.ofRows
private theorem box36647_13_gram644_right_eq : splitChild? row36647Orientation.signs box36647_13_gram644_run0 0 0 5 6 (187858038704699) true = box36647_13_gram644_right := by decide +kernel

private def box36647_13_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram644_left.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a56175637250626052327085a67496927686a576a521a5a175a0625062a75260525061704185a682a66175a765a2657165))).map Grid.toRows)
private def box36647_13_gram645_run0 : Option (Grid 11) := box36647_13_gram645_run0Rows.map Grid.ofRows
private theorem box36647_13_gram645_run0_eq : (box36647_13_gram644_left.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a56175637250626052327085a67496927686a576a521a5a175a0625062a75260525061704185a682a66175a765a2657165)) = box36647_13_gram645_run0 := by decide +kernel

private def box36647_13_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram645_run0.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a56175637250626052327085a67496927686a576a521a5a175a0625062a7526052))).map Grid.toRows)
private def box36647_13_gram645_run8 : Option (Grid 11) := box36647_13_gram645_run8Rows.map Grid.ofRows
private theorem box36647_13_gram645_run8_eq : (box36647_13_gram645_run0.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a56175637250626052327085a67496927686a576a521a5a175a0625062a7526052)) = box36647_13_gram645_run8 := by decide +kernel

private def box36647_13_gram645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram645_run8.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a56175637250626052327085a674969276))).map Grid.toRows)
private def box36647_13_gram645_run16 : Option (Grid 11) := box36647_13_gram645_run16Rows.map Grid.ofRows
private theorem box36647_13_gram645_run16_eq : (box36647_13_gram645_run8.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a56175637250626052327085a674969276)) = box36647_13_gram645_run16 := by decide +kernel

private def box36647_13_gram645_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram645_run16.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a5))).map Grid.toRows)
private def box36647_13_gram645_run24 : Option (Grid 11) := box36647_13_gram645_run24Rows.map Grid.ofRows
private theorem box36647_13_gram645_run24_eq : (box36647_13_gram645_run16.bind (run row36647Orientation.signs 8 0x85a686a585a686a585a686a585a686a585a686a5)) = box36647_13_gram645_run24 := by decide +kernel

private def box36647_13_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram645_run24.bind (run row36647Orientation.signs 2 0x85a686a5))).map Grid.toRows)
private def box36647_13_gram645_run32 : Option (Grid 11) := box36647_13_gram645_run32Rows.map Grid.ofRows
private theorem box36647_13_gram645_run32_eq : (box36647_13_gram645_run24.bind (run row36647Orientation.signs 2 0x85a686a5)) = box36647_13_gram645_run32 := by decide +kernel

private theorem box36647_13_gram645_run : box36647_13_gram644_left.bind (run row36647Orientation.signs 34 0x85a686a585a686a585a686a585a686a585a686a56175637250626052327085a67496927686a576a521a5a175a0625062a75260525061704185a682a66175a765a2657165) = box36647_13_gram645_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x85a686a585a686a585a686a585a686a585a686a56175637250626052327085a67496927686a576a521a5a175a0625062a75260525061704185a682a66175a765a2657165 box36647_13_gram645_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x85a686a585a686a585a686a585a686a585a686a56175637250626052327085a67496927686a576a521a5a175a0625062a7526052 box36647_13_gram645_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x85a686a585a686a585a686a585a686a585a686a56175637250626052327085a674969276 box36647_13_gram645_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x85a686a585a686a585a686a585a686a585a686a5 box36647_13_gram645_run24_eq (box36647_13_gram645_run32_eq))))

private def box36647_13_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram645_run32 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram645_left : Option (Grid 11) := box36647_13_gram645_leftRows.map Grid.ofRows
private theorem box36647_13_gram645_left_eq : splitChild? row36647Orientation.signs box36647_13_gram645_run32 0 0 4 5 (14568752610477) false = box36647_13_gram645_left := by decide +kernel

private def box36647_13_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram645_run32 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram645_right : Option (Grid 11) := box36647_13_gram645_rightRows.map Grid.ofRows
private theorem box36647_13_gram645_right_eq : splitChild? row36647Orientation.signs box36647_13_gram645_run32 0 0 4 5 (14568752610477) true = box36647_13_gram645_right := by decide +kernel

private def box36647_13_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram645_left.bind (run row36647Orientation.signs 8 0xa964a954a48242a84296823092a8805432a1823082a931768095a9649854905463725062605232a150614051904185a692a6317686a5a47571656194a9649564915450626052a4515041))).map Grid.toRows)
private def box36647_13_gram646_run0 : Option (Grid 11) := box36647_13_gram646_run0Rows.map Grid.ofRows
private theorem box36647_13_gram646_run0_eq : (box36647_13_gram645_left.bind (run row36647Orientation.signs 8 0xa964a954a48242a84296823092a8805432a1823082a931768095a9649854905463725062605232a150614051904185a692a6317686a5a47571656194a9649564915450626052a4515041)) = box36647_13_gram646_run0 := by decide +kernel

private def box36647_13_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram646_run0.bind (run row36647Orientation.signs 8 0xa964a954a48242a84296823092a8805432a1823082a931768095a9649854905463725062605232a150614051904185a692a6317686a5a4757165))).map Grid.toRows)
private def box36647_13_gram646_run8 : Option (Grid 11) := box36647_13_gram646_run8Rows.map Grid.ofRows
private theorem box36647_13_gram646_run8_eq : (box36647_13_gram646_run0.bind (run row36647Orientation.signs 8 0xa964a954a48242a84296823092a8805432a1823082a931768095a9649854905463725062605232a150614051904185a692a6317686a5a4757165)) = box36647_13_gram646_run8 := by decide +kernel

private def box36647_13_gram646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram646_run8.bind (run row36647Orientation.signs 8 0xa964a954a48242a84296823092a8805432a1823082a931768095a9649854905463725062605232a15061))).map Grid.toRows)
private def box36647_13_gram646_run16 : Option (Grid 11) := box36647_13_gram646_run16Rows.map Grid.ofRows
private theorem box36647_13_gram646_run16_eq : (box36647_13_gram646_run8.bind (run row36647Orientation.signs 8 0xa964a954a48242a84296823092a8805432a1823082a931768095a9649854905463725062605232a15061)) = box36647_13_gram646_run16 := by decide +kernel

private def box36647_13_gram646_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram646_run16.bind (run row36647Orientation.signs 8 0xa964a954a48242a84296823092a8805432a1823082a931768095))).map Grid.toRows)
private def box36647_13_gram646_run24 : Option (Grid 11) := box36647_13_gram646_run24Rows.map Grid.ofRows
private theorem box36647_13_gram646_run24_eq : (box36647_13_gram646_run16.bind (run row36647Orientation.signs 8 0xa964a954a48242a84296823092a8805432a1823082a931768095)) = box36647_13_gram646_run24 := by decide +kernel

private def box36647_13_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram646_run24.bind (run row36647Orientation.signs 5 0xa964a954a48242a84296))).map Grid.toRows)
private def box36647_13_gram646_run32 : Option (Grid 11) := box36647_13_gram646_run32Rows.map Grid.ofRows
private theorem box36647_13_gram646_run32_eq : (box36647_13_gram646_run24.bind (run row36647Orientation.signs 5 0xa964a954a48242a84296)) = box36647_13_gram646_run32 := by decide +kernel

private theorem box36647_13_gram646_run : box36647_13_gram645_left.bind (run row36647Orientation.signs 37 0xa964a954a48242a84296823092a8805432a1823082a931768095a9649854905463725062605232a150614051904185a692a6317686a5a47571656194a9649564915450626052a4515041) = box36647_13_gram646_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0xa964a954a48242a84296823092a8805432a1823082a931768095a9649854905463725062605232a150614051904185a692a6317686a5a47571656194a9649564915450626052a4515041 box36647_13_gram646_run0_eq (run_from_eq row36647Orientation.signs 8 21 0xa964a954a48242a84296823092a8805432a1823082a931768095a9649854905463725062605232a150614051904185a692a6317686a5a4757165 box36647_13_gram646_run8_eq (run_from_eq row36647Orientation.signs 8 13 0xa964a954a48242a84296823092a8805432a1823082a931768095a9649854905463725062605232a15061 box36647_13_gram646_run16_eq (run_from_eq row36647Orientation.signs 8 5 0xa964a954a48242a84296823092a8805432a1823082a931768095 box36647_13_gram646_run24_eq (box36647_13_gram646_run32_eq))))

def box36647_13_gram646 : Tree 11 := .close 37 0xa964a954a48242a84296823092a8805432a1823082a931768095a9649854905463725062605232a150614051904185a692a6317686a5a47571656194a9649564915450626052a4515041
private theorem box36647_13_gram646_checked : box36647_13_gram646.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram645_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram646_run (by decide +kernel)

private def box36647_13_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram645_right.bind (run row36647Orientation.signs 8 0x506260523270925450614051904170414296619492549154715490544276a4757465956463544251))).map Grid.toRows)
private def box36647_13_gram647_run0 : Option (Grid 11) := box36647_13_gram647_run0Rows.map Grid.ofRows
private theorem box36647_13_gram647_run0_eq : (box36647_13_gram645_right.bind (run row36647Orientation.signs 8 0x506260523270925450614051904170414296619492549154715490544276a4757465956463544251)) = box36647_13_gram647_run0 := by decide +kernel

private def box36647_13_gram647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram647_run0.bind (run row36647Orientation.signs 8 0x506260523270925450614051904170414296619492549154))).map Grid.toRows)
private def box36647_13_gram647_run8 : Option (Grid 11) := box36647_13_gram647_run8Rows.map Grid.ofRows
private theorem box36647_13_gram647_run8_eq : (box36647_13_gram647_run0.bind (run row36647Orientation.signs 8 0x506260523270925450614051904170414296619492549154)) = box36647_13_gram647_run8 := by decide +kernel

private def box36647_13_gram647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram647_run8.bind (run row36647Orientation.signs 4 0x5062605232709254))).map Grid.toRows)
private def box36647_13_gram647_run16 : Option (Grid 11) := box36647_13_gram647_run16Rows.map Grid.ofRows
private theorem box36647_13_gram647_run16_eq : (box36647_13_gram647_run8.bind (run row36647Orientation.signs 4 0x5062605232709254)) = box36647_13_gram647_run16 := by decide +kernel

private theorem box36647_13_gram647_run : box36647_13_gram645_right.bind (run row36647Orientation.signs 20 0x506260523270925450614051904170414296619492549154715490544276a4757465956463544251) = box36647_13_gram647_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x506260523270925450614051904170414296619492549154715490544276a4757465956463544251 box36647_13_gram647_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x506260523270925450614051904170414296619492549154 box36647_13_gram647_run8_eq (box36647_13_gram647_run16_eq))

private def box36647_13_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram647_run16 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram647_left : Option (Grid 11) := box36647_13_gram647_leftRows.map Grid.ofRows
private theorem box36647_13_gram647_left_eq : splitChild? row36647Orientation.signs box36647_13_gram647_run16 0 0 4 6 (-187858038704700) false = box36647_13_gram647_left := by decide +kernel

private def box36647_13_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram647_run16 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram647_right : Option (Grid 11) := box36647_13_gram647_rightRows.map Grid.ofRows
private theorem box36647_13_gram647_right_eq : splitChild? row36647Orientation.signs box36647_13_gram647_run16 0 0 4 6 (-187858038704700) true = box36647_13_gram647_right := by decide +kernel

private def box36647_13_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram647_left.bind (run row36647Orientation.signs 8 0x941090a840a8807686a5a475a9649854875476549154a083a472a0726052a742a3425061704185a97496429580954375a765a4657465a2654265716565946194a964956498547654))).map Grid.toRows)
private def box36647_13_gram648_run0 : Option (Grid 11) := box36647_13_gram648_run0Rows.map Grid.ofRows
private theorem box36647_13_gram648_run0_eq : (box36647_13_gram647_left.bind (run row36647Orientation.signs 8 0x941090a840a8807686a5a475a9649854875476549154a083a472a0726052a742a3425061704185a97496429580954375a765a4657465a2654265716565946194a964956498547654)) = box36647_13_gram648_run0 := by decide +kernel

private def box36647_13_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram648_run0.bind (run row36647Orientation.signs 8 0x941090a840a8807686a5a475a9649854875476549154a083a472a0726052a742a3425061704185a97496429580954375a765a4657465a265))).map Grid.toRows)
private def box36647_13_gram648_run8 : Option (Grid 11) := box36647_13_gram648_run8Rows.map Grid.ofRows
private theorem box36647_13_gram648_run8_eq : (box36647_13_gram648_run0.bind (run row36647Orientation.signs 8 0x941090a840a8807686a5a475a9649854875476549154a083a472a0726052a742a3425061704185a97496429580954375a765a4657465a265)) = box36647_13_gram648_run8 := by decide +kernel

private def box36647_13_gram648_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram648_run8.bind (run row36647Orientation.signs 8 0x941090a840a8807686a5a475a9649854875476549154a083a472a0726052a742a3425061704185a9))).map Grid.toRows)
private def box36647_13_gram648_run16 : Option (Grid 11) := box36647_13_gram648_run16Rows.map Grid.ofRows
private theorem box36647_13_gram648_run16_eq : (box36647_13_gram648_run8.bind (run row36647Orientation.signs 8 0x941090a840a8807686a5a475a9649854875476549154a083a472a0726052a742a3425061704185a9)) = box36647_13_gram648_run16 := by decide +kernel

private def box36647_13_gram648_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram648_run16.bind (run row36647Orientation.signs 8 0x941090a840a8807686a5a475a9649854875476549154a083))).map Grid.toRows)
private def box36647_13_gram648_run24 : Option (Grid 11) := box36647_13_gram648_run24Rows.map Grid.ofRows
private theorem box36647_13_gram648_run24_eq : (box36647_13_gram648_run16.bind (run row36647Orientation.signs 8 0x941090a840a8807686a5a475a9649854875476549154a083)) = box36647_13_gram648_run24 := by decide +kernel

private def box36647_13_gram648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram648_run24.bind (run row36647Orientation.signs 4 0x941090a840a88076))).map Grid.toRows)
private def box36647_13_gram648_run32 : Option (Grid 11) := box36647_13_gram648_run32Rows.map Grid.ofRows
private theorem box36647_13_gram648_run32_eq : (box36647_13_gram648_run24.bind (run row36647Orientation.signs 4 0x941090a840a88076)) = box36647_13_gram648_run32 := by decide +kernel

private theorem box36647_13_gram648_run : box36647_13_gram647_left.bind (run row36647Orientation.signs 36 0x941090a840a8807686a5a475a9649854875476549154a083a472a0726052a742a3425061704185a97496429580954375a765a4657465a2654265716565946194a964956498547654) = box36647_13_gram648_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x941090a840a8807686a5a475a9649854875476549154a083a472a0726052a742a3425061704185a97496429580954375a765a4657465a2654265716565946194a964956498547654 box36647_13_gram648_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x941090a840a8807686a5a475a9649854875476549154a083a472a0726052a742a3425061704185a97496429580954375a765a4657465a265 box36647_13_gram648_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x941090a840a8807686a5a475a9649854875476549154a083a472a0726052a742a3425061704185a9 box36647_13_gram648_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x941090a840a8807686a5a475a9649854875476549154a083 box36647_13_gram648_run24_eq (box36647_13_gram648_run32_eq))))

def box36647_13_gram648 : Tree 11 := .close 36 0x941090a840a8807686a5a475a9649854875476549154a083a472a0726052a742a3425061704185a97496429580954375a765a4657465a2654265716565946194a964956498547654
private theorem box36647_13_gram648_checked : box36647_13_gram648.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram647_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram648_run (by decide +kernel)

private def box36647_13_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram647_right.bind (run row36647Orientation.signs 8 0x9642425121a0a083a072a3427041327043a84296a495809598549254a342a96140517041327085a943a84296a4756194a964985492549154715450626052506190517041a3217496429631762176a46561949564))).map Grid.toRows)
private def box36647_13_gram649_run0 : Option (Grid 11) := box36647_13_gram649_run0Rows.map Grid.ofRows
private theorem box36647_13_gram649_run0_eq : (box36647_13_gram647_right.bind (run row36647Orientation.signs 8 0x9642425121a0a083a072a3427041327043a84296a495809598549254a342a96140517041327085a943a84296a4756194a964985492549154715450626052506190517041a3217496429631762176a46561949564)) = box36647_13_gram649_run0 := by decide +kernel

private def box36647_13_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram649_run0.bind (run row36647Orientation.signs 8 0x9642425121a0a083a072a3427041327043a84296a495809598549254a342a96140517041327085a943a84296a4756194a964985492549154715450626052506190517041))).map Grid.toRows)
private def box36647_13_gram649_run8 : Option (Grid 11) := box36647_13_gram649_run8Rows.map Grid.ofRows
private theorem box36647_13_gram649_run8_eq : (box36647_13_gram649_run0.bind (run row36647Orientation.signs 8 0x9642425121a0a083a072a3427041327043a84296a495809598549254a342a96140517041327085a943a84296a4756194a964985492549154715450626052506190517041)) = box36647_13_gram649_run8 := by decide +kernel

private def box36647_13_gram649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram649_run8.bind (run row36647Orientation.signs 8 0x9642425121a0a083a072a3427041327043a84296a495809598549254a342a96140517041327085a943a84296a4756194a9649854))).map Grid.toRows)
private def box36647_13_gram649_run16 : Option (Grid 11) := box36647_13_gram649_run16Rows.map Grid.ofRows
private theorem box36647_13_gram649_run16_eq : (box36647_13_gram649_run8.bind (run row36647Orientation.signs 8 0x9642425121a0a083a072a3427041327043a84296a495809598549254a342a96140517041327085a943a84296a4756194a9649854)) = box36647_13_gram649_run16 := by decide +kernel

private def box36647_13_gram649_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram649_run16.bind (run row36647Orientation.signs 8 0x9642425121a0a083a072a3427041327043a84296a495809598549254a342a96140517041))).map Grid.toRows)
private def box36647_13_gram649_run24 : Option (Grid 11) := box36647_13_gram649_run24Rows.map Grid.ofRows
private theorem box36647_13_gram649_run24_eq : (box36647_13_gram649_run16.bind (run row36647Orientation.signs 8 0x9642425121a0a083a072a3427041327043a84296a495809598549254a342a96140517041)) = box36647_13_gram649_run24 := by decide +kernel

private def box36647_13_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram649_run24.bind (run row36647Orientation.signs 8 0x9642425121a0a083a072a3427041327043a84296))).map Grid.toRows)
private def box36647_13_gram649_run32 : Option (Grid 11) := box36647_13_gram649_run32Rows.map Grid.ofRows
private theorem box36647_13_gram649_run32_eq : (box36647_13_gram649_run24.bind (run row36647Orientation.signs 8 0x9642425121a0a083a072a3427041327043a84296)) = box36647_13_gram649_run32 := by decide +kernel

private def box36647_13_gram649_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram649_run32.bind (run row36647Orientation.signs 2 0x96424251))).map Grid.toRows)
private def box36647_13_gram649_run40 : Option (Grid 11) := box36647_13_gram649_run40Rows.map Grid.ofRows
private theorem box36647_13_gram649_run40_eq : (box36647_13_gram649_run32.bind (run row36647Orientation.signs 2 0x96424251)) = box36647_13_gram649_run40 := by decide +kernel

private theorem box36647_13_gram649_run : box36647_13_gram647_right.bind (run row36647Orientation.signs 42 0x9642425121a0a083a072a3427041327043a84296a495809598549254a342a96140517041327085a943a84296a4756194a964985492549154715450626052506190517041a3217496429631762176a46561949564) = box36647_13_gram649_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x9642425121a0a083a072a3427041327043a84296a495809598549254a342a96140517041327085a943a84296a4756194a964985492549154715450626052506190517041a3217496429631762176a46561949564 box36647_13_gram649_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x9642425121a0a083a072a3427041327043a84296a495809598549254a342a96140517041327085a943a84296a4756194a964985492549154715450626052506190517041 box36647_13_gram649_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x9642425121a0a083a072a3427041327043a84296a495809598549254a342a96140517041327085a943a84296a4756194a9649854 box36647_13_gram649_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x9642425121a0a083a072a3427041327043a84296a495809598549254a342a96140517041 box36647_13_gram649_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x9642425121a0a083a072a3427041327043a84296 box36647_13_gram649_run32_eq (box36647_13_gram649_run40_eq)))))

def box36647_13_gram649 : Tree 11 := .close 42 0x9642425121a0a083a072a3427041327043a84296a495809598549254a342a96140517041327085a943a84296a4756194a964985492549154715450626052506190517041a3217496429631762176a46561949564
private theorem box36647_13_gram649_checked : box36647_13_gram649.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram647_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram649_run (by decide +kernel)

def box36647_13_gram647 : Tree 11 := .split 20 0x506260523270925450614051904170414296619492549154715490544276a4757465956463544251 4 6 (-187858038704700) box36647_13_gram648 box36647_13_gram649
private theorem box36647_13_gram647_checked : box36647_13_gram647.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram645_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram647_run box36647_13_gram647_left_eq box36647_13_gram647_right_eq box36647_13_gram648_checked box36647_13_gram649_checked

def box36647_13_gram645 : Tree 11 := .split 34 0x85a686a585a686a585a686a585a686a585a686a56175637250626052327085a67496927686a576a521a5a175a0625062a75260525061704185a682a66175a765a2657165 4 5 (14568752610477) box36647_13_gram646 box36647_13_gram647
private theorem box36647_13_gram645_checked : box36647_13_gram645.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram644_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram645_run box36647_13_gram645_left_eq box36647_13_gram645_right_eq box36647_13_gram646_checked box36647_13_gram647_checked

private def box36647_13_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram644_right.bind (run row36647Orientation.signs 8 0x70a880a7a0838073a372a072a752874232a17041a3213270429782a67496317676a572a521a5a7657465a265426571656372a062))).map Grid.toRows)
private def box36647_13_gram650_run0 : Option (Grid 11) := box36647_13_gram650_run0Rows.map Grid.ofRows
private theorem box36647_13_gram650_run0_eq : (box36647_13_gram644_right.bind (run row36647Orientation.signs 8 0x70a880a7a0838073a372a072a752874232a17041a3213270429782a67496317676a572a521a5a7657465a265426571656372a062)) = box36647_13_gram650_run0 := by decide +kernel

private def box36647_13_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram650_run0.bind (run row36647Orientation.signs 8 0x70a880a7a0838073a372a072a752874232a17041a3213270429782a67496317676a572a5))).map Grid.toRows)
private def box36647_13_gram650_run8 : Option (Grid 11) := box36647_13_gram650_run8Rows.map Grid.ofRows
private theorem box36647_13_gram650_run8_eq : (box36647_13_gram650_run0.bind (run row36647Orientation.signs 8 0x70a880a7a0838073a372a072a752874232a17041a3213270429782a67496317676a572a5)) = box36647_13_gram650_run8 := by decide +kernel

private def box36647_13_gram650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram650_run8.bind (run row36647Orientation.signs 8 0x70a880a7a0838073a372a072a752874232a17041))).map Grid.toRows)
private def box36647_13_gram650_run16 : Option (Grid 11) := box36647_13_gram650_run16Rows.map Grid.ofRows
private theorem box36647_13_gram650_run16_eq : (box36647_13_gram650_run8.bind (run row36647Orientation.signs 8 0x70a880a7a0838073a372a072a752874232a17041)) = box36647_13_gram650_run16 := by decide +kernel

private def box36647_13_gram650_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram650_run16.bind (run row36647Orientation.signs 2 0x70a880a7))).map Grid.toRows)
private def box36647_13_gram650_run24 : Option (Grid 11) := box36647_13_gram650_run24Rows.map Grid.ofRows
private theorem box36647_13_gram650_run24_eq : (box36647_13_gram650_run16.bind (run row36647Orientation.signs 2 0x70a880a7)) = box36647_13_gram650_run24 := by decide +kernel

private theorem box36647_13_gram650_run : box36647_13_gram644_right.bind (run row36647Orientation.signs 26 0x70a880a7a0838073a372a072a752874232a17041a3213270429782a67496317676a572a521a5a7657465a265426571656372a062) = box36647_13_gram650_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x70a880a7a0838073a372a072a752874232a17041a3213270429782a67496317676a572a521a5a7657465a265426571656372a062 box36647_13_gram650_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x70a880a7a0838073a372a072a752874232a17041a3213270429782a67496317676a572a5 box36647_13_gram650_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x70a880a7a0838073a372a072a752874232a17041 box36647_13_gram650_run16_eq (box36647_13_gram650_run24_eq)))

def box36647_13_gram650 : Tree 11 := .close 26 0x70a880a7a0838073a372a072a752874232a17041a3213270429782a67496317676a572a521a5a7657465a265426571656372a062
private theorem box36647_13_gram650_checked : box36647_13_gram650.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram644_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram650_run (by decide +kernel)

def box36647_13_gram644 : Tree 11 := .split 3 0x749686946194 5 6 (187858038704699) box36647_13_gram645 box36647_13_gram650
private theorem box36647_13_gram644_checked : box36647_13_gram644.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram643_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram644_run box36647_13_gram644_left_eq box36647_13_gram644_right_eq box36647_13_gram645_checked box36647_13_gram650_checked

private def box36647_13_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram643_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_13_gram651_run0 : Option (Grid 11) := box36647_13_gram651_run0Rows.map Grid.ofRows
private theorem box36647_13_gram651_run0_eq : (box36647_13_gram643_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_13_gram651_run0 := by decide +kernel

private theorem box36647_13_gram651_run : box36647_13_gram643_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_13_gram651_run0 :=
  box36647_13_gram651_run0_eq

private def box36647_13_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram651_run0 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram651_left : Option (Grid 11) := box36647_13_gram651_leftRows.map Grid.ofRows
private theorem box36647_13_gram651_left_eq : splitChild? row36647Orientation.signs box36647_13_gram651_run0 0 0 4 6 (-163102426405526) false = box36647_13_gram651_left := by decide +kernel

private def box36647_13_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram651_run0 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram651_right : Option (Grid 11) := box36647_13_gram651_rightRows.map Grid.ofRows
private theorem box36647_13_gram651_right_eq : splitChild? row36647Orientation.signs box36647_13_gram651_run0 0 0 4 6 (-163102426405526) true = box36647_13_gram651_right := by decide +kernel

private def box36647_13_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram651_left.bind (run row36647Orientation.signs 6 0x82306194986474968694a964))).map Grid.toRows)
private def box36647_13_gram652_run0 : Option (Grid 11) := box36647_13_gram652_run0Rows.map Grid.ofRows
private theorem box36647_13_gram652_run0_eq : (box36647_13_gram651_left.bind (run row36647Orientation.signs 6 0x82306194986474968694a964)) = box36647_13_gram652_run0 := by decide +kernel

private theorem box36647_13_gram652_run : box36647_13_gram651_left.bind (run row36647Orientation.signs 6 0x82306194986474968694a964) = box36647_13_gram652_run0 :=
  box36647_13_gram652_run0_eq

private def box36647_13_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram652_run0 0 0 5 6 (187858038704699) false).map Grid.toRows)
private def box36647_13_gram652_left : Option (Grid 11) := box36647_13_gram652_leftRows.map Grid.ofRows
private theorem box36647_13_gram652_left_eq : splitChild? row36647Orientation.signs box36647_13_gram652_run0 0 0 5 6 (187858038704699) false = box36647_13_gram652_left := by decide +kernel

private def box36647_13_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram652_run0 0 0 5 6 (187858038704699) true).map Grid.toRows)
private def box36647_13_gram652_right : Option (Grid 11) := box36647_13_gram652_rightRows.map Grid.ofRows
private theorem box36647_13_gram652_right_eq : splitChild? row36647Orientation.signs box36647_13_gram652_run0 0 0 5 6 (187858038704699) true = box36647_13_gram652_right := by decide +kernel

private def box36647_13_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram652_left.bind (run row36647Orientation.signs 8 0x6372327076a5a752704185a692a682a621a5a765a2657165))).map Grid.toRows)
private def box36647_13_gram653_run0 : Option (Grid 11) := box36647_13_gram653_run0Rows.map Grid.ofRows
private theorem box36647_13_gram653_run0_eq : (box36647_13_gram652_left.bind (run row36647Orientation.signs 8 0x6372327076a5a752704185a692a682a621a5a765a2657165)) = box36647_13_gram653_run0 := by decide +kernel

private def box36647_13_gram653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram653_run0.bind (run row36647Orientation.signs 4 0x6372327076a5a752))).map Grid.toRows)
private def box36647_13_gram653_run8 : Option (Grid 11) := box36647_13_gram653_run8Rows.map Grid.ofRows
private theorem box36647_13_gram653_run8_eq : (box36647_13_gram653_run0.bind (run row36647Orientation.signs 4 0x6372327076a5a752)) = box36647_13_gram653_run8 := by decide +kernel

private theorem box36647_13_gram653_run : box36647_13_gram652_left.bind (run row36647Orientation.signs 12 0x6372327076a5a752704185a692a682a621a5a765a2657165) = box36647_13_gram653_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x6372327076a5a752704185a692a682a621a5a765a2657165 box36647_13_gram653_run0_eq (box36647_13_gram653_run8_eq)

private def box36647_13_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram653_run8 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram653_left : Option (Grid 11) := box36647_13_gram653_leftRows.map Grid.ofRows
private theorem box36647_13_gram653_left_eq : splitChild? row36647Orientation.signs box36647_13_gram653_run8 0 0 4 5 (14568752610477) false = box36647_13_gram653_left := by decide +kernel

private def box36647_13_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram653_run8 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram653_right : Option (Grid 11) := box36647_13_gram653_rightRows.map Grid.ofRows
private theorem box36647_13_gram653_right_eq : splitChild? row36647Orientation.signs box36647_13_gram653_run8 0 0 4 5 (14568752610477) true = box36647_13_gram653_right := by decide +kernel

private def box36647_13_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram653_left.bind (run row36647Orientation.signs 8 0xa9828230809532a190413154534243a898545062a342a321327085a982a943a8317621766194a96498549254915470619051a321317621a5a175a465426571656194956491546154))).map Grid.toRows)
private def box36647_13_gram654_run0 : Option (Grid 11) := box36647_13_gram654_run0Rows.map Grid.ofRows
private theorem box36647_13_gram654_run0_eq : (box36647_13_gram653_left.bind (run row36647Orientation.signs 8 0xa9828230809532a190413154534243a898545062a342a321327085a982a943a8317621766194a96498549254915470619051a321317621a5a175a465426571656194956491546154)) = box36647_13_gram654_run0 := by decide +kernel

private def box36647_13_gram654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram654_run0.bind (run row36647Orientation.signs 8 0xa9828230809532a190413154534243a898545062a342a321327085a982a943a8317621766194a96498549254915470619051a321317621a5))).map Grid.toRows)
private def box36647_13_gram654_run8 : Option (Grid 11) := box36647_13_gram654_run8Rows.map Grid.ofRows
private theorem box36647_13_gram654_run8_eq : (box36647_13_gram654_run0.bind (run row36647Orientation.signs 8 0xa9828230809532a190413154534243a898545062a342a321327085a982a943a8317621766194a96498549254915470619051a321317621a5)) = box36647_13_gram654_run8 := by decide +kernel

private def box36647_13_gram654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram654_run8.bind (run row36647Orientation.signs 8 0xa9828230809532a190413154534243a898545062a342a321327085a982a943a8317621766194a964))).map Grid.toRows)
private def box36647_13_gram654_run16 : Option (Grid 11) := box36647_13_gram654_run16Rows.map Grid.ofRows
private theorem box36647_13_gram654_run16_eq : (box36647_13_gram654_run8.bind (run row36647Orientation.signs 8 0xa9828230809532a190413154534243a898545062a342a321327085a982a943a8317621766194a964)) = box36647_13_gram654_run16 := by decide +kernel

private def box36647_13_gram654_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram654_run16.bind (run row36647Orientation.signs 8 0xa9828230809532a190413154534243a898545062a342a321))).map Grid.toRows)
private def box36647_13_gram654_run24 : Option (Grid 11) := box36647_13_gram654_run24Rows.map Grid.ofRows
private theorem box36647_13_gram654_run24_eq : (box36647_13_gram654_run16.bind (run row36647Orientation.signs 8 0xa9828230809532a190413154534243a898545062a342a321)) = box36647_13_gram654_run24 := by decide +kernel

private def box36647_13_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram654_run24.bind (run row36647Orientation.signs 4 0xa9828230809532a1))).map Grid.toRows)
private def box36647_13_gram654_run32 : Option (Grid 11) := box36647_13_gram654_run32Rows.map Grid.ofRows
private theorem box36647_13_gram654_run32_eq : (box36647_13_gram654_run24.bind (run row36647Orientation.signs 4 0xa9828230809532a1)) = box36647_13_gram654_run32 := by decide +kernel

private theorem box36647_13_gram654_run : box36647_13_gram653_left.bind (run row36647Orientation.signs 36 0xa9828230809532a190413154534243a898545062a342a321327085a982a943a8317621766194a96498549254915470619051a321317621a5a175a465426571656194956491546154) = box36647_13_gram654_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa9828230809532a190413154534243a898545062a342a321327085a982a943a8317621766194a96498549254915470619051a321317621a5a175a465426571656194956491546154 box36647_13_gram654_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa9828230809532a190413154534243a898545062a342a321327085a982a943a8317621766194a96498549254915470619051a321317621a5 box36647_13_gram654_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa9828230809532a190413154534243a898545062a342a321327085a982a943a8317621766194a964 box36647_13_gram654_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa9828230809532a190413154534243a898545062a342a321 box36647_13_gram654_run24_eq (box36647_13_gram654_run32_eq))))

def box36647_13_gram654 : Tree 11 := .close 36 0xa9828230809532a190413154534243a898545062a342a321327085a982a943a8317621766194a96498549254915470619051a321317621a5a175a465426571656194956491546154
private theorem box36647_13_gram654_checked : box36647_13_gram654.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram653_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram654_run (by decide +kernel)

private def box36647_13_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram653_right.bind (run row36647Orientation.signs 8 0x4296925485a9429621656194a9649254915442514296a465746595646154a062))).map Grid.toRows)
private def box36647_13_gram655_run0 : Option (Grid 11) := box36647_13_gram655_run0Rows.map Grid.ofRows
private theorem box36647_13_gram655_run0_eq : (box36647_13_gram653_right.bind (run row36647Orientation.signs 8 0x4296925485a9429621656194a9649254915442514296a465746595646154a062)) = box36647_13_gram655_run0 := by decide +kernel

private def box36647_13_gram655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram655_run0.bind (run row36647Orientation.signs 8 0x4296925485a9429621656194a9649254))).map Grid.toRows)
private def box36647_13_gram655_run8 : Option (Grid 11) := box36647_13_gram655_run8Rows.map Grid.ofRows
private theorem box36647_13_gram655_run8_eq : (box36647_13_gram655_run0.bind (run row36647Orientation.signs 8 0x4296925485a9429621656194a9649254)) = box36647_13_gram655_run8 := by decide +kernel

private theorem box36647_13_gram655_run : box36647_13_gram653_right.bind (run row36647Orientation.signs 16 0x4296925485a9429621656194a9649254915442514296a465746595646154a062) = box36647_13_gram655_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x4296925485a9429621656194a9649254915442514296a465746595646154a062 box36647_13_gram655_run0_eq (box36647_13_gram655_run8_eq)

private def box36647_13_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram655_run8 0 0 4 5 (20757655685270) false).map Grid.toRows)
private def box36647_13_gram655_left : Option (Grid 11) := box36647_13_gram655_leftRows.map Grid.ofRows
private theorem box36647_13_gram655_left_eq : splitChild? row36647Orientation.signs box36647_13_gram655_run8 0 0 4 5 (20757655685270) false = box36647_13_gram655_left := by decide +kernel

private def box36647_13_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram655_run8 0 0 4 5 (20757655685270) true).map Grid.toRows)
private def box36647_13_gram655_right : Option (Grid 11) := box36647_13_gram655_rightRows.map Grid.ofRows
private theorem box36647_13_gram655_right_eq : splitChild? row36647Orientation.signs box36647_13_gram655_run8 0 0 4 5 (20757655685270) true = box36647_13_gram655_right := by decide +kernel

private def box36647_13_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram655_left.bind (run row36647Orientation.signs 8 0xa210a098809598542154a08350626052a342a961a0619051904185a943a8429680952165619498549254915450626052a961a32185a93176a175a465216561949564915471546154425190515041))).map Grid.toRows)
private def box36647_13_gram656_run0 : Option (Grid 11) := box36647_13_gram656_run0Rows.map Grid.ofRows
private theorem box36647_13_gram656_run0_eq : (box36647_13_gram655_left.bind (run row36647Orientation.signs 8 0xa210a098809598542154a08350626052a342a961a0619051904185a943a8429680952165619498549254915450626052a961a32185a93176a175a465216561949564915471546154425190515041)) = box36647_13_gram656_run0 := by decide +kernel

private def box36647_13_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram656_run0.bind (run row36647Orientation.signs 8 0xa210a098809598542154a08350626052a342a961a0619051904185a943a8429680952165619498549254915450626052a961a32185a93176a175a4652165))).map Grid.toRows)
private def box36647_13_gram656_run8 : Option (Grid 11) := box36647_13_gram656_run8Rows.map Grid.ofRows
private theorem box36647_13_gram656_run8_eq : (box36647_13_gram656_run0.bind (run row36647Orientation.signs 8 0xa210a098809598542154a08350626052a342a961a0619051904185a943a8429680952165619498549254915450626052a961a32185a93176a175a4652165)) = box36647_13_gram656_run8 := by decide +kernel

private def box36647_13_gram656_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram656_run8.bind (run row36647Orientation.signs 8 0xa210a098809598542154a08350626052a342a961a0619051904185a943a842968095216561949854925491545062))).map Grid.toRows)
private def box36647_13_gram656_run16 : Option (Grid 11) := box36647_13_gram656_run16Rows.map Grid.ofRows
private theorem box36647_13_gram656_run16_eq : (box36647_13_gram656_run8.bind (run row36647Orientation.signs 8 0xa210a098809598542154a08350626052a342a961a0619051904185a943a842968095216561949854925491545062)) = box36647_13_gram656_run16 := by decide +kernel

private def box36647_13_gram656_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram656_run16.bind (run row36647Orientation.signs 8 0xa210a098809598542154a08350626052a342a961a0619051904185a943a8))).map Grid.toRows)
private def box36647_13_gram656_run24 : Option (Grid 11) := box36647_13_gram656_run24Rows.map Grid.ofRows
private theorem box36647_13_gram656_run24_eq : (box36647_13_gram656_run16.bind (run row36647Orientation.signs 8 0xa210a098809598542154a08350626052a342a961a0619051904185a943a8)) = box36647_13_gram656_run24 := by decide +kernel

private def box36647_13_gram656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram656_run24.bind (run row36647Orientation.signs 7 0xa210a098809598542154a0835062))).map Grid.toRows)
private def box36647_13_gram656_run32 : Option (Grid 11) := box36647_13_gram656_run32Rows.map Grid.ofRows
private theorem box36647_13_gram656_run32_eq : (box36647_13_gram656_run24.bind (run row36647Orientation.signs 7 0xa210a098809598542154a0835062)) = box36647_13_gram656_run32 := by decide +kernel

private theorem box36647_13_gram656_run : box36647_13_gram655_left.bind (run row36647Orientation.signs 39 0xa210a098809598542154a08350626052a342a961a0619051904185a943a8429680952165619498549254915450626052a961a32185a93176a175a465216561949564915471546154425190515041) = box36647_13_gram656_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0xa210a098809598542154a08350626052a342a961a0619051904185a943a8429680952165619498549254915450626052a961a32185a93176a175a465216561949564915471546154425190515041 box36647_13_gram656_run0_eq (run_from_eq row36647Orientation.signs 8 23 0xa210a098809598542154a08350626052a342a961a0619051904185a943a8429680952165619498549254915450626052a961a32185a93176a175a4652165 box36647_13_gram656_run8_eq (run_from_eq row36647Orientation.signs 8 15 0xa210a098809598542154a08350626052a342a961a0619051904185a943a842968095216561949854925491545062 box36647_13_gram656_run16_eq (run_from_eq row36647Orientation.signs 8 7 0xa210a098809598542154a08350626052a342a961a0619051904185a943a8 box36647_13_gram656_run24_eq (box36647_13_gram656_run32_eq))))

def box36647_13_gram656 : Tree 11 := .close 39 0xa210a098809598542154a08350626052a342a961a0619051904185a943a8429680952165619498549254915450626052a961a32185a93176a175a465216561949564915471546154425190515041
private theorem box36647_13_gram656_checked : box36647_13_gram656.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram655_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram656_run (by decide +kernel)

private def box36647_13_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram655_right.bind (run row36647Orientation.signs 8 0xa210a098809590859854a083a342a961a06190519041a321502185a931978095437574657165a964956498549154615421545062a4526052425190515041))).map Grid.toRows)
private def box36647_13_gram657_run0 : Option (Grid 11) := box36647_13_gram657_run0Rows.map Grid.ofRows
private theorem box36647_13_gram657_run0_eq : (box36647_13_gram655_right.bind (run row36647Orientation.signs 8 0xa210a098809590859854a083a342a961a06190519041a321502185a931978095437574657165a964956498549154615421545062a4526052425190515041)) = box36647_13_gram657_run0 := by decide +kernel

private def box36647_13_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram657_run0.bind (run row36647Orientation.signs 8 0xa210a098809590859854a083a342a961a06190519041a321502185a931978095437574657165a964956498549154))).map Grid.toRows)
private def box36647_13_gram657_run8 : Option (Grid 11) := box36647_13_gram657_run8Rows.map Grid.ofRows
private theorem box36647_13_gram657_run8_eq : (box36647_13_gram657_run0.bind (run row36647Orientation.signs 8 0xa210a098809590859854a083a342a961a06190519041a321502185a931978095437574657165a964956498549154)) = box36647_13_gram657_run8 := by decide +kernel

private def box36647_13_gram657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram657_run8.bind (run row36647Orientation.signs 8 0xa210a098809590859854a083a342a961a06190519041a321502185a93197))).map Grid.toRows)
private def box36647_13_gram657_run16 : Option (Grid 11) := box36647_13_gram657_run16Rows.map Grid.ofRows
private theorem box36647_13_gram657_run16_eq : (box36647_13_gram657_run8.bind (run row36647Orientation.signs 8 0xa210a098809590859854a083a342a961a06190519041a321502185a93197)) = box36647_13_gram657_run16 := by decide +kernel

private def box36647_13_gram657_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram657_run16.bind (run row36647Orientation.signs 7 0xa210a098809590859854a083a342))).map Grid.toRows)
private def box36647_13_gram657_run24 : Option (Grid 11) := box36647_13_gram657_run24Rows.map Grid.ofRows
private theorem box36647_13_gram657_run24_eq : (box36647_13_gram657_run16.bind (run row36647Orientation.signs 7 0xa210a098809590859854a083a342)) = box36647_13_gram657_run24 := by decide +kernel

private theorem box36647_13_gram657_run : box36647_13_gram655_right.bind (run row36647Orientation.signs 31 0xa210a098809590859854a083a342a961a06190519041a321502185a931978095437574657165a964956498549154615421545062a4526052425190515041) = box36647_13_gram657_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa210a098809590859854a083a342a961a06190519041a321502185a931978095437574657165a964956498549154615421545062a4526052425190515041 box36647_13_gram657_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa210a098809590859854a083a342a961a06190519041a321502185a931978095437574657165a964956498549154 box36647_13_gram657_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa210a098809590859854a083a342a961a06190519041a321502185a93197 box36647_13_gram657_run16_eq (box36647_13_gram657_run24_eq)))

def box36647_13_gram657 : Tree 11 := .close 31 0xa210a098809590859854a083a342a961a06190519041a321502185a931978095437574657165a964956498549154615421545062a4526052425190515041
private theorem box36647_13_gram657_checked : box36647_13_gram657.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram655_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram657_run (by decide +kernel)

def box36647_13_gram655 : Tree 11 := .split 16 0x4296925485a9429621656194a9649254915442514296a465746595646154a062 4 5 (20757655685270) box36647_13_gram656 box36647_13_gram657
private theorem box36647_13_gram655_checked : box36647_13_gram655.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram653_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram655_run box36647_13_gram655_left_eq box36647_13_gram655_right_eq box36647_13_gram656_checked box36647_13_gram657_checked

def box36647_13_gram653 : Tree 11 := .split 12 0x6372327076a5a752704185a692a682a621a5a765a2657165 4 5 (14568752610477) box36647_13_gram654 box36647_13_gram655
private theorem box36647_13_gram653_checked : box36647_13_gram653.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram652_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram653_run box36647_13_gram653_left_eq box36647_13_gram653_right_eq box36647_13_gram654_checked box36647_13_gram655_checked

private def box36647_13_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram652_right.bind (run row36647Orientation.signs 8 0x87a2a7828742823082a774964276807676a586726072a7527652874232a17041327082a992a682a6749692764276317672a5a1756175a7657465a2654265716563727652))).map Grid.toRows)
private def box36647_13_gram658_run0 : Option (Grid 11) := box36647_13_gram658_run0Rows.map Grid.ofRows
private theorem box36647_13_gram658_run0_eq : (box36647_13_gram652_right.bind (run row36647Orientation.signs 8 0x87a2a7828742823082a774964276807676a586726072a7527652874232a17041327082a992a682a6749692764276317672a5a1756175a7657465a2654265716563727652)) = box36647_13_gram658_run0 := by decide +kernel

private def box36647_13_gram658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram658_run0.bind (run row36647Orientation.signs 8 0x87a2a7828742823082a774964276807676a586726072a7527652874232a17041327082a992a682a6749692764276317672a5a175))).map Grid.toRows)
private def box36647_13_gram658_run8 : Option (Grid 11) := box36647_13_gram658_run8Rows.map Grid.ofRows
private theorem box36647_13_gram658_run8_eq : (box36647_13_gram658_run0.bind (run row36647Orientation.signs 8 0x87a2a7828742823082a774964276807676a586726072a7527652874232a17041327082a992a682a6749692764276317672a5a175)) = box36647_13_gram658_run8 := by decide +kernel

private def box36647_13_gram658_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram658_run8.bind (run row36647Orientation.signs 8 0x87a2a7828742823082a774964276807676a586726072a7527652874232a17041327082a9))).map Grid.toRows)
private def box36647_13_gram658_run16 : Option (Grid 11) := box36647_13_gram658_run16Rows.map Grid.ofRows
private theorem box36647_13_gram658_run16_eq : (box36647_13_gram658_run8.bind (run row36647Orientation.signs 8 0x87a2a7828742823082a774964276807676a586726072a7527652874232a17041327082a9)) = box36647_13_gram658_run16 := by decide +kernel

private def box36647_13_gram658_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram658_run16.bind (run row36647Orientation.signs 8 0x87a2a7828742823082a774964276807676a58672))).map Grid.toRows)
private def box36647_13_gram658_run24 : Option (Grid 11) := box36647_13_gram658_run24Rows.map Grid.ofRows
private theorem box36647_13_gram658_run24_eq : (box36647_13_gram658_run16.bind (run row36647Orientation.signs 8 0x87a2a7828742823082a774964276807676a58672)) = box36647_13_gram658_run24 := by decide +kernel

private def box36647_13_gram658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram658_run24.bind (run row36647Orientation.signs 2 0x87a2a782))).map Grid.toRows)
private def box36647_13_gram658_run32 : Option (Grid 11) := box36647_13_gram658_run32Rows.map Grid.ofRows
private theorem box36647_13_gram658_run32_eq : (box36647_13_gram658_run24.bind (run row36647Orientation.signs 2 0x87a2a782)) = box36647_13_gram658_run32 := by decide +kernel

private theorem box36647_13_gram658_run : box36647_13_gram652_right.bind (run row36647Orientation.signs 34 0x87a2a7828742823082a774964276807676a586726072a7527652874232a17041327082a992a682a6749692764276317672a5a1756175a7657465a2654265716563727652) = box36647_13_gram658_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x87a2a7828742823082a774964276807676a586726072a7527652874232a17041327082a992a682a6749692764276317672a5a1756175a7657465a2654265716563727652 box36647_13_gram658_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x87a2a7828742823082a774964276807676a586726072a7527652874232a17041327082a992a682a6749692764276317672a5a175 box36647_13_gram658_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x87a2a7828742823082a774964276807676a586726072a7527652874232a17041327082a9 box36647_13_gram658_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x87a2a7828742823082a774964276807676a58672 box36647_13_gram658_run24_eq (box36647_13_gram658_run32_eq))))

def box36647_13_gram658 : Tree 11 := .close 34 0x87a2a7828742823082a774964276807676a586726072a7527652874232a17041327082a992a682a6749692764276317672a5a1756175a7657465a2654265716563727652
private theorem box36647_13_gram658_checked : box36647_13_gram658.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram652_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram658_run (by decide +kernel)

def box36647_13_gram652 : Tree 11 := .split 6 0x82306194986474968694a964 5 6 (187858038704699) box36647_13_gram653 box36647_13_gram658
private theorem box36647_13_gram652_checked : box36647_13_gram652.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram651_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram652_run box36647_13_gram652_left_eq box36647_13_gram652_right_eq box36647_13_gram653_checked box36647_13_gram658_checked

private def box36647_13_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram651_right.bind (run row36647Orientation.signs 4 0x4276749561949564))).map Grid.toRows)
private def box36647_13_gram659_run0 : Option (Grid 11) := box36647_13_gram659_run0Rows.map Grid.ofRows
private theorem box36647_13_gram659_run0_eq : (box36647_13_gram651_right.bind (run row36647Orientation.signs 4 0x4276749561949564)) = box36647_13_gram659_run0 := by decide +kernel

private theorem box36647_13_gram659_run : box36647_13_gram651_right.bind (run row36647Orientation.signs 4 0x4276749561949564) = box36647_13_gram659_run0 :=
  box36647_13_gram659_run0_eq

private def box36647_13_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram659_run0 0 0 5 6 (187858038704699) false).map Grid.toRows)
private def box36647_13_gram659_left : Option (Grid 11) := box36647_13_gram659_leftRows.map Grid.ofRows
private theorem box36647_13_gram659_left_eq : splitChild? row36647Orientation.signs box36647_13_gram659_run0 0 0 5 6 (187858038704699) false = box36647_13_gram659_left := by decide +kernel

private def box36647_13_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram659_run0 0 0 5 6 (187858038704699) true).map Grid.toRows)
private def box36647_13_gram659_right : Option (Grid 11) := box36647_13_gram659_rightRows.map Grid.ofRows
private theorem box36647_13_gram659_right_eq : splitChild? row36647Orientation.signs box36647_13_gram659_run0 0 0 5 6 (187858038704699) true = box36647_13_gram659_right := by decide +kernel

private def box36647_13_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram659_left.bind (run row36647Orientation.signs 8 0x82a99864637276a586a4a964a75282a621a5a765a465a265))).map Grid.toRows)
private def box36647_13_gram660_run0 : Option (Grid 11) := box36647_13_gram660_run0Rows.map Grid.ofRows
private theorem box36647_13_gram660_run0_eq : (box36647_13_gram659_left.bind (run row36647Orientation.signs 8 0x82a99864637276a586a4a964a75282a621a5a765a465a265)) = box36647_13_gram660_run0 := by decide +kernel

private def box36647_13_gram660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram660_run0.bind (run row36647Orientation.signs 4 0x82a99864637276a5))).map Grid.toRows)
private def box36647_13_gram660_run8 : Option (Grid 11) := box36647_13_gram660_run8Rows.map Grid.ofRows
private theorem box36647_13_gram660_run8_eq : (box36647_13_gram660_run0.bind (run row36647Orientation.signs 4 0x82a99864637276a5)) = box36647_13_gram660_run8 := by decide +kernel

private theorem box36647_13_gram660_run : box36647_13_gram659_left.bind (run row36647Orientation.signs 12 0x82a99864637276a586a4a964a75282a621a5a765a465a265) = box36647_13_gram660_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x82a99864637276a586a4a964a75282a621a5a765a465a265 box36647_13_gram660_run0_eq (box36647_13_gram660_run8_eq)

private def box36647_13_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram660_run8 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram660_left : Option (Grid 11) := box36647_13_gram660_leftRows.map Grid.ofRows
private theorem box36647_13_gram660_left_eq : splitChild? row36647Orientation.signs box36647_13_gram660_run8 0 0 4 5 (14568752610477) false = box36647_13_gram660_left := by decide +kernel

private def box36647_13_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram660_run8 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram660_right : Option (Grid 11) := box36647_13_gram660_rightRows.map Grid.ofRows
private theorem box36647_13_gram660_right_eq : splitChild? row36647Orientation.signs box36647_13_gram660_run8 0 0 4 5 (14568752610477) true = box36647_13_gram660_right := by decide +kernel

private def box36647_13_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram660_left.bind (run row36647Orientation.signs 8 0x985460529041421085a686a49154715450626052405243a8a46542655041))).map Grid.toRows)
private def box36647_13_gram661_run0 : Option (Grid 11) := box36647_13_gram661_run0Rows.map Grid.ofRows
private theorem box36647_13_gram661_run0_eq : (box36647_13_gram660_left.bind (run row36647Orientation.signs 8 0x985460529041421085a686a49154715450626052405243a8a46542655041)) = box36647_13_gram661_run0 := by decide +kernel

private def box36647_13_gram661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram661_run0.bind (run row36647Orientation.signs 7 0x985460529041421085a686a49154))).map Grid.toRows)
private def box36647_13_gram661_run8 : Option (Grid 11) := box36647_13_gram661_run8Rows.map Grid.ofRows
private theorem box36647_13_gram661_run8_eq : (box36647_13_gram661_run0.bind (run row36647Orientation.signs 7 0x985460529041421085a686a49154)) = box36647_13_gram661_run8 := by decide +kernel

private theorem box36647_13_gram661_run : box36647_13_gram660_left.bind (run row36647Orientation.signs 15 0x985460529041421085a686a49154715450626052405243a8a46542655041) = box36647_13_gram661_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x985460529041421085a686a49154715450626052405243a8a46542655041 box36647_13_gram661_run0_eq (box36647_13_gram661_run8_eq)

private def box36647_13_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram661_run8 0 0 4 6 (-156913523330732) false).map Grid.toRows)
private def box36647_13_gram661_left : Option (Grid 11) := box36647_13_gram661_leftRows.map Grid.ofRows
private theorem box36647_13_gram661_left_eq : splitChild? row36647Orientation.signs box36647_13_gram661_run8 0 0 4 6 (-156913523330732) false = box36647_13_gram661_left := by decide +kernel

private def box36647_13_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram661_run8 0 0 4 6 (-156913523330732) true).map Grid.toRows)
private def box36647_13_gram661_right : Option (Grid 11) := box36647_13_gram661_rightRows.map Grid.ofRows
private theorem box36647_13_gram661_right_eq : splitChild? row36647Orientation.signs box36647_13_gram661_run8 0 0 4 6 (-156913523330732) true = box36647_13_gram661_right := by decide +kernel

private def box36647_13_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram661_left.bind (run row36647Orientation.signs 8 0xa483a482a3824382a37232a1a32132803160821082a9809561946384a96498548654925491548154215485a93176a465a9649564))).map Grid.toRows)
private def box36647_13_gram662_run0 : Option (Grid 11) := box36647_13_gram662_run0Rows.map Grid.ofRows
private theorem box36647_13_gram662_run0_eq : (box36647_13_gram661_left.bind (run row36647Orientation.signs 8 0xa483a482a3824382a37232a1a32132803160821082a9809561946384a96498548654925491548154215485a93176a465a9649564)) = box36647_13_gram662_run0 := by decide +kernel

private def box36647_13_gram662_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram662_run0.bind (run row36647Orientation.signs 8 0xa483a482a3824382a37232a1a32132803160821082a9809561946384a964985486549254))).map Grid.toRows)
private def box36647_13_gram662_run8 : Option (Grid 11) := box36647_13_gram662_run8Rows.map Grid.ofRows
private theorem box36647_13_gram662_run8_eq : (box36647_13_gram662_run0.bind (run row36647Orientation.signs 8 0xa483a482a3824382a37232a1a32132803160821082a9809561946384a964985486549254)) = box36647_13_gram662_run8 := by decide +kernel

private def box36647_13_gram662_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram662_run8.bind (run row36647Orientation.signs 8 0xa483a482a3824382a37232a1a321328031608210))).map Grid.toRows)
private def box36647_13_gram662_run16 : Option (Grid 11) := box36647_13_gram662_run16Rows.map Grid.ofRows
private theorem box36647_13_gram662_run16_eq : (box36647_13_gram662_run8.bind (run row36647Orientation.signs 8 0xa483a482a3824382a37232a1a321328031608210)) = box36647_13_gram662_run16 := by decide +kernel

private def box36647_13_gram662_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram662_run16.bind (run row36647Orientation.signs 2 0xa483a482))).map Grid.toRows)
private def box36647_13_gram662_run24 : Option (Grid 11) := box36647_13_gram662_run24Rows.map Grid.ofRows
private theorem box36647_13_gram662_run24_eq : (box36647_13_gram662_run16.bind (run row36647Orientation.signs 2 0xa483a482)) = box36647_13_gram662_run24 := by decide +kernel

private theorem box36647_13_gram662_run : box36647_13_gram661_left.bind (run row36647Orientation.signs 26 0xa483a482a3824382a37232a1a32132803160821082a9809561946384a96498548654925491548154215485a93176a465a9649564) = box36647_13_gram662_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0xa483a482a3824382a37232a1a32132803160821082a9809561946384a96498548654925491548154215485a93176a465a9649564 box36647_13_gram662_run0_eq (run_from_eq row36647Orientation.signs 8 10 0xa483a482a3824382a37232a1a32132803160821082a9809561946384a964985486549254 box36647_13_gram662_run8_eq (run_from_eq row36647Orientation.signs 8 2 0xa483a482a3824382a37232a1a321328031608210 box36647_13_gram662_run16_eq (box36647_13_gram662_run24_eq)))

def box36647_13_gram662 : Tree 11 := .close 26 0xa483a482a3824382a37232a1a32132803160821082a9809561946384a96498548654925491548154215485a93176a465a9649564
private theorem box36647_13_gram662_checked : box36647_13_gram662.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram661_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram662_run (by decide +kernel)

private def box36647_13_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram661_right.bind (run row36647Orientation.signs 8 0xa483a482a3824382a37232a1a321328031608210421082a98095216561946384a9649854865492549154815490544052504285a93176a4654265a9649564))).map Grid.toRows)
private def box36647_13_gram663_run0 : Option (Grid 11) := box36647_13_gram663_run0Rows.map Grid.ofRows
private theorem box36647_13_gram663_run0_eq : (box36647_13_gram661_right.bind (run row36647Orientation.signs 8 0xa483a482a3824382a37232a1a321328031608210421082a98095216561946384a9649854865492549154815490544052504285a93176a4654265a9649564)) = box36647_13_gram663_run0 := by decide +kernel

private def box36647_13_gram663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram663_run0.bind (run row36647Orientation.signs 8 0xa483a482a3824382a37232a1a321328031608210421082a98095216561946384a964985486549254915481549054))).map Grid.toRows)
private def box36647_13_gram663_run8 : Option (Grid 11) := box36647_13_gram663_run8Rows.map Grid.ofRows
private theorem box36647_13_gram663_run8_eq : (box36647_13_gram663_run0.bind (run row36647Orientation.signs 8 0xa483a482a3824382a37232a1a321328031608210421082a98095216561946384a964985486549254915481549054)) = box36647_13_gram663_run8 := by decide +kernel

private def box36647_13_gram663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram663_run8.bind (run row36647Orientation.signs 8 0xa483a482a3824382a37232a1a321328031608210421082a9809521656194))).map Grid.toRows)
private def box36647_13_gram663_run16 : Option (Grid 11) := box36647_13_gram663_run16Rows.map Grid.ofRows
private theorem box36647_13_gram663_run16_eq : (box36647_13_gram663_run8.bind (run row36647Orientation.signs 8 0xa483a482a3824382a37232a1a321328031608210421082a9809521656194)) = box36647_13_gram663_run16 := by decide +kernel

private def box36647_13_gram663_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram663_run16.bind (run row36647Orientation.signs 7 0xa483a482a3824382a37232a1a321))).map Grid.toRows)
private def box36647_13_gram663_run24 : Option (Grid 11) := box36647_13_gram663_run24Rows.map Grid.ofRows
private theorem box36647_13_gram663_run24_eq : (box36647_13_gram663_run16.bind (run row36647Orientation.signs 7 0xa483a482a3824382a37232a1a321)) = box36647_13_gram663_run24 := by decide +kernel

private theorem box36647_13_gram663_run : box36647_13_gram661_right.bind (run row36647Orientation.signs 31 0xa483a482a3824382a37232a1a321328031608210421082a98095216561946384a9649854865492549154815490544052504285a93176a4654265a9649564) = box36647_13_gram663_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa483a482a3824382a37232a1a321328031608210421082a98095216561946384a9649854865492549154815490544052504285a93176a4654265a9649564 box36647_13_gram663_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa483a482a3824382a37232a1a321328031608210421082a98095216561946384a964985486549254915481549054 box36647_13_gram663_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa483a482a3824382a37232a1a321328031608210421082a9809521656194 box36647_13_gram663_run16_eq (box36647_13_gram663_run24_eq)))

def box36647_13_gram663 : Tree 11 := .close 31 0xa483a482a3824382a37232a1a321328031608210421082a98095216561946384a9649854865492549154815490544052504285a93176a4654265a9649564
private theorem box36647_13_gram663_checked : box36647_13_gram663.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram661_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram663_run (by decide +kernel)

def box36647_13_gram661 : Tree 11 := .split 15 0x985460529041421085a686a49154715450626052405243a8a46542655041 4 6 (-156913523330732) box36647_13_gram662 box36647_13_gram663
private theorem box36647_13_gram661_checked : box36647_13_gram661.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram660_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram661_run box36647_13_gram661_left_eq box36647_13_gram661_right_eq box36647_13_gram662_checked box36647_13_gram663_checked

private def box36647_13_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram660_right.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a88095a175716598542154506261526052a96170619051a32185a93176a175716521656194a964985491546152a46542652165619495649154a062854242515041))).map Grid.toRows)
private def box36647_13_gram664_run0 : Option (Grid 11) := box36647_13_gram664_run0Rows.map Grid.ofRows
private theorem box36647_13_gram664_run0_eq : (box36647_13_gram660_right.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a88095a175716598542154506261526052a96170619051a32185a93176a175716521656194a964985491546152a46542652165619495649154a062854242515041)) = box36647_13_gram664_run0 := by decide +kernel

private def box36647_13_gram664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram664_run0.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a88095a175716598542154506261526052a96170619051a32185a93176a175716521656194a964985491546152a4654265))).map Grid.toRows)
private def box36647_13_gram664_run8 : Option (Grid 11) := box36647_13_gram664_run8Rows.map Grid.ofRows
private theorem box36647_13_gram664_run8_eq : (box36647_13_gram664_run0.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a88095a175716598542154506261526052a96170619051a32185a93176a175716521656194a964985491546152a4654265)) = box36647_13_gram664_run8 := by decide +kernel

private def box36647_13_gram664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram664_run8.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a88095a175716598542154506261526052a96170619051a32185a93176a1757165))).map Grid.toRows)
private def box36647_13_gram664_run16 : Option (Grid 11) := box36647_13_gram664_run16Rows.map Grid.ofRows
private theorem box36647_13_gram664_run16_eq : (box36647_13_gram664_run8.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a88095a175716598542154506261526052a96170619051a32185a93176a1757165)) = box36647_13_gram664_run16 := by decide +kernel

private def box36647_13_gram664_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram664_run16.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a88095a175716598542154506261526052))).map Grid.toRows)
private def box36647_13_gram664_run24 : Option (Grid 11) := box36647_13_gram664_run24Rows.map Grid.ofRows
private theorem box36647_13_gram664_run24_eq : (box36647_13_gram664_run16.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a88095a175716598542154506261526052)) = box36647_13_gram664_run24 := by decide +kernel

private def box36647_13_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram664_run24.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a8))).map Grid.toRows)
private def box36647_13_gram664_run32 : Option (Grid 11) := box36647_13_gram664_run32Rows.map Grid.ofRows
private theorem box36647_13_gram664_run32_eq : (box36647_13_gram664_run24.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a8)) = box36647_13_gram664_run32 := by decide +kernel

private def box36647_13_gram664_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram664_run32.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152))).map Grid.toRows)
private def box36647_13_gram664_run40 : Option (Grid 11) := box36647_13_gram664_run40Rows.map Grid.ofRows
private theorem box36647_13_gram664_run40_eq : (box36647_13_gram664_run32.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152)) = box36647_13_gram664_run40 := by decide +kernel

private def box36647_13_gram664_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram664_run40.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a96185a943a8))).map Grid.toRows)
private def box36647_13_gram664_run48 : Option (Grid 11) := box36647_13_gram664_run48Rows.map Grid.ofRows
private theorem box36647_13_gram664_run48_eq : (box36647_13_gram664_run40.bind (run row36647Orientation.signs 8 0xa210a098985490548054a083a342a96185a943a8)) = box36647_13_gram664_run48 := by decide +kernel

private def box36647_13_gram664_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram664_run48.bind (run row36647Orientation.signs 2 0xa210a098))).map Grid.toRows)
private def box36647_13_gram664_run56 : Option (Grid 11) := box36647_13_gram664_run56Rows.map Grid.ofRows
private theorem box36647_13_gram664_run56_eq : (box36647_13_gram664_run48.bind (run row36647Orientation.signs 2 0xa210a098)) = box36647_13_gram664_run56 := by decide +kernel

private theorem box36647_13_gram664_run : box36647_13_gram660_right.bind (run row36647Orientation.signs 58 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a88095a175716598542154506261526052a96170619051a32185a93176a175716521656194a964985491546152a46542652165619495649154a062854242515041) = box36647_13_gram664_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a88095a175716598542154506261526052a96170619051a32185a93176a175716521656194a964985491546152a46542652165619495649154a062854242515041 box36647_13_gram664_run0_eq (run_from_eq row36647Orientation.signs 8 42 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a88095a175716598542154506261526052a96170619051a32185a93176a175716521656194a964985491546152a4654265 box36647_13_gram664_run8_eq (run_from_eq row36647Orientation.signs 8 34 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a88095a175716598542154506261526052a96170619051a32185a93176a1757165 box36647_13_gram664_run16_eq (run_from_eq row36647Orientation.signs 8 26 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a88095a175716598542154506261526052 box36647_13_gram664_run24_eq (run_from_eq row36647Orientation.signs 8 18 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a8 box36647_13_gram664_run32_eq (run_from_eq row36647Orientation.signs 8 10 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152 box36647_13_gram664_run40_eq (run_from_eq row36647Orientation.signs 8 2 0xa210a098985490548054a083a342a96185a943a8 box36647_13_gram664_run48_eq (box36647_13_gram664_run56_eq)))))))

def box36647_13_gram664 : Tree 11 := .close 58 0xa210a098985490548054a083a342a96185a943a840a88095a175716598549054a0836152a342a9614051a0215021327085a943a88095a175716598542154506261526052a96170619051a32185a93176a175716521656194a964985491546152a46542652165619495649154a062854242515041
private theorem box36647_13_gram664_checked : box36647_13_gram664.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram660_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram664_run (by decide +kernel)

def box36647_13_gram660 : Tree 11 := .split 12 0x82a99864637276a586a4a964a75282a621a5a765a465a265 4 5 (14568752610477) box36647_13_gram661 box36647_13_gram664
private theorem box36647_13_gram660_checked : box36647_13_gram660.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram659_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram660_run box36647_13_gram660_left_eq box36647_13_gram660_right_eq box36647_13_gram661_checked box36647_13_gram664_checked

private def box36647_13_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram659_right.bind (run row36647Orientation.signs 8 0xa210a0838043a06143a8a1752175a3726072a75232a1a3213270317676a572a5a175a752a052704121766175a765a4657465a265716563727652))).map Grid.toRows)
private def box36647_13_gram665_run0 : Option (Grid 11) := box36647_13_gram665_run0Rows.map Grid.ofRows
private theorem box36647_13_gram665_run0_eq : (box36647_13_gram659_right.bind (run row36647Orientation.signs 8 0xa210a0838043a06143a8a1752175a3726072a75232a1a3213270317676a572a5a175a752a052704121766175a765a4657465a265716563727652)) = box36647_13_gram665_run0 := by decide +kernel

private def box36647_13_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram665_run0.bind (run row36647Orientation.signs 8 0xa210a0838043a06143a8a1752175a3726072a75232a1a3213270317676a572a5a175a752a05270412176))).map Grid.toRows)
private def box36647_13_gram665_run8 : Option (Grid 11) := box36647_13_gram665_run8Rows.map Grid.ofRows
private theorem box36647_13_gram665_run8_eq : (box36647_13_gram665_run0.bind (run row36647Orientation.signs 8 0xa210a0838043a06143a8a1752175a3726072a75232a1a3213270317676a572a5a175a752a05270412176)) = box36647_13_gram665_run8 := by decide +kernel

private def box36647_13_gram665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram665_run8.bind (run row36647Orientation.signs 8 0xa210a0838043a06143a8a1752175a3726072a75232a1a3213270))).map Grid.toRows)
private def box36647_13_gram665_run16 : Option (Grid 11) := box36647_13_gram665_run16Rows.map Grid.ofRows
private theorem box36647_13_gram665_run16_eq : (box36647_13_gram665_run8.bind (run row36647Orientation.signs 8 0xa210a0838043a06143a8a1752175a3726072a75232a1a3213270)) = box36647_13_gram665_run16 := by decide +kernel

private def box36647_13_gram665_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram665_run16.bind (run row36647Orientation.signs 5 0xa210a0838043a06143a8))).map Grid.toRows)
private def box36647_13_gram665_run24 : Option (Grid 11) := box36647_13_gram665_run24Rows.map Grid.ofRows
private theorem box36647_13_gram665_run24_eq : (box36647_13_gram665_run16.bind (run row36647Orientation.signs 5 0xa210a0838043a06143a8)) = box36647_13_gram665_run24 := by decide +kernel

private theorem box36647_13_gram665_run : box36647_13_gram659_right.bind (run row36647Orientation.signs 29 0xa210a0838043a06143a8a1752175a3726072a75232a1a3213270317676a572a5a175a752a052704121766175a765a4657465a265716563727652) = box36647_13_gram665_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0xa210a0838043a06143a8a1752175a3726072a75232a1a3213270317676a572a5a175a752a052704121766175a765a4657465a265716563727652 box36647_13_gram665_run0_eq (run_from_eq row36647Orientation.signs 8 13 0xa210a0838043a06143a8a1752175a3726072a75232a1a3213270317676a572a5a175a752a05270412176 box36647_13_gram665_run8_eq (run_from_eq row36647Orientation.signs 8 5 0xa210a0838043a06143a8a1752175a3726072a75232a1a3213270 box36647_13_gram665_run16_eq (box36647_13_gram665_run24_eq)))

def box36647_13_gram665 : Tree 11 := .close 29 0xa210a0838043a06143a8a1752175a3726072a75232a1a3213270317676a572a5a175a752a052704121766175a765a4657465a265716563727652
private theorem box36647_13_gram665_checked : box36647_13_gram665.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram659_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram665_run (by decide +kernel)

def box36647_13_gram659 : Tree 11 := .split 4 0x4276749561949564 5 6 (187858038704699) box36647_13_gram660 box36647_13_gram665
private theorem box36647_13_gram659_checked : box36647_13_gram659.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram651_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram659_run box36647_13_gram659_left_eq box36647_13_gram659_right_eq box36647_13_gram660_checked box36647_13_gram665_checked

def box36647_13_gram651 : Tree 11 := .split 1 0x4296 4 6 (-163102426405526) box36647_13_gram652 box36647_13_gram659
private theorem box36647_13_gram651_checked : box36647_13_gram651.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram643_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram651_run box36647_13_gram651_left_eq box36647_13_gram651_right_eq box36647_13_gram652_checked box36647_13_gram659_checked

def box36647_13_gram643 : Tree 11 := .split 3 0x9154a4514051 4 6 (-175480232555113) box36647_13_gram644 box36647_13_gram651
theorem box36647_13_gram643_checked : box36647_13_gram643.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram642_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram643_run box36647_13_gram643_left_eq box36647_13_gram643_right_eq box36647_13_gram644_checked box36647_13_gram651_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
