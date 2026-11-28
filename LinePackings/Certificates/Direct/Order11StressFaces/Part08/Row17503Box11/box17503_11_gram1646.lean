module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram1646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1645_left.bind (run row17503Orientation.signs 4 0x904140a1a0818031))).map Grid.toRows)
private def box17503_11_gram1646_run0 : Option (Grid 11) := box17503_11_gram1646_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1646_run0_eq : (box17503_11_gram1645_left.bind (run row17503Orientation.signs 4 0x904140a1a0818031)) = box17503_11_gram1646_run0 := by decide +kernel

private theorem box17503_11_gram1646_run : box17503_11_gram1645_left.bind (run row17503Orientation.signs 4 0x904140a1a0818031) = box17503_11_gram1646_run0 :=
  box17503_11_gram1646_run0_eq

private def box17503_11_gram1646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1646_run0 0 0 8 10 (-12231384150710) false).map Grid.toRows)
private def box17503_11_gram1646_left : Option (Grid 11) := box17503_11_gram1646_leftRows.map Grid.ofRows
private theorem box17503_11_gram1646_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1646_run0 0 0 8 10 (-12231384150710) false = box17503_11_gram1646_left := by decide +kernel

private def box17503_11_gram1646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1646_run0 0 0 8 10 (-12231384150710) true).map Grid.toRows)
private def box17503_11_gram1646_right : Option (Grid 11) := box17503_11_gram1646_rightRows.map Grid.ofRows
private theorem box17503_11_gram1646_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1646_run0 0 0 8 10 (-12231384150710) true = box17503_11_gram1646_right := by decide +kernel

private theorem box17503_11_gram1647_run : box17503_11_gram1646_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1646_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1646_left

private def box17503_11_gram1647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1646_left 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1647_left : Option (Grid 11) := box17503_11_gram1647_leftRows.map Grid.ofRows
private theorem box17503_11_gram1647_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1646_left 0 0 1 10 (136994537865100) false = box17503_11_gram1647_left := by decide +kernel

private def box17503_11_gram1647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1646_left 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1647_right : Option (Grid 11) := box17503_11_gram1647_rightRows.map Grid.ofRows
private theorem box17503_11_gram1647_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1646_left 0 0 1 10 (136994537865100) true = box17503_11_gram1647_right := by decide +kernel

private def box17503_11_gram1648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1647_left.bind (run row17503Orientation.signs 4 0x54a151a8918484a1))).map Grid.toRows)
private def box17503_11_gram1648_run0 : Option (Grid 11) := box17503_11_gram1648_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1648_run0_eq : (box17503_11_gram1647_left.bind (run row17503Orientation.signs 4 0x54a151a8918484a1)) = box17503_11_gram1648_run0 := by decide +kernel

private theorem box17503_11_gram1648_run : box17503_11_gram1647_left.bind (run row17503Orientation.signs 4 0x54a151a8918484a1) = box17503_11_gram1648_run0 :=
  box17503_11_gram1648_run0_eq

private def box17503_11_gram1648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1648_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1648_left : Option (Grid 11) := box17503_11_gram1648_leftRows.map Grid.ofRows
private theorem box17503_11_gram1648_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1648_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1648_left := by decide +kernel

private def box17503_11_gram1648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1648_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1648_right : Option (Grid 11) := box17503_11_gram1648_rightRows.map Grid.ofRows
private theorem box17503_11_gram1648_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1648_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1648_right := by decide +kernel

private def box17503_11_gram1649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1648_left.bind (run row17503Orientation.signs 8 0x6073639260929052958192313240213095a8429892763285918490849183a9819781938140814251923184a082a07230213071a870a850a8a0873254918387a154a1938143814081a251425184a053a851a8918487a3918384a1a3819381a08140818031))).map Grid.toRows)
private def box17503_11_gram1649_run0 : Option (Grid 11) := box17503_11_gram1649_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1649_run0_eq : (box17503_11_gram1648_left.bind (run row17503Orientation.signs 8 0x6073639260929052958192313240213095a8429892763285918490849183a9819781938140814251923184a082a07230213071a870a850a8a0873254918387a154a1938143814081a251425184a053a851a8918487a3918384a1a3819381a08140818031)) = box17503_11_gram1649_run0 := by decide +kernel

private def box17503_11_gram1649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1649_run0.bind (run row17503Orientation.signs 8 0x6073639260929052958192313240213095a8429892763285918490849183a9819781938140814251923184a082a07230213071a870a850a8a0873254918387a154a1938143814081a251425184a053a851a89184))).map Grid.toRows)
private def box17503_11_gram1649_run8 : Option (Grid 11) := box17503_11_gram1649_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1649_run8_eq : (box17503_11_gram1649_run0.bind (run row17503Orientation.signs 8 0x6073639260929052958192313240213095a8429892763285918490849183a9819781938140814251923184a082a07230213071a870a850a8a0873254918387a154a1938143814081a251425184a053a851a89184)) = box17503_11_gram1649_run8 := by decide +kernel

private def box17503_11_gram1649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1649_run8.bind (run row17503Orientation.signs 8 0x6073639260929052958192313240213095a8429892763285918490849183a9819781938140814251923184a082a07230213071a870a850a8a0873254918387a154a19381))).map Grid.toRows)
private def box17503_11_gram1649_run16 : Option (Grid 11) := box17503_11_gram1649_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1649_run16_eq : (box17503_11_gram1649_run8.bind (run row17503Orientation.signs 8 0x6073639260929052958192313240213095a8429892763285918490849183a9819781938140814251923184a082a07230213071a870a850a8a0873254918387a154a19381)) = box17503_11_gram1649_run16 := by decide +kernel

private def box17503_11_gram1649_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1649_run16.bind (run row17503Orientation.signs 8 0x6073639260929052958192313240213095a8429892763285918490849183a9819781938140814251923184a082a07230213071a8))).map Grid.toRows)
private def box17503_11_gram1649_run24 : Option (Grid 11) := box17503_11_gram1649_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1649_run24_eq : (box17503_11_gram1649_run16.bind (run row17503Orientation.signs 8 0x6073639260929052958192313240213095a8429892763285918490849183a9819781938140814251923184a082a07230213071a8)) = box17503_11_gram1649_run24 := by decide +kernel

private def box17503_11_gram1649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1649_run24.bind (run row17503Orientation.signs 8 0x6073639260929052958192313240213095a8429892763285918490849183a98197819381))).map Grid.toRows)
private def box17503_11_gram1649_run32 : Option (Grid 11) := box17503_11_gram1649_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1649_run32_eq : (box17503_11_gram1649_run24.bind (run row17503Orientation.signs 8 0x6073639260929052958192313240213095a8429892763285918490849183a98197819381)) = box17503_11_gram1649_run32 := by decide +kernel

private def box17503_11_gram1649_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1649_run32.bind (run row17503Orientation.signs 8 0x6073639260929052958192313240213095a84298))).map Grid.toRows)
private def box17503_11_gram1649_run40 : Option (Grid 11) := box17503_11_gram1649_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1649_run40_eq : (box17503_11_gram1649_run32.bind (run row17503Orientation.signs 8 0x6073639260929052958192313240213095a84298)) = box17503_11_gram1649_run40 := by decide +kernel

private def box17503_11_gram1649_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1649_run40.bind (run row17503Orientation.signs 2 0x60736392))).map Grid.toRows)
private def box17503_11_gram1649_run48 : Option (Grid 11) := box17503_11_gram1649_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1649_run48_eq : (box17503_11_gram1649_run40.bind (run row17503Orientation.signs 2 0x60736392)) = box17503_11_gram1649_run48 := by decide +kernel

private theorem box17503_11_gram1649_run : box17503_11_gram1648_left.bind (run row17503Orientation.signs 50 0x6073639260929052958192313240213095a8429892763285918490849183a9819781938140814251923184a082a07230213071a870a850a8a0873254918387a154a1938143814081a251425184a053a851a8918487a3918384a1a3819381a08140818031) = box17503_11_gram1649_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x6073639260929052958192313240213095a8429892763285918490849183a9819781938140814251923184a082a07230213071a870a850a8a0873254918387a154a1938143814081a251425184a053a851a8918487a3918384a1a3819381a08140818031 box17503_11_gram1649_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x6073639260929052958192313240213095a8429892763285918490849183a9819781938140814251923184a082a07230213071a870a850a8a0873254918387a154a1938143814081a251425184a053a851a89184 box17503_11_gram1649_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x6073639260929052958192313240213095a8429892763285918490849183a9819781938140814251923184a082a07230213071a870a850a8a0873254918387a154a19381 box17503_11_gram1649_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x6073639260929052958192313240213095a8429892763285918490849183a9819781938140814251923184a082a07230213071a8 box17503_11_gram1649_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x6073639260929052958192313240213095a8429892763285918490849183a98197819381 box17503_11_gram1649_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x6073639260929052958192313240213095a84298 box17503_11_gram1649_run40_eq (box17503_11_gram1649_run48_eq))))))

def box17503_11_gram1649 : Tree 11 := .close 50 0x6073639260929052958192313240213095a8429892763285918490849183a9819781938140814251923184a082a07230213071a870a850a8a0873254918387a154a1938143814081a251425184a053a851a8918487a3918384a1a3819381a08140818031
private theorem box17503_11_gram1649_checked : box17503_11_gram1649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1648_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1649_run (by decide +kernel)

private def box17503_11_gram1650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1648_right.bind (run row17503Orientation.signs 8 0x93a83254a9814251a9419183213093a832544251a941918393a870a887a154a14381a94153a851a8918487a3918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1650_run0 : Option (Grid 11) := box17503_11_gram1650_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1650_run0_eq : (box17503_11_gram1648_right.bind (run row17503Orientation.signs 8 0x93a83254a9814251a9419183213093a832544251a941918393a870a887a154a14381a94153a851a8918487a3918384a1a3819381a0818031)) = box17503_11_gram1650_run0 := by decide +kernel

private def box17503_11_gram1650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1650_run0.bind (run row17503Orientation.signs 8 0x93a83254a9814251a9419183213093a832544251a941918393a870a887a154a14381a94153a851a8))).map Grid.toRows)
private def box17503_11_gram1650_run8 : Option (Grid 11) := box17503_11_gram1650_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1650_run8_eq : (box17503_11_gram1650_run0.bind (run row17503Orientation.signs 8 0x93a83254a9814251a9419183213093a832544251a941918393a870a887a154a14381a94153a851a8)) = box17503_11_gram1650_run8 := by decide +kernel

private def box17503_11_gram1650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1650_run8.bind (run row17503Orientation.signs 8 0x93a83254a9814251a9419183213093a832544251a9419183))).map Grid.toRows)
private def box17503_11_gram1650_run16 : Option (Grid 11) := box17503_11_gram1650_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1650_run16_eq : (box17503_11_gram1650_run8.bind (run row17503Orientation.signs 8 0x93a83254a9814251a9419183213093a832544251a9419183)) = box17503_11_gram1650_run16 := by decide +kernel

private def box17503_11_gram1650_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1650_run16.bind (run row17503Orientation.signs 4 0x93a83254a9814251))).map Grid.toRows)
private def box17503_11_gram1650_run24 : Option (Grid 11) := box17503_11_gram1650_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1650_run24_eq : (box17503_11_gram1650_run16.bind (run row17503Orientation.signs 4 0x93a83254a9814251)) = box17503_11_gram1650_run24 := by decide +kernel

private theorem box17503_11_gram1650_run : box17503_11_gram1648_right.bind (run row17503Orientation.signs 28 0x93a83254a9814251a9419183213093a832544251a941918393a870a887a154a14381a94153a851a8918487a3918384a1a3819381a0818031) = box17503_11_gram1650_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x93a83254a9814251a9419183213093a832544251a941918393a870a887a154a14381a94153a851a8918487a3918384a1a3819381a0818031 box17503_11_gram1650_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x93a83254a9814251a9419183213093a832544251a941918393a870a887a154a14381a94153a851a8 box17503_11_gram1650_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x93a83254a9814251a9419183213093a832544251a9419183 box17503_11_gram1650_run16_eq (box17503_11_gram1650_run24_eq)))

private def box17503_11_gram1650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1650_run24 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1650_left : Option (Grid 11) := box17503_11_gram1650_leftRows.map Grid.ofRows
private theorem box17503_11_gram1650_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1650_run24 0 0 1 10 (130756380179380) false = box17503_11_gram1650_left := by decide +kernel

private def box17503_11_gram1650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1650_run24 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1650_right : Option (Grid 11) := box17503_11_gram1650_rightRows.map Grid.ofRows
private theorem box17503_11_gram1650_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1650_run24 0 0 1 10 (130756380179380) true = box17503_11_gram1650_right := by decide +kernel

private def box17503_11_gram1651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1650_left.bind (run row17503Orientation.signs 8 0x40989076607240a197a8a0877296a9419231213097a870a89184325487a184a154a1a981a081a941))).map Grid.toRows)
private def box17503_11_gram1651_run0 : Option (Grid 11) := box17503_11_gram1651_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1651_run0_eq : (box17503_11_gram1650_left.bind (run row17503Orientation.signs 8 0x40989076607240a197a8a0877296a9419231213097a870a89184325487a184a154a1a981a081a941)) = box17503_11_gram1651_run0 := by decide +kernel

private def box17503_11_gram1651_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1651_run0.bind (run row17503Orientation.signs 8 0x40989076607240a197a8a0877296a9419231213097a870a8))).map Grid.toRows)
private def box17503_11_gram1651_run8 : Option (Grid 11) := box17503_11_gram1651_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1651_run8_eq : (box17503_11_gram1651_run0.bind (run row17503Orientation.signs 8 0x40989076607240a197a8a0877296a9419231213097a870a8)) = box17503_11_gram1651_run8 := by decide +kernel

private def box17503_11_gram1651_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1651_run8.bind (run row17503Orientation.signs 4 0x40989076607240a1))).map Grid.toRows)
private def box17503_11_gram1651_run16 : Option (Grid 11) := box17503_11_gram1651_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1651_run16_eq : (box17503_11_gram1651_run8.bind (run row17503Orientation.signs 4 0x40989076607240a1)) = box17503_11_gram1651_run16 := by decide +kernel

private theorem box17503_11_gram1651_run : box17503_11_gram1650_left.bind (run row17503Orientation.signs 20 0x40989076607240a197a8a0877296a9419231213097a870a89184325487a184a154a1a981a081a941) = box17503_11_gram1651_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x40989076607240a197a8a0877296a9419231213097a870a89184325487a184a154a1a981a081a941 box17503_11_gram1651_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x40989076607240a197a8a0877296a9419231213097a870a8 box17503_11_gram1651_run8_eq (box17503_11_gram1651_run16_eq))

def box17503_11_gram1651 : Tree 11 := .close 20 0x40989076607240a197a8a0877296a9419231213097a870a89184325487a184a154a1a981a081a941
private theorem box17503_11_gram1651_checked : box17503_11_gram1651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1650_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1651_run (by decide +kernel)

private def box17503_11_gram1652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1650_right.bind (run row17503Orientation.signs 8 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a87296a981a2514251a9419231213097a83254918354a1a9814251a941213093a853a851a850a8439891843254918384a154a140a1a981a3814251a941a0412130))).map Grid.toRows)
private def box17503_11_gram1652_run0 : Option (Grid 11) := box17503_11_gram1652_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1652_run0_eq : (box17503_11_gram1650_right.bind (run row17503Orientation.signs 8 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a87296a981a2514251a9419231213097a83254918354a1a9814251a941213093a853a851a850a8439891843254918384a154a140a1a981a3814251a941a0412130)) = box17503_11_gram1652_run0 := by decide +kernel

private def box17503_11_gram1652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1652_run0.bind (run row17503Orientation.signs 8 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a87296a981a2514251a9419231213097a83254918354a1a9814251a941213093a853a851a850a8439891843254918384a1))).map Grid.toRows)
private def box17503_11_gram1652_run8 : Option (Grid 11) := box17503_11_gram1652_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1652_run8_eq : (box17503_11_gram1652_run0.bind (run row17503Orientation.signs 8 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a87296a981a2514251a9419231213097a83254918354a1a9814251a941213093a853a851a850a8439891843254918384a1)) = box17503_11_gram1652_run8 := by decide +kernel

private def box17503_11_gram1652_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1652_run8.bind (run row17503Orientation.signs 8 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a87296a981a2514251a9419231213097a83254918354a1a9814251a941213093a8))).map Grid.toRows)
private def box17503_11_gram1652_run16 : Option (Grid 11) := box17503_11_gram1652_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1652_run16_eq : (box17503_11_gram1652_run8.bind (run row17503Orientation.signs 8 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a87296a981a2514251a9419231213097a83254918354a1a9814251a941213093a8)) = box17503_11_gram1652_run16 := by decide +kernel

private def box17503_11_gram1652_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1652_run16.bind (run row17503Orientation.signs 8 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a87296a981a2514251a9419231213097a8))).map Grid.toRows)
private def box17503_11_gram1652_run24 : Option (Grid 11) := box17503_11_gram1652_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1652_run24_eq : (box17503_11_gram1652_run16.bind (run row17503Orientation.signs 8 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a87296a981a2514251a9419231213097a8)) = box17503_11_gram1652_run24 := by decide +kernel

private def box17503_11_gram1652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1652_run24.bind (run row17503Orientation.signs 8 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a8))).map Grid.toRows)
private def box17503_11_gram1652_run32 : Option (Grid 11) := box17503_11_gram1652_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1652_run32_eq : (box17503_11_gram1652_run24.bind (run row17503Orientation.signs 8 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a8)) = box17503_11_gram1652_run32 := by decide +kernel

private def box17503_11_gram1652_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1652_run32.bind (run row17503Orientation.signs 8 0xa098a09490629251a941954192a0a980))).map Grid.toRows)
private def box17503_11_gram1652_run40 : Option (Grid 11) := box17503_11_gram1652_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1652_run40_eq : (box17503_11_gram1652_run32.bind (run row17503Orientation.signs 8 0xa098a09490629251a941954192a0a980)) = box17503_11_gram1652_run40 := by decide +kernel

private theorem box17503_11_gram1652_run : box17503_11_gram1650_right.bind (run row17503Orientation.signs 48 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a87296a981a2514251a9419231213097a83254918354a1a9814251a941213093a853a851a850a8439891843254918384a154a140a1a981a3814251a941a0412130) = box17503_11_gram1652_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a87296a981a2514251a9419231213097a83254918354a1a9814251a941213093a853a851a850a8439891843254918384a154a140a1a981a3814251a941a0412130 box17503_11_gram1652_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a87296a981a2514251a9419231213097a83254918354a1a9814251a941213093a853a851a850a8439891843254918384a1 box17503_11_gram1652_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a87296a981a2514251a9419231213097a83254918354a1a9814251a941213093a8 box17503_11_gram1652_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a87296a981a2514251a9419231213097a8 box17503_11_gram1652_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a8 box17503_11_gram1652_run32_eq (box17503_11_gram1652_run40_eq)))))

def box17503_11_gram1652 : Tree 11 := .close 48 0xa098a09490629251a941954192a0a98095809180213090763254607297a890a87296a981a2514251a9419231213097a83254918354a1a9814251a941213093a853a851a850a8439891843254918384a154a140a1a981a3814251a941a0412130
private theorem box17503_11_gram1652_checked : box17503_11_gram1652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1650_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1652_run (by decide +kernel)

def box17503_11_gram1650 : Tree 11 := .split 28 0x93a83254a9814251a9419183213093a832544251a941918393a870a887a154a14381a94153a851a8918487a3918384a1a3819381a0818031 1 10 (130756380179380) box17503_11_gram1651 box17503_11_gram1652
private theorem box17503_11_gram1650_checked : box17503_11_gram1650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1648_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1650_run box17503_11_gram1650_left_eq box17503_11_gram1650_right_eq box17503_11_gram1651_checked box17503_11_gram1652_checked

def box17503_11_gram1648 : Tree 11 := .split 4 0x54a151a8918484a1 1 8 (163049309957412) box17503_11_gram1649 box17503_11_gram1650
private theorem box17503_11_gram1648_checked : box17503_11_gram1648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1647_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1648_run box17503_11_gram1648_left_eq box17503_11_gram1648_right_eq box17503_11_gram1649_checked box17503_11_gram1650_checked

private def box17503_11_gram1653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1647_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_11_gram1653_run0 : Option (Grid 11) := box17503_11_gram1653_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1653_run0_eq : (box17503_11_gram1647_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_11_gram1653_run0 := by decide +kernel

private theorem box17503_11_gram1653_run : box17503_11_gram1647_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_11_gram1653_run0 :=
  box17503_11_gram1653_run0_eq

private def box17503_11_gram1653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1653_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1653_left : Option (Grid 11) := box17503_11_gram1653_leftRows.map Grid.ofRows
private theorem box17503_11_gram1653_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1653_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1653_left := by decide +kernel

private def box17503_11_gram1653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1653_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1653_right : Option (Grid 11) := box17503_11_gram1653_rightRows.map Grid.ofRows
private theorem box17503_11_gram1653_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1653_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1653_right := by decide +kernel

private def box17503_11_gram1654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1653_left.bind (run row17503Orientation.signs 8 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a093a8a28532854081a94184a082a0a2859183408182a093a8a2859184a94184a082a070a8918387a193814081a25153a851a8918487a3918384a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1654_run0 : Option (Grid 11) := box17503_11_gram1654_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1654_run0_eq : (box17503_11_gram1653_left.bind (run row17503Orientation.signs 8 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a093a8a28532854081a94184a082a0a2859183408182a093a8a2859184a94184a082a070a8918387a193814081a25153a851a8918487a3918384a1a381a0818031)) = box17503_11_gram1654_run0 := by decide +kernel

private def box17503_11_gram1654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1654_run0.bind (run row17503Orientation.signs 8 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a093a8a28532854081a94184a082a0a2859183408182a093a8a2859184a94184a082a070a8918387a193814081a25153a8))).map Grid.toRows)
private def box17503_11_gram1654_run8 : Option (Grid 11) := box17503_11_gram1654_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1654_run8_eq : (box17503_11_gram1654_run0.bind (run row17503Orientation.signs 8 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a093a8a28532854081a94184a082a0a2859183408182a093a8a2859184a94184a082a070a8918387a193814081a25153a8)) = box17503_11_gram1654_run8 := by decide +kernel

private def box17503_11_gram1654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1654_run8.bind (run row17503Orientation.signs 8 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a093a8a28532854081a94184a082a0a2859183408182a093a8a2859184a94184a0))).map Grid.toRows)
private def box17503_11_gram1654_run16 : Option (Grid 11) := box17503_11_gram1654_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1654_run16_eq : (box17503_11_gram1654_run8.bind (run row17503Orientation.signs 8 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a093a8a28532854081a94184a082a0a2859183408182a093a8a2859184a94184a0)) = box17503_11_gram1654_run16 := by decide +kernel

private def box17503_11_gram1654_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1654_run16.bind (run row17503Orientation.signs 8 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a093a8a28532854081a94184a082a0a285))).map Grid.toRows)
private def box17503_11_gram1654_run24 : Option (Grid 11) := box17503_11_gram1654_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1654_run24_eq : (box17503_11_gram1654_run16.bind (run row17503Orientation.signs 8 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a093a8a28532854081a94184a082a0a285)) = box17503_11_gram1654_run24 := by decide +kernel

private def box17503_11_gram1654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1654_run24.bind (run row17503Orientation.signs 8 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a0))).map Grid.toRows)
private def box17503_11_gram1654_run32 : Option (Grid 11) := box17503_11_gram1654_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1654_run32_eq : (box17503_11_gram1654_run24.bind (run row17503Orientation.signs 8 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a0)) = box17503_11_gram1654_run32 := by decide +kernel

private def box17503_11_gram1654_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1654_run32.bind (run row17503Orientation.signs 8 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a0))).map Grid.toRows)
private def box17503_11_gram1654_run40 : Option (Grid 11) := box17503_11_gram1654_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1654_run40_eq : (box17503_11_gram1654_run32.bind (run row17503Orientation.signs 8 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a0)) = box17503_11_gram1654_run40 := by decide +kernel

private def box17503_11_gram1654_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1654_run40.bind (run row17503Orientation.signs 8 0x4310409890629231324021304298607282a03240))).map Grid.toRows)
private def box17503_11_gram1654_run48 : Option (Grid 11) := box17503_11_gram1654_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1654_run48_eq : (box17503_11_gram1654_run40.bind (run row17503Orientation.signs 8 0x4310409890629231324021304298607282a03240)) = box17503_11_gram1654_run48 := by decide +kernel

private def box17503_11_gram1654_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1654_run48.bind (run row17503Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box17503_11_gram1654_run56 : Option (Grid 11) := box17503_11_gram1654_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1654_run56_eq : (box17503_11_gram1654_run48.bind (run row17503Orientation.signs 2 0x43104098)) = box17503_11_gram1654_run56 := by decide +kernel

private theorem box17503_11_gram1654_run : box17503_11_gram1653_left.bind (run row17503Orientation.signs 58 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a093a8a28532854081a94184a082a0a2859183408182a093a8a2859184a94184a082a070a8918387a193814081a25153a851a8918487a3918384a1a381a0818031) = box17503_11_gram1654_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a093a8a28532854081a94184a082a0a2859183408182a093a8a2859184a94184a082a070a8918387a193814081a25153a851a8918487a3918384a1a381a0818031 box17503_11_gram1654_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a093a8a28532854081a94184a082a0a2859183408182a093a8a2859184a94184a082a070a8918387a193814081a25153a8 box17503_11_gram1654_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a093a8a28532854081a94184a082a0a2859183408182a093a8a2859184a94184a0 box17503_11_gram1654_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a093a8a28532854081a94184a082a0a285 box17503_11_gram1654_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a0 box17503_11_gram1654_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a0 box17503_11_gram1654_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x4310409890629231324021304298607282a03240 box17503_11_gram1654_run48_eq (box17503_11_gram1654_run56_eq)))))))

def box17503_11_gram1654 : Tree 11 := .close 58 0x4310409890629231324021304298607282a0324042987296a28597814381923182a042a032a02130a2859184918384a082a032a093a8a28532854081a94184a082a0a2859183408182a093a8a2859184a94184a082a070a8918387a193814081a25153a851a8918487a3918384a1a381a0818031
private theorem box17503_11_gram1654_checked : box17503_11_gram1654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1653_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1654_run (by decide +kernel)

private def box17503_11_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1653_right.bind (run row17503Orientation.signs 8 0x91839381438187a3918384a1a3818031))).map Grid.toRows)
private def box17503_11_gram1655_run0 : Option (Grid 11) := box17503_11_gram1655_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1655_run0_eq : (box17503_11_gram1653_right.bind (run row17503Orientation.signs 8 0x91839381438187a3918384a1a3818031)) = box17503_11_gram1655_run0 := by decide +kernel

private theorem box17503_11_gram1655_run : box17503_11_gram1653_right.bind (run row17503Orientation.signs 8 0x91839381438187a3918384a1a3818031) = box17503_11_gram1655_run0 :=
  box17503_11_gram1655_run0_eq

private def box17503_11_gram1655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1655_run0 0 0 1 10 (143232695550819) false).map Grid.toRows)
private def box17503_11_gram1655_left : Option (Grid 11) := box17503_11_gram1655_leftRows.map Grid.ofRows
private theorem box17503_11_gram1655_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1655_run0 0 0 1 10 (143232695550819) false = box17503_11_gram1655_left := by decide +kernel

private def box17503_11_gram1655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1655_run0 0 0 1 10 (143232695550819) true).map Grid.toRows)
private def box17503_11_gram1655_right : Option (Grid 11) := box17503_11_gram1655_rightRows.map Grid.ofRows
private theorem box17503_11_gram1655_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1655_run0 0 0 1 10 (143232695550819) true = box17503_11_gram1655_right := by decide +kernel

private def box17503_11_gram1656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1655_left.bind (run row17503Orientation.signs 8 0xa2512130612097a8325491834251a941213093a8325491834251a941213093a8325491834251a94193a89183954354a1a94193a853a851a84398918487a184a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1656_run0 : Option (Grid 11) := box17503_11_gram1656_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1656_run0_eq : (box17503_11_gram1655_left.bind (run row17503Orientation.signs 8 0xa2512130612097a8325491834251a941213093a8325491834251a941213093a8325491834251a94193a89183954354a1a94193a853a851a84398918487a184a1a381a081a941)) = box17503_11_gram1656_run0 := by decide +kernel

private def box17503_11_gram1656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1656_run0.bind (run row17503Orientation.signs 8 0xa2512130612097a8325491834251a941213093a8325491834251a941213093a8325491834251a94193a89183954354a1a94193a853a8))).map Grid.toRows)
private def box17503_11_gram1656_run8 : Option (Grid 11) := box17503_11_gram1656_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1656_run8_eq : (box17503_11_gram1656_run0.bind (run row17503Orientation.signs 8 0xa2512130612097a8325491834251a941213093a8325491834251a941213093a8325491834251a94193a89183954354a1a94193a853a8)) = box17503_11_gram1656_run8 := by decide +kernel

private def box17503_11_gram1656_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1656_run8.bind (run row17503Orientation.signs 8 0xa2512130612097a8325491834251a941213093a8325491834251a941213093a8325491834251))).map Grid.toRows)
private def box17503_11_gram1656_run16 : Option (Grid 11) := box17503_11_gram1656_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1656_run16_eq : (box17503_11_gram1656_run8.bind (run row17503Orientation.signs 8 0xa2512130612097a8325491834251a941213093a8325491834251a941213093a8325491834251)) = box17503_11_gram1656_run16 := by decide +kernel

private def box17503_11_gram1656_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1656_run16.bind (run row17503Orientation.signs 8 0xa2512130612097a8325491834251a941213093a83254))).map Grid.toRows)
private def box17503_11_gram1656_run24 : Option (Grid 11) := box17503_11_gram1656_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1656_run24_eq : (box17503_11_gram1656_run16.bind (run row17503Orientation.signs 8 0xa2512130612097a8325491834251a941213093a83254)) = box17503_11_gram1656_run24 := by decide +kernel

private def box17503_11_gram1656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1656_run24.bind (run row17503Orientation.signs 3 0xa25121306120))).map Grid.toRows)
private def box17503_11_gram1656_run32 : Option (Grid 11) := box17503_11_gram1656_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1656_run32_eq : (box17503_11_gram1656_run24.bind (run row17503Orientation.signs 3 0xa25121306120)) = box17503_11_gram1656_run32 := by decide +kernel

private theorem box17503_11_gram1656_run : box17503_11_gram1655_left.bind (run row17503Orientation.signs 35 0xa2512130612097a8325491834251a941213093a8325491834251a941213093a8325491834251a94193a89183954354a1a94193a853a851a84398918487a184a1a381a081a941) = box17503_11_gram1656_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa2512130612097a8325491834251a941213093a8325491834251a941213093a8325491834251a94193a89183954354a1a94193a853a851a84398918487a184a1a381a081a941 box17503_11_gram1656_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa2512130612097a8325491834251a941213093a8325491834251a941213093a8325491834251a94193a89183954354a1a94193a853a8 box17503_11_gram1656_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa2512130612097a8325491834251a941213093a8325491834251a941213093a8325491834251 box17503_11_gram1656_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa2512130612097a8325491834251a941213093a83254 box17503_11_gram1656_run24_eq (box17503_11_gram1656_run32_eq))))

private def box17503_11_gram1656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1656_run32 0 0 8 10 (-18469541836430) false).map Grid.toRows)
private def box17503_11_gram1656_left : Option (Grid 11) := box17503_11_gram1656_leftRows.map Grid.ofRows
private theorem box17503_11_gram1656_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1656_run32 0 0 8 10 (-18469541836430) false = box17503_11_gram1656_left := by decide +kernel

private def box17503_11_gram1656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1656_run32 0 0 8 10 (-18469541836430) true).map Grid.toRows)
private def box17503_11_gram1656_right : Option (Grid 11) := box17503_11_gram1656_rightRows.map Grid.ofRows
private theorem box17503_11_gram1656_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1656_run32 0 0 8 10 (-18469541836430) true = box17503_11_gram1656_right := by decide +kernel

private def box17503_11_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1656_left.bind (run row17503Orientation.signs 8 0x32a77296a2859285329442939762425182a0324093a8429872969276a2859285954354a143817251425182a0215097a875a853a851a850a8a28587a384a140a1a381a081a94182a0))).map Grid.toRows)
private def box17503_11_gram1657_run0 : Option (Grid 11) := box17503_11_gram1657_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1657_run0_eq : (box17503_11_gram1656_left.bind (run row17503Orientation.signs 8 0x32a77296a2859285329442939762425182a0324093a8429872969276a2859285954354a143817251425182a0215097a875a853a851a850a8a28587a384a140a1a381a081a94182a0)) = box17503_11_gram1657_run0 := by decide +kernel

private def box17503_11_gram1657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1657_run0.bind (run row17503Orientation.signs 8 0x32a77296a2859285329442939762425182a0324093a8429872969276a2859285954354a143817251425182a0215097a875a853a851a850a8))).map Grid.toRows)
private def box17503_11_gram1657_run8 : Option (Grid 11) := box17503_11_gram1657_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1657_run8_eq : (box17503_11_gram1657_run0.bind (run row17503Orientation.signs 8 0x32a77296a2859285329442939762425182a0324093a8429872969276a2859285954354a143817251425182a0215097a875a853a851a850a8)) = box17503_11_gram1657_run8 := by decide +kernel

private def box17503_11_gram1657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1657_run8.bind (run row17503Orientation.signs 8 0x32a77296a2859285329442939762425182a0324093a8429872969276a2859285954354a143817251))).map Grid.toRows)
private def box17503_11_gram1657_run16 : Option (Grid 11) := box17503_11_gram1657_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1657_run16_eq : (box17503_11_gram1657_run8.bind (run row17503Orientation.signs 8 0x32a77296a2859285329442939762425182a0324093a8429872969276a2859285954354a143817251)) = box17503_11_gram1657_run16 := by decide +kernel

private def box17503_11_gram1657_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1657_run16.bind (run row17503Orientation.signs 8 0x32a77296a2859285329442939762425182a0324093a84298))).map Grid.toRows)
private def box17503_11_gram1657_run24 : Option (Grid 11) := box17503_11_gram1657_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1657_run24_eq : (box17503_11_gram1657_run16.bind (run row17503Orientation.signs 8 0x32a77296a2859285329442939762425182a0324093a84298)) = box17503_11_gram1657_run24 := by decide +kernel

private def box17503_11_gram1657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1657_run24.bind (run row17503Orientation.signs 4 0x32a77296a2859285))).map Grid.toRows)
private def box17503_11_gram1657_run32 : Option (Grid 11) := box17503_11_gram1657_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1657_run32_eq : (box17503_11_gram1657_run24.bind (run row17503Orientation.signs 4 0x32a77296a2859285)) = box17503_11_gram1657_run32 := by decide +kernel

private theorem box17503_11_gram1657_run : box17503_11_gram1656_left.bind (run row17503Orientation.signs 36 0x32a77296a2859285329442939762425182a0324093a8429872969276a2859285954354a143817251425182a0215097a875a853a851a850a8a28587a384a140a1a381a081a94182a0) = box17503_11_gram1657_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x32a77296a2859285329442939762425182a0324093a8429872969276a2859285954354a143817251425182a0215097a875a853a851a850a8a28587a384a140a1a381a081a94182a0 box17503_11_gram1657_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x32a77296a2859285329442939762425182a0324093a8429872969276a2859285954354a143817251425182a0215097a875a853a851a850a8 box17503_11_gram1657_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x32a77296a2859285329442939762425182a0324093a8429872969276a2859285954354a143817251 box17503_11_gram1657_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x32a77296a2859285329442939762425182a0324093a84298 box17503_11_gram1657_run24_eq (box17503_11_gram1657_run32_eq))))

def box17503_11_gram1657 : Tree 11 := .close 36 0x32a77296a2859285329442939762425182a0324093a8429872969276a2859285954354a143817251425182a0215097a875a853a851a850a8a28587a384a140a1a381a081a94182a0
private theorem box17503_11_gram1657_checked : box17503_11_gram1657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1656_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1657_run (by decide +kernel)

private def box17503_11_gram1658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1656_right.bind (run row17503Orientation.signs 8 0x809490629251405160549543607254a16571403195a875a851a870a850a8439872969285918487a184a1a08182a0))).map Grid.toRows)
private def box17503_11_gram1658_run0 : Option (Grid 11) := box17503_11_gram1658_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1658_run0_eq : (box17503_11_gram1656_right.bind (run row17503Orientation.signs 8 0x809490629251405160549543607254a16571403195a875a851a870a850a8439872969285918487a184a1a08182a0)) = box17503_11_gram1658_run0 := by decide +kernel

private def box17503_11_gram1658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1658_run0.bind (run row17503Orientation.signs 8 0x809490629251405160549543607254a16571403195a875a851a870a850a8))).map Grid.toRows)
private def box17503_11_gram1658_run8 : Option (Grid 11) := box17503_11_gram1658_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1658_run8_eq : (box17503_11_gram1658_run0.bind (run row17503Orientation.signs 8 0x809490629251405160549543607254a16571403195a875a851a870a850a8)) = box17503_11_gram1658_run8 := by decide +kernel

private def box17503_11_gram1658_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1658_run8.bind (run row17503Orientation.signs 7 0x8094906292514051605495436072))).map Grid.toRows)
private def box17503_11_gram1658_run16 : Option (Grid 11) := box17503_11_gram1658_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1658_run16_eq : (box17503_11_gram1658_run8.bind (run row17503Orientation.signs 7 0x8094906292514051605495436072)) = box17503_11_gram1658_run16 := by decide +kernel

private theorem box17503_11_gram1658_run : box17503_11_gram1656_right.bind (run row17503Orientation.signs 23 0x809490629251405160549543607254a16571403195a875a851a870a850a8439872969285918487a184a1a08182a0) = box17503_11_gram1658_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490629251405160549543607254a16571403195a875a851a870a850a8439872969285918487a184a1a08182a0 box17503_11_gram1658_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490629251405160549543607254a16571403195a875a851a870a850a8 box17503_11_gram1658_run8_eq (box17503_11_gram1658_run16_eq))

def box17503_11_gram1658 : Tree 11 := .close 23 0x809490629251405160549543607254a16571403195a875a851a870a850a8439872969285918487a184a1a08182a0
private theorem box17503_11_gram1658_checked : box17503_11_gram1658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1656_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1658_run (by decide +kernel)

def box17503_11_gram1656 : Tree 11 := .split 35 0xa2512130612097a8325491834251a941213093a8325491834251a941213093a8325491834251a94193a89183954354a1a94193a853a851a84398918487a184a1a381a081a941 8 10 (-18469541836430) box17503_11_gram1657 box17503_11_gram1658
private theorem box17503_11_gram1656_checked : box17503_11_gram1656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1655_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1656_run box17503_11_gram1656_left_eq box17503_11_gram1656_right_eq box17503_11_gram1657_checked box17503_11_gram1658_checked

private def box17503_11_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1655_right.bind (run row17503Orientation.signs 8 0x9183a251213093a851a432544251a94154a153a851a851a49184a381a081))).map Grid.toRows)
private def box17503_11_gram1659_run0 : Option (Grid 11) := box17503_11_gram1659_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1659_run0_eq : (box17503_11_gram1655_right.bind (run row17503Orientation.signs 8 0x9183a251213093a851a432544251a94154a153a851a851a49184a381a081)) = box17503_11_gram1659_run0 := by decide +kernel

private def box17503_11_gram1659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1659_run0.bind (run row17503Orientation.signs 7 0x9183a251213093a851a432544251))).map Grid.toRows)
private def box17503_11_gram1659_run8 : Option (Grid 11) := box17503_11_gram1659_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1659_run8_eq : (box17503_11_gram1659_run0.bind (run row17503Orientation.signs 7 0x9183a251213093a851a432544251)) = box17503_11_gram1659_run8 := by decide +kernel

private theorem box17503_11_gram1659_run : box17503_11_gram1655_right.bind (run row17503Orientation.signs 15 0x9183a251213093a851a432544251a94154a153a851a851a49184a381a081) = box17503_11_gram1659_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9183a251213093a851a432544251a94154a153a851a851a49184a381a081 box17503_11_gram1659_run0_eq (box17503_11_gram1659_run8_eq)

private def box17503_11_gram1659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1659_run8 0 0 8 10 (-18469541836430) false).map Grid.toRows)
private def box17503_11_gram1659_left : Option (Grid 11) := box17503_11_gram1659_leftRows.map Grid.ofRows
private theorem box17503_11_gram1659_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1659_run8 0 0 8 10 (-18469541836430) false = box17503_11_gram1659_left := by decide +kernel

private def box17503_11_gram1659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1659_run8 0 0 8 10 (-18469541836430) true).map Grid.toRows)
private def box17503_11_gram1659_right : Option (Grid 11) := box17503_11_gram1659_rightRows.map Grid.ofRows
private theorem box17503_11_gram1659_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1659_run8 0 0 8 10 (-18469541836430) true = box17503_11_gram1659_right := by decide +kernel

private def box17503_11_gram1660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1659_left.bind (run row17503Orientation.signs 8 0x4310409890529285954354a1438182a095a853a851a850a8a28584a140a1a381a08182a0))).map Grid.toRows)
private def box17503_11_gram1660_run0 : Option (Grid 11) := box17503_11_gram1660_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1660_run0_eq : (box17503_11_gram1659_left.bind (run row17503Orientation.signs 8 0x4310409890529285954354a1438182a095a853a851a850a8a28584a140a1a381a08182a0)) = box17503_11_gram1660_run0 := by decide +kernel

private def box17503_11_gram1660_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1660_run0.bind (run row17503Orientation.signs 8 0x4310409890529285954354a1438182a095a853a8))).map Grid.toRows)
private def box17503_11_gram1660_run8 : Option (Grid 11) := box17503_11_gram1660_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1660_run8_eq : (box17503_11_gram1660_run0.bind (run row17503Orientation.signs 8 0x4310409890529285954354a1438182a095a853a8)) = box17503_11_gram1660_run8 := by decide +kernel

private def box17503_11_gram1660_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1660_run8.bind (run row17503Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box17503_11_gram1660_run16 : Option (Grid 11) := box17503_11_gram1660_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1660_run16_eq : (box17503_11_gram1660_run8.bind (run row17503Orientation.signs 2 0x43104098)) = box17503_11_gram1660_run16 := by decide +kernel

private theorem box17503_11_gram1660_run : box17503_11_gram1659_left.bind (run row17503Orientation.signs 18 0x4310409890529285954354a1438182a095a853a851a850a8a28584a140a1a381a08182a0) = box17503_11_gram1660_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x4310409890529285954354a1438182a095a853a851a850a8a28584a140a1a381a08182a0 box17503_11_gram1660_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x4310409890529285954354a1438182a095a853a8 box17503_11_gram1660_run8_eq (box17503_11_gram1660_run16_eq))

def box17503_11_gram1660 : Tree 11 := .close 18 0x4310409890529285954354a1438182a095a853a851a850a8a28584a140a1a381a08182a0
private theorem box17503_11_gram1660_checked : box17503_11_gram1660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1659_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1660_run (by decide +kernel)

private def box17503_11_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1659_right.bind (run row17503Orientation.signs 8 0x906290a892856072a94182a0729692859183954354a1a25182a0215097a893a853a851a870a850a8a285918487a384a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1661_run0 : Option (Grid 11) := box17503_11_gram1661_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1661_run0_eq : (box17503_11_gram1659_right.bind (run row17503Orientation.signs 8 0x906290a892856072a94182a0729692859183954354a1a25182a0215097a893a853a851a870a850a8a285918487a384a1a381a081a941)) = box17503_11_gram1661_run0 := by decide +kernel

private def box17503_11_gram1661_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1661_run0.bind (run row17503Orientation.signs 8 0x906290a892856072a94182a0729692859183954354a1a25182a0215097a893a853a851a870a8))).map Grid.toRows)
private def box17503_11_gram1661_run8 : Option (Grid 11) := box17503_11_gram1661_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1661_run8_eq : (box17503_11_gram1661_run0.bind (run row17503Orientation.signs 8 0x906290a892856072a94182a0729692859183954354a1a25182a0215097a893a853a851a870a8)) = box17503_11_gram1661_run8 := by decide +kernel

private def box17503_11_gram1661_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1661_run8.bind (run row17503Orientation.signs 8 0x906290a892856072a94182a0729692859183954354a1))).map Grid.toRows)
private def box17503_11_gram1661_run16 : Option (Grid 11) := box17503_11_gram1661_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1661_run16_eq : (box17503_11_gram1661_run8.bind (run row17503Orientation.signs 8 0x906290a892856072a94182a0729692859183954354a1)) = box17503_11_gram1661_run16 := by decide +kernel

private def box17503_11_gram1661_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1661_run16.bind (run row17503Orientation.signs 3 0x906290a89285))).map Grid.toRows)
private def box17503_11_gram1661_run24 : Option (Grid 11) := box17503_11_gram1661_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1661_run24_eq : (box17503_11_gram1661_run16.bind (run row17503Orientation.signs 3 0x906290a89285)) = box17503_11_gram1661_run24 := by decide +kernel

private theorem box17503_11_gram1661_run : box17503_11_gram1659_right.bind (run row17503Orientation.signs 27 0x906290a892856072a94182a0729692859183954354a1a25182a0215097a893a853a851a870a850a8a285918487a384a1a381a081a941) = box17503_11_gram1661_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x906290a892856072a94182a0729692859183954354a1a25182a0215097a893a853a851a870a850a8a285918487a384a1a381a081a941 box17503_11_gram1661_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x906290a892856072a94182a0729692859183954354a1a25182a0215097a893a853a851a870a8 box17503_11_gram1661_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x906290a892856072a94182a0729692859183954354a1 box17503_11_gram1661_run16_eq (box17503_11_gram1661_run24_eq)))

def box17503_11_gram1661 : Tree 11 := .close 27 0x906290a892856072a94182a0729692859183954354a1a25182a0215097a893a853a851a870a850a8a285918487a384a1a381a081a941
private theorem box17503_11_gram1661_checked : box17503_11_gram1661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1659_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1661_run (by decide +kernel)

def box17503_11_gram1659 : Tree 11 := .split 15 0x9183a251213093a851a432544251a94154a153a851a851a49184a381a081 8 10 (-18469541836430) box17503_11_gram1660 box17503_11_gram1661
private theorem box17503_11_gram1659_checked : box17503_11_gram1659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1655_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1659_run box17503_11_gram1659_left_eq box17503_11_gram1659_right_eq box17503_11_gram1660_checked box17503_11_gram1661_checked

def box17503_11_gram1655 : Tree 11 := .split 8 0x91839381438187a3918384a1a3818031 1 10 (143232695550819) box17503_11_gram1656 box17503_11_gram1659
private theorem box17503_11_gram1655_checked : box17503_11_gram1655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1653_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1655_run box17503_11_gram1655_left_eq box17503_11_gram1655_right_eq box17503_11_gram1656_checked box17503_11_gram1659_checked

def box17503_11_gram1653 : Tree 11 := .split 1 0xa041 1 8 (163049309957412) box17503_11_gram1654 box17503_11_gram1655
private theorem box17503_11_gram1653_checked : box17503_11_gram1653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1647_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1653_run box17503_11_gram1653_left_eq box17503_11_gram1653_right_eq box17503_11_gram1654_checked box17503_11_gram1655_checked

def box17503_11_gram1647 : Tree 11 := .split 0 0x0 1 10 (136994537865100) box17503_11_gram1648 box17503_11_gram1653
private theorem box17503_11_gram1647_checked : box17503_11_gram1647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1646_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1647_run box17503_11_gram1647_left_eq box17503_11_gram1647_right_eq box17503_11_gram1648_checked box17503_11_gram1653_checked

private def box17503_11_gram1662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1646_right.bind (run row17503Orientation.signs 2 0x438184a0))).map Grid.toRows)
private def box17503_11_gram1662_run0 : Option (Grid 11) := box17503_11_gram1662_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1662_run0_eq : (box17503_11_gram1646_right.bind (run row17503Orientation.signs 2 0x438184a0)) = box17503_11_gram1662_run0 := by decide +kernel

private theorem box17503_11_gram1662_run : box17503_11_gram1646_right.bind (run row17503Orientation.signs 2 0x438184a0) = box17503_11_gram1662_run0 :=
  box17503_11_gram1662_run0_eq

private def box17503_11_gram1662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1662_run0 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram1662_left : Option (Grid 11) := box17503_11_gram1662_leftRows.map Grid.ofRows
private theorem box17503_11_gram1662_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1662_run0 0 0 1 10 (136994537865100) false = box17503_11_gram1662_left := by decide +kernel

private def box17503_11_gram1662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1662_run0 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram1662_right : Option (Grid 11) := box17503_11_gram1662_rightRows.map Grid.ofRows
private theorem box17503_11_gram1662_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1662_run0 0 0 1 10 (136994537865100) true = box17503_11_gram1662_right := by decide +kernel

private def box17503_11_gram1663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1662_left.bind (run row17503Orientation.signs 8 0x93a8a9419184918384a093a840a17251a941a38075a870a8a08787a170a887a5918375a1938151a8918484a1a381a081))).map Grid.toRows)
private def box17503_11_gram1663_run0 : Option (Grid 11) := box17503_11_gram1663_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1663_run0_eq : (box17503_11_gram1662_left.bind (run row17503Orientation.signs 8 0x93a8a9419184918384a093a840a17251a941a38075a870a8a08787a170a887a5918375a1938151a8918484a1a381a081)) = box17503_11_gram1663_run0 := by decide +kernel

private def box17503_11_gram1663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1663_run0.bind (run row17503Orientation.signs 8 0x93a8a9419184918384a093a840a17251a941a38075a870a8a08787a170a887a5))).map Grid.toRows)
private def box17503_11_gram1663_run8 : Option (Grid 11) := box17503_11_gram1663_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1663_run8_eq : (box17503_11_gram1663_run0.bind (run row17503Orientation.signs 8 0x93a8a9419184918384a093a840a17251a941a38075a870a8a08787a170a887a5)) = box17503_11_gram1663_run8 := by decide +kernel

private def box17503_11_gram1663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1663_run8.bind (run row17503Orientation.signs 8 0x93a8a9419184918384a093a840a17251))).map Grid.toRows)
private def box17503_11_gram1663_run16 : Option (Grid 11) := box17503_11_gram1663_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1663_run16_eq : (box17503_11_gram1663_run8.bind (run row17503Orientation.signs 8 0x93a8a9419184918384a093a840a17251)) = box17503_11_gram1663_run16 := by decide +kernel

private theorem box17503_11_gram1663_run : box17503_11_gram1662_left.bind (run row17503Orientation.signs 24 0x93a8a9419184918384a093a840a17251a941a38075a870a8a08787a170a887a5918375a1938151a8918484a1a381a081) = box17503_11_gram1663_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x93a8a9419184918384a093a840a17251a941a38075a870a8a08787a170a887a5918375a1938151a8918484a1a381a081 box17503_11_gram1663_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x93a8a9419184918384a093a840a17251a941a38075a870a8a08787a170a887a5 box17503_11_gram1663_run8_eq (box17503_11_gram1663_run16_eq))

private def box17503_11_gram1663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1663_run16 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1663_left : Option (Grid 11) := box17503_11_gram1663_leftRows.map Grid.ofRows
private theorem box17503_11_gram1663_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1663_run16 0 0 1 8 (163049309957412) false = box17503_11_gram1663_left := by decide +kernel

private def box17503_11_gram1663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1663_run16 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1663_right : Option (Grid 11) := box17503_11_gram1663_rightRows.map Grid.ofRows
private theorem box17503_11_gram1663_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1663_run16 0 0 1 8 (163049309957412) true = box17503_11_gram1663_right := by decide +kernel

private def box17503_11_gram1664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1663_left.bind (run row17503Orientation.signs 8 0x90769084605497629781408165717251923184a054a021a03270723075a893a871a870a850a8a08791a487a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_11_gram1664_run0 : Option (Grid 11) := box17503_11_gram1664_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1664_run0_eq : (box17503_11_gram1663_left.bind (run row17503Orientation.signs 8 0x90769084605497629781408165717251923184a054a021a03270723075a893a871a870a850a8a08791a487a140a1a981a381a0818031)) = box17503_11_gram1664_run0 := by decide +kernel

private def box17503_11_gram1664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1664_run0.bind (run row17503Orientation.signs 8 0x90769084605497629781408165717251923184a054a021a03270723075a893a871a870a850a8))).map Grid.toRows)
private def box17503_11_gram1664_run8 : Option (Grid 11) := box17503_11_gram1664_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1664_run8_eq : (box17503_11_gram1664_run0.bind (run row17503Orientation.signs 8 0x90769084605497629781408165717251923184a054a021a03270723075a893a871a870a850a8)) = box17503_11_gram1664_run8 := by decide +kernel

private def box17503_11_gram1664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1664_run8.bind (run row17503Orientation.signs 8 0x90769084605497629781408165717251923184a054a0))).map Grid.toRows)
private def box17503_11_gram1664_run16 : Option (Grid 11) := box17503_11_gram1664_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1664_run16_eq : (box17503_11_gram1664_run8.bind (run row17503Orientation.signs 8 0x90769084605497629781408165717251923184a054a0)) = box17503_11_gram1664_run16 := by decide +kernel

private def box17503_11_gram1664_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1664_run16.bind (run row17503Orientation.signs 3 0x907690846054))).map Grid.toRows)
private def box17503_11_gram1664_run24 : Option (Grid 11) := box17503_11_gram1664_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1664_run24_eq : (box17503_11_gram1664_run16.bind (run row17503Orientation.signs 3 0x907690846054)) = box17503_11_gram1664_run24 := by decide +kernel

private theorem box17503_11_gram1664_run : box17503_11_gram1663_left.bind (run row17503Orientation.signs 27 0x90769084605497629781408165717251923184a054a021a03270723075a893a871a870a850a8a08791a487a140a1a981a381a0818031) = box17503_11_gram1664_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x90769084605497629781408165717251923184a054a021a03270723075a893a871a870a850a8a08791a487a140a1a981a381a0818031 box17503_11_gram1664_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x90769084605497629781408165717251923184a054a021a03270723075a893a871a870a850a8 box17503_11_gram1664_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x90769084605497629781408165717251923184a054a0 box17503_11_gram1664_run16_eq (box17503_11_gram1664_run24_eq)))

def box17503_11_gram1664 : Tree 11 := .close 27 0x90769084605497629781408165717251923184a054a021a03270723075a893a871a870a850a8a08791a487a140a1a981a381a0818031
private theorem box17503_11_gram1664_checked : box17503_11_gram1664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1663_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1664_run (by decide +kernel)

private def box17503_11_gram1665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1663_right.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041923121a0a290a98095809180a940213090a8409892769076918432546054978165714251a941403184a054a0723053a871a851a870a850a84398a08761949184918384a1a3814381a08140818031))).map Grid.toRows)
private def box17503_11_gram1665_run0 : Option (Grid 11) := box17503_11_gram1665_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1665_run0_eq : (box17503_11_gram1663_right.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041923121a0a290a98095809180a940213090a8409892769076918432546054978165714251a941403184a054a0723053a871a851a870a850a84398a08761949184918384a1a3814381a08140818031)) = box17503_11_gram1665_run0 := by decide +kernel

private def box17503_11_gram1665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1665_run0.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041923121a0a290a98095809180a940213090a8409892769076918432546054978165714251a941403184a054a0723053a871a851a870a850a84398a0876194))).map Grid.toRows)
private def box17503_11_gram1665_run8 : Option (Grid 11) := box17503_11_gram1665_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1665_run8_eq : (box17503_11_gram1665_run0.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041923121a0a290a98095809180a940213090a8409892769076918432546054978165714251a941403184a054a0723053a871a851a870a850a84398a0876194)) = box17503_11_gram1665_run8 := by decide +kernel

private def box17503_11_gram1665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1665_run8.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041923121a0a290a98095809180a940213090a8409892769076918432546054978165714251a941403184a054a07230))).map Grid.toRows)
private def box17503_11_gram1665_run16 : Option (Grid 11) := box17503_11_gram1665_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1665_run16_eq : (box17503_11_gram1665_run8.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041923121a0a290a98095809180a940213090a8409892769076918432546054978165714251a941403184a054a07230)) = box17503_11_gram1665_run16 := by decide +kernel

private def box17503_11_gram1665_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1665_run16.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041923121a0a290a98095809180a940213090a8409892769076918432546054))).map Grid.toRows)
private def box17503_11_gram1665_run24 : Option (Grid 11) := box17503_11_gram1665_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1665_run24_eq : (box17503_11_gram1665_run16.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041923121a0a290a98095809180a940213090a8409892769076918432546054)) = box17503_11_gram1665_run24 := by decide +kernel

private def box17503_11_gram1665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1665_run24.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041923121a0a290a98095809180a940))).map Grid.toRows)
private def box17503_11_gram1665_run32 : Option (Grid 11) := box17503_11_gram1665_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1665_run32_eq : (box17503_11_gram1665_run24.bind (run row17503Orientation.signs 8 0x905295a190a150a1a941a041923121a0a290a98095809180a940)) = box17503_11_gram1665_run32 := by decide +kernel

private def box17503_11_gram1665_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1665_run32.bind (run row17503Orientation.signs 5 0x905295a190a150a1a941))).map Grid.toRows)
private def box17503_11_gram1665_run40 : Option (Grid 11) := box17503_11_gram1665_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1665_run40_eq : (box17503_11_gram1665_run32.bind (run row17503Orientation.signs 5 0x905295a190a150a1a941)) = box17503_11_gram1665_run40 := by decide +kernel

private theorem box17503_11_gram1665_run : box17503_11_gram1663_right.bind (run row17503Orientation.signs 45 0x905295a190a150a1a941a041923121a0a290a98095809180a940213090a8409892769076918432546054978165714251a941403184a054a0723053a871a851a870a850a84398a08761949184918384a1a3814381a08140818031) = box17503_11_gram1665_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x905295a190a150a1a941a041923121a0a290a98095809180a940213090a8409892769076918432546054978165714251a941403184a054a0723053a871a851a870a850a84398a08761949184918384a1a3814381a08140818031 box17503_11_gram1665_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x905295a190a150a1a941a041923121a0a290a98095809180a940213090a8409892769076918432546054978165714251a941403184a054a0723053a871a851a870a850a84398a0876194 box17503_11_gram1665_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x905295a190a150a1a941a041923121a0a290a98095809180a940213090a8409892769076918432546054978165714251a941403184a054a07230 box17503_11_gram1665_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x905295a190a150a1a941a041923121a0a290a98095809180a940213090a8409892769076918432546054 box17503_11_gram1665_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x905295a190a150a1a941a041923121a0a290a98095809180a940 box17503_11_gram1665_run32_eq (box17503_11_gram1665_run40_eq)))))

def box17503_11_gram1665 : Tree 11 := .close 45 0x905295a190a150a1a941a041923121a0a290a98095809180a940213090a8409892769076918432546054978165714251a941403184a054a0723053a871a851a870a850a84398a08761949184918384a1a3814381a08140818031
private theorem box17503_11_gram1665_checked : box17503_11_gram1665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1663_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1665_run (by decide +kernel)

def box17503_11_gram1663 : Tree 11 := .split 24 0x93a8a9419184918384a093a840a17251a941a38075a870a8a08787a170a887a5918375a1938151a8918484a1a381a081 1 8 (163049309957412) box17503_11_gram1664 box17503_11_gram1665
private theorem box17503_11_gram1663_checked : box17503_11_gram1663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1662_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1663_run box17503_11_gram1663_left_eq box17503_11_gram1663_right_eq box17503_11_gram1664_checked box17503_11_gram1665_checked

private def box17503_11_gram1666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1662_right.bind (run row17503Orientation.signs 8 0x32549183425193a8a941918354a1938175a853a851a851a4918487a384a1a381a041))).map Grid.toRows)
private def box17503_11_gram1666_run0 : Option (Grid 11) := box17503_11_gram1666_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1666_run0_eq : (box17503_11_gram1662_right.bind (run row17503Orientation.signs 8 0x32549183425193a8a941918354a1938175a853a851a851a4918487a384a1a381a041)) = box17503_11_gram1666_run0 := by decide +kernel

private def box17503_11_gram1666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1666_run0.bind (run row17503Orientation.signs 8 0x32549183425193a8a941918354a1938175a8))).map Grid.toRows)
private def box17503_11_gram1666_run8 : Option (Grid 11) := box17503_11_gram1666_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1666_run8_eq : (box17503_11_gram1666_run0.bind (run row17503Orientation.signs 8 0x32549183425193a8a941918354a1938175a8)) = box17503_11_gram1666_run8 := by decide +kernel

private def box17503_11_gram1666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1666_run8.bind (run row17503Orientation.signs 1 0x3254))).map Grid.toRows)
private def box17503_11_gram1666_run16 : Option (Grid 11) := box17503_11_gram1666_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1666_run16_eq : (box17503_11_gram1666_run8.bind (run row17503Orientation.signs 1 0x3254)) = box17503_11_gram1666_run16 := by decide +kernel

private theorem box17503_11_gram1666_run : box17503_11_gram1662_right.bind (run row17503Orientation.signs 17 0x32549183425193a8a941918354a1938175a853a851a851a4918487a384a1a381a041) = box17503_11_gram1666_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x32549183425193a8a941918354a1938175a853a851a851a4918487a384a1a381a041 box17503_11_gram1666_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x32549183425193a8a941918354a1938175a8 box17503_11_gram1666_run8_eq (box17503_11_gram1666_run16_eq))

private def box17503_11_gram1666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1666_run16 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1666_left : Option (Grid 11) := box17503_11_gram1666_leftRows.map Grid.ofRows
private theorem box17503_11_gram1666_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1666_run16 0 0 1 8 (163049309957412) false = box17503_11_gram1666_left := by decide +kernel

private def box17503_11_gram1666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1666_run16 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1666_right : Option (Grid 11) := box17503_11_gram1666_rightRows.map Grid.ofRows
private theorem box17503_11_gram1666_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1666_run16 0 0 1 8 (163049309957412) true = box17503_11_gram1666_right := by decide +kernel

private def box17503_11_gram1667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1666_left.bind (run row17503Orientation.signs 8 0x9062923190313240213093a860a84296869491843254438140814251a941923184a054a06450213093a853a850a89184325484a140a1a981a3814381a08165714251a94180312130))).map Grid.toRows)
private def box17503_11_gram1667_run0 : Option (Grid 11) := box17503_11_gram1667_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1667_run0_eq : (box17503_11_gram1666_left.bind (run row17503Orientation.signs 8 0x9062923190313240213093a860a84296869491843254438140814251a941923184a054a06450213093a853a850a89184325484a140a1a981a3814381a08165714251a94180312130)) = box17503_11_gram1667_run0 := by decide +kernel

private def box17503_11_gram1667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1667_run0.bind (run row17503Orientation.signs 8 0x9062923190313240213093a860a84296869491843254438140814251a941923184a054a06450213093a853a850a89184325484a140a1a981))).map Grid.toRows)
private def box17503_11_gram1667_run8 : Option (Grid 11) := box17503_11_gram1667_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1667_run8_eq : (box17503_11_gram1667_run0.bind (run row17503Orientation.signs 8 0x9062923190313240213093a860a84296869491843254438140814251a941923184a054a06450213093a853a850a89184325484a140a1a981)) = box17503_11_gram1667_run8 := by decide +kernel

private def box17503_11_gram1667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1667_run8.bind (run row17503Orientation.signs 8 0x9062923190313240213093a860a84296869491843254438140814251a941923184a054a064502130))).map Grid.toRows)
private def box17503_11_gram1667_run16 : Option (Grid 11) := box17503_11_gram1667_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1667_run16_eq : (box17503_11_gram1667_run8.bind (run row17503Orientation.signs 8 0x9062923190313240213093a860a84296869491843254438140814251a941923184a054a064502130)) = box17503_11_gram1667_run16 := by decide +kernel

private def box17503_11_gram1667_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1667_run16.bind (run row17503Orientation.signs 8 0x9062923190313240213093a860a842968694918432544381))).map Grid.toRows)
private def box17503_11_gram1667_run24 : Option (Grid 11) := box17503_11_gram1667_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1667_run24_eq : (box17503_11_gram1667_run16.bind (run row17503Orientation.signs 8 0x9062923190313240213093a860a842968694918432544381)) = box17503_11_gram1667_run24 := by decide +kernel

private def box17503_11_gram1667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1667_run24.bind (run row17503Orientation.signs 4 0x9062923190313240))).map Grid.toRows)
private def box17503_11_gram1667_run32 : Option (Grid 11) := box17503_11_gram1667_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1667_run32_eq : (box17503_11_gram1667_run24.bind (run row17503Orientation.signs 4 0x9062923190313240)) = box17503_11_gram1667_run32 := by decide +kernel

private theorem box17503_11_gram1667_run : box17503_11_gram1666_left.bind (run row17503Orientation.signs 36 0x9062923190313240213093a860a84296869491843254438140814251a941923184a054a06450213093a853a850a89184325484a140a1a981a3814381a08165714251a94180312130) = box17503_11_gram1667_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x9062923190313240213093a860a84296869491843254438140814251a941923184a054a06450213093a853a850a89184325484a140a1a981a3814381a08165714251a94180312130 box17503_11_gram1667_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x9062923190313240213093a860a84296869491843254438140814251a941923184a054a06450213093a853a850a89184325484a140a1a981 box17503_11_gram1667_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x9062923190313240213093a860a84296869491843254438140814251a941923184a054a064502130 box17503_11_gram1667_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x9062923190313240213093a860a842968694918432544381 box17503_11_gram1667_run24_eq (box17503_11_gram1667_run32_eq))))

def box17503_11_gram1667 : Tree 11 := .close 36 0x9062923190313240213093a860a84296869491843254438140814251a941923184a054a06450213093a853a850a89184325484a140a1a981a3814381a08165714251a94180312130
private theorem box17503_11_gram1667_checked : box17503_11_gram1667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1666_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1667_run (by decide +kernel)

private def box17503_11_gram1668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1666_right.bind (run row17503Orientation.signs 8 0xa8408410409890629231213093a8918432546054918354a165714251a94140312130612075a853a851a850a84398325487a384a1a3814381a08180312130))).map Grid.toRows)
private def box17503_11_gram1668_run0 : Option (Grid 11) := box17503_11_gram1668_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1668_run0_eq : (box17503_11_gram1666_right.bind (run row17503Orientation.signs 8 0xa8408410409890629231213093a8918432546054918354a165714251a94140312130612075a853a851a850a84398325487a384a1a3814381a08180312130)) = box17503_11_gram1668_run0 := by decide +kernel

private def box17503_11_gram1668_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1668_run0.bind (run row17503Orientation.signs 8 0xa8408410409890629231213093a8918432546054918354a165714251a94140312130612075a853a851a850a84398))).map Grid.toRows)
private def box17503_11_gram1668_run8 : Option (Grid 11) := box17503_11_gram1668_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1668_run8_eq : (box17503_11_gram1668_run0.bind (run row17503Orientation.signs 8 0xa8408410409890629231213093a8918432546054918354a165714251a94140312130612075a853a851a850a84398)) = box17503_11_gram1668_run8 := by decide +kernel

private def box17503_11_gram1668_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1668_run8.bind (run row17503Orientation.signs 8 0xa8408410409890629231213093a8918432546054918354a165714251a941))).map Grid.toRows)
private def box17503_11_gram1668_run16 : Option (Grid 11) := box17503_11_gram1668_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1668_run16_eq : (box17503_11_gram1668_run8.bind (run row17503Orientation.signs 8 0xa8408410409890629231213093a8918432546054918354a165714251a941)) = box17503_11_gram1668_run16 := by decide +kernel

private def box17503_11_gram1668_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1668_run16.bind (run row17503Orientation.signs 7 0xa8408410409890629231213093a8))).map Grid.toRows)
private def box17503_11_gram1668_run24 : Option (Grid 11) := box17503_11_gram1668_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1668_run24_eq : (box17503_11_gram1668_run16.bind (run row17503Orientation.signs 7 0xa8408410409890629231213093a8)) = box17503_11_gram1668_run24 := by decide +kernel

private theorem box17503_11_gram1668_run : box17503_11_gram1666_right.bind (run row17503Orientation.signs 31 0xa8408410409890629231213093a8918432546054918354a165714251a94140312130612075a853a851a850a84398325487a384a1a3814381a08180312130) = box17503_11_gram1668_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa8408410409890629231213093a8918432546054918354a165714251a94140312130612075a853a851a850a84398325487a384a1a3814381a08180312130 box17503_11_gram1668_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa8408410409890629231213093a8918432546054918354a165714251a94140312130612075a853a851a850a84398 box17503_11_gram1668_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa8408410409890629231213093a8918432546054918354a165714251a941 box17503_11_gram1668_run16_eq (box17503_11_gram1668_run24_eq)))

def box17503_11_gram1668 : Tree 11 := .close 31 0xa8408410409890629231213093a8918432546054918354a165714251a94140312130612075a853a851a850a84398325487a384a1a3814381a08180312130
private theorem box17503_11_gram1668_checked : box17503_11_gram1668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1666_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1668_run (by decide +kernel)

def box17503_11_gram1666 : Tree 11 := .split 17 0x32549183425193a8a941918354a1938175a853a851a851a4918487a384a1a381a041 1 8 (163049309957412) box17503_11_gram1667 box17503_11_gram1668
private theorem box17503_11_gram1666_checked : box17503_11_gram1666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1662_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1666_run box17503_11_gram1666_left_eq box17503_11_gram1666_right_eq box17503_11_gram1667_checked box17503_11_gram1668_checked

def box17503_11_gram1662 : Tree 11 := .split 2 0x438184a0 1 10 (136994537865100) box17503_11_gram1663 box17503_11_gram1666
private theorem box17503_11_gram1662_checked : box17503_11_gram1662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1646_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1662_run box17503_11_gram1662_left_eq box17503_11_gram1662_right_eq box17503_11_gram1663_checked box17503_11_gram1666_checked

def box17503_11_gram1646 : Tree 11 := .split 4 0x904140a1a0818031 8 10 (-12231384150710) box17503_11_gram1647 box17503_11_gram1662
theorem box17503_11_gram1646_checked : box17503_11_gram1646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1645_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1646_run box17503_11_gram1646_left_eq box17503_11_gram1646_right_eq box17503_11_gram1647_checked box17503_11_gram1662_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
