module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1949_right.bind (run row17503Orientation.signs 6 0x9183938191a451a49183a371))).map Grid.toRows)
private def box17503_13_gram1969_run0 : Option (Grid 11) := box17503_13_gram1969_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1969_run0_eq : (box17503_13_gram1949_right.bind (run row17503Orientation.signs 6 0x9183938191a451a49183a371)) = box17503_13_gram1969_run0 := by decide +kernel

private theorem box17503_13_gram1969_run : box17503_13_gram1949_right.bind (run row17503Orientation.signs 6 0x9183938191a451a49183a371) = box17503_13_gram1969_run0 :=
  box17503_13_gram1969_run0_eq

private def box17503_13_gram1969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1969_run0 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram1969_left : Option (Grid 11) := box17503_13_gram1969_leftRows.map Grid.ofRows
private theorem box17503_13_gram1969_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1969_run0 0 0 8 10 (-14568752610478) false = box17503_13_gram1969_left := by decide +kernel

private def box17503_13_gram1969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1969_run0 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram1969_right : Option (Grid 11) := box17503_13_gram1969_rightRows.map Grid.ofRows
private theorem box17503_13_gram1969_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1969_run0 0 0 8 10 (-14568752610478) true = box17503_13_gram1969_right := by decide +kernel

private def box17503_13_gram1970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1969_left.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_13_gram1970_run0 : Option (Grid 11) := box17503_13_gram1970_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1970_run0_eq : (box17503_13_gram1969_left.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_13_gram1970_run0 := by decide +kernel

private theorem box17503_13_gram1970_run : box17503_13_gram1969_left.bind (run row17503Orientation.signs 1 0x95a8) = box17503_13_gram1970_run0 :=
  box17503_13_gram1970_run0_eq

private def box17503_13_gram1970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1970_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1970_left : Option (Grid 11) := box17503_13_gram1970_leftRows.map Grid.ofRows
private theorem box17503_13_gram1970_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1970_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1970_left := by decide +kernel

private def box17503_13_gram1970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1970_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1970_right : Option (Grid 11) := box17503_13_gram1970_rightRows.map Grid.ofRows
private theorem box17503_13_gram1970_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1970_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1970_right := by decide +kernel

private def box17503_13_gram1971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1970_left.bind (run row17503Orientation.signs 2 0x90318031))).map Grid.toRows)
private def box17503_13_gram1971_run0 : Option (Grid 11) := box17503_13_gram1971_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1971_run0_eq : (box17503_13_gram1970_left.bind (run row17503Orientation.signs 2 0x90318031)) = box17503_13_gram1971_run0 := by decide +kernel

private theorem box17503_13_gram1971_run : box17503_13_gram1970_left.bind (run row17503Orientation.signs 2 0x90318031) = box17503_13_gram1971_run0 :=
  box17503_13_gram1971_run0_eq

private def box17503_13_gram1971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1971_run0 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1971_left : Option (Grid 11) := box17503_13_gram1971_leftRows.map Grid.ofRows
private theorem box17503_13_gram1971_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1971_run0 0 0 1 10 (144535717181143) false = box17503_13_gram1971_left := by decide +kernel

private def box17503_13_gram1971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1971_run0 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1971_right : Option (Grid 11) := box17503_13_gram1971_rightRows.map Grid.ofRows
private theorem box17503_13_gram1971_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1971_run0 0 0 1 10 (144535717181143) true = box17503_13_gram1971_right := by decide +kernel

private def box17503_13_gram1972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1971_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a854a14381a251a94151a8918484a1a381))).map Grid.toRows)
private def box17503_13_gram1972_run0 : Option (Grid 11) := box17503_13_gram1972_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1972_run0_eq : (box17503_13_gram1971_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a854a14381a251a94151a8918484a1a381)) = box17503_13_gram1972_run0 := by decide +kernel

private def box17503_13_gram1972_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1972_run0.bind (run row17503Orientation.signs 4 0x93a8a941918393a8))).map Grid.toRows)
private def box17503_13_gram1972_run8 : Option (Grid 11) := box17503_13_gram1972_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1972_run8_eq : (box17503_13_gram1972_run0.bind (run row17503Orientation.signs 4 0x93a8a941918393a8)) = box17503_13_gram1972_run8 := by decide +kernel

private theorem box17503_13_gram1972_run : box17503_13_gram1971_left.bind (run row17503Orientation.signs 12 0x93a8a941918393a854a14381a251a94151a8918484a1a381) = box17503_13_gram1972_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a941918393a854a14381a251a94151a8918484a1a381 box17503_13_gram1972_run0_eq (box17503_13_gram1972_run8_eq)

private def box17503_13_gram1972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1972_run8 0 0 8 10 (-20757655685272) false).map Grid.toRows)
private def box17503_13_gram1972_left : Option (Grid 11) := box17503_13_gram1972_leftRows.map Grid.ofRows
private theorem box17503_13_gram1972_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1972_run8 0 0 8 10 (-20757655685272) false = box17503_13_gram1972_left := by decide +kernel

private def box17503_13_gram1972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1972_run8 0 0 8 10 (-20757655685272) true).map Grid.toRows)
private def box17503_13_gram1972_right : Option (Grid 11) := box17503_13_gram1972_rightRows.map Grid.ofRows
private theorem box17503_13_gram1972_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1972_run8 0 0 8 10 (-20757655685272) true = box17503_13_gram1972_right := by decide +kernel

private def box17503_13_gram1973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1972_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9419541a041a290a98095809180a940a09840989062607290a87296928582a097a8954354a14381a251a941215053a851a870a850a8918487a3918384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1973_run0 : Option (Grid 11) := box17503_13_gram1973_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1973_run0_eq : (box17503_13_gram1972_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9419541a041a290a98095809180a940a09840989062607290a87296928582a097a8954354a14381a251a941215053a851a870a850a8918487a3918384a140a1a381a081)) = box17503_13_gram1973_run0 := by decide +kernel

private def box17503_13_gram1973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1973_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9419541a041a290a98095809180a940a09840989062607290a87296928582a097a8954354a14381a251a941215053a851a870a8))).map Grid.toRows)
private def box17503_13_gram1973_run8 : Option (Grid 11) := box17503_13_gram1973_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1973_run8_eq : (box17503_13_gram1973_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9419541a041a290a98095809180a940a09840989062607290a87296928582a097a8954354a14381a251a941215053a851a870a8)) = box17503_13_gram1973_run8 := by decide +kernel

private def box17503_13_gram1973_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1973_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9419541a041a290a98095809180a940a09840989062607290a87296928582a097a89543))).map Grid.toRows)
private def box17503_13_gram1973_run16 : Option (Grid 11) := box17503_13_gram1973_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1973_run16_eq : (box17503_13_gram1973_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9419541a041a290a98095809180a940a09840989062607290a87296928582a097a89543)) = box17503_13_gram1973_run16 := by decide +kernel

private def box17503_13_gram1973_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1973_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9419541a041a290a98095809180a940a0984098))).map Grid.toRows)
private def box17503_13_gram1973_run24 : Option (Grid 11) := box17503_13_gram1973_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1973_run24_eq : (box17503_13_gram1973_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a9419541a041a290a98095809180a940a0984098)) = box17503_13_gram1973_run24 := by decide +kernel

private def box17503_13_gram1973_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1973_run24.bind (run row17503Orientation.signs 6 0x905292a190a150a1a9419541))).map Grid.toRows)
private def box17503_13_gram1973_run32 : Option (Grid 11) := box17503_13_gram1973_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1973_run32_eq : (box17503_13_gram1973_run24.bind (run row17503Orientation.signs 6 0x905292a190a150a1a9419541)) = box17503_13_gram1973_run32 := by decide +kernel

private theorem box17503_13_gram1973_run : box17503_13_gram1972_left.bind (run row17503Orientation.signs 38 0x905292a190a150a1a9419541a041a290a98095809180a940a09840989062607290a87296928582a097a8954354a14381a251a941215053a851a870a850a8918487a3918384a140a1a381a081) = box17503_13_gram1973_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x905292a190a150a1a9419541a041a290a98095809180a940a09840989062607290a87296928582a097a8954354a14381a251a941215053a851a870a850a8918487a3918384a140a1a381a081 box17503_13_gram1973_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x905292a190a150a1a9419541a041a290a98095809180a940a09840989062607290a87296928582a097a8954354a14381a251a941215053a851a870a8 box17503_13_gram1973_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x905292a190a150a1a9419541a041a290a98095809180a940a09840989062607290a87296928582a097a89543 box17503_13_gram1973_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a190a150a1a9419541a041a290a98095809180a940a0984098 box17503_13_gram1973_run24_eq (box17503_13_gram1973_run32_eq))))

def box17503_13_gram1973 : Tree 11 := .close 38 0x905292a190a150a1a9419541a041a290a98095809180a940a09840989062607290a87296928582a097a8954354a14381a251a941215053a851a870a850a8918487a3918384a140a1a381a081
private theorem box17503_13_gram1973_checked : box17503_13_gram1973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1972_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1973_run (by decide +kernel)

private def box17503_13_gram1974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1972_right.bind (run row17503Orientation.signs 8 0x841040989062925140519541213091a8928532546054918354a165714251a941954182a095a875a893a853a851a850a887a3918384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1974_run0 : Option (Grid 11) := box17503_13_gram1974_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1974_run0_eq : (box17503_13_gram1972_right.bind (run row17503Orientation.signs 8 0x841040989062925140519541213091a8928532546054918354a165714251a941954182a095a875a893a853a851a850a887a3918384a140a1a381a081)) = box17503_13_gram1974_run0 := by decide +kernel

private def box17503_13_gram1974_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1974_run0.bind (run row17503Orientation.signs 8 0x841040989062925140519541213091a8928532546054918354a165714251a941954182a095a875a893a853a8))).map Grid.toRows)
private def box17503_13_gram1974_run8 : Option (Grid 11) := box17503_13_gram1974_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1974_run8_eq : (box17503_13_gram1974_run0.bind (run row17503Orientation.signs 8 0x841040989062925140519541213091a8928532546054918354a165714251a941954182a095a875a893a853a8)) = box17503_13_gram1974_run8 := by decide +kernel

private def box17503_13_gram1974_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1974_run8.bind (run row17503Orientation.signs 8 0x841040989062925140519541213091a8928532546054918354a16571))).map Grid.toRows)
private def box17503_13_gram1974_run16 : Option (Grid 11) := box17503_13_gram1974_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1974_run16_eq : (box17503_13_gram1974_run8.bind (run row17503Orientation.signs 8 0x841040989062925140519541213091a8928532546054918354a16571)) = box17503_13_gram1974_run16 := by decide +kernel

private def box17503_13_gram1974_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1974_run16.bind (run row17503Orientation.signs 6 0x841040989062925140519541))).map Grid.toRows)
private def box17503_13_gram1974_run24 : Option (Grid 11) := box17503_13_gram1974_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1974_run24_eq : (box17503_13_gram1974_run16.bind (run row17503Orientation.signs 6 0x841040989062925140519541)) = box17503_13_gram1974_run24 := by decide +kernel

private theorem box17503_13_gram1974_run : box17503_13_gram1972_right.bind (run row17503Orientation.signs 30 0x841040989062925140519541213091a8928532546054918354a165714251a941954182a095a875a893a853a851a850a887a3918384a140a1a381a081) = box17503_13_gram1974_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x841040989062925140519541213091a8928532546054918354a165714251a941954182a095a875a893a853a851a850a887a3918384a140a1a381a081 box17503_13_gram1974_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x841040989062925140519541213091a8928532546054918354a165714251a941954182a095a875a893a853a8 box17503_13_gram1974_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x841040989062925140519541213091a8928532546054918354a16571 box17503_13_gram1974_run16_eq (box17503_13_gram1974_run24_eq)))

def box17503_13_gram1974 : Tree 11 := .close 30 0x841040989062925140519541213091a8928532546054918354a165714251a941954182a095a875a893a853a851a850a887a3918384a140a1a381a081
private theorem box17503_13_gram1974_checked : box17503_13_gram1974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1972_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1974_run (by decide +kernel)

def box17503_13_gram1972 : Tree 11 := .split 12 0x93a8a941918393a854a14381a251a94151a8918484a1a381 8 10 (-20757655685272) box17503_13_gram1973 box17503_13_gram1974
private theorem box17503_13_gram1972_checked : box17503_13_gram1972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1971_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1972_run box17503_13_gram1972_left_eq box17503_13_gram1972_right_eq box17503_13_gram1973_checked box17503_13_gram1974_checked

private def box17503_13_gram1975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1971_right.bind (run row17503Orientation.signs 8 0x93a851a454a15081a251a94151a4918354a193a851a851a4918484a1a381a941))).map Grid.toRows)
private def box17503_13_gram1975_run0 : Option (Grid 11) := box17503_13_gram1975_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1975_run0_eq : (box17503_13_gram1971_right.bind (run row17503Orientation.signs 8 0x93a851a454a15081a251a94151a4918354a193a851a851a4918484a1a381a941)) = box17503_13_gram1975_run0 := by decide +kernel

private def box17503_13_gram1975_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1975_run0.bind (run row17503Orientation.signs 8 0x93a851a454a15081a251a94151a49183))).map Grid.toRows)
private def box17503_13_gram1975_run8 : Option (Grid 11) := box17503_13_gram1975_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1975_run8_eq : (box17503_13_gram1975_run0.bind (run row17503Orientation.signs 8 0x93a851a454a15081a251a94151a49183)) = box17503_13_gram1975_run8 := by decide +kernel

private theorem box17503_13_gram1975_run : box17503_13_gram1971_right.bind (run row17503Orientation.signs 16 0x93a851a454a15081a251a94151a4918354a193a851a851a4918484a1a381a941) = box17503_13_gram1975_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a851a454a15081a251a94151a4918354a193a851a851a4918484a1a381a941 box17503_13_gram1975_run0_eq (box17503_13_gram1975_run8_eq)

private def box17503_13_gram1975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1975_run8 0 0 8 10 (-20757655685272) false).map Grid.toRows)
private def box17503_13_gram1975_left : Option (Grid 11) := box17503_13_gram1975_leftRows.map Grid.ofRows
private theorem box17503_13_gram1975_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1975_run8 0 0 8 10 (-20757655685272) false = box17503_13_gram1975_left := by decide +kernel

private def box17503_13_gram1975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1975_run8 0 0 8 10 (-20757655685272) true).map Grid.toRows)
private def box17503_13_gram1975_right : Option (Grid 11) := box17503_13_gram1975_rightRows.map Grid.ofRows
private theorem box17503_13_gram1975_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1975_run8 0 0 8 10 (-20757655685272) true = box17503_13_gram1975_right := by decide +kernel

private def box17503_13_gram1976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1975_left.bind (run row17503Orientation.signs 8 0x84104098905295a89285954354a14381a94182a053a851a850a89184918384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1976_run0 : Option (Grid 11) := box17503_13_gram1976_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1976_run0_eq : (box17503_13_gram1975_left.bind (run row17503Orientation.signs 8 0x84104098905295a89285954354a14381a94182a053a851a850a89184918384a140a1a381a081)) = box17503_13_gram1976_run0 := by decide +kernel

private def box17503_13_gram1976_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1976_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89285954354a14381a94182a053a8))).map Grid.toRows)
private def box17503_13_gram1976_run8 : Option (Grid 11) := box17503_13_gram1976_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1976_run8_eq : (box17503_13_gram1976_run0.bind (run row17503Orientation.signs 8 0x84104098905295a89285954354a14381a94182a053a8)) = box17503_13_gram1976_run8 := by decide +kernel

private def box17503_13_gram1976_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1976_run8.bind (run row17503Orientation.signs 3 0x841040989052))).map Grid.toRows)
private def box17503_13_gram1976_run16 : Option (Grid 11) := box17503_13_gram1976_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1976_run16_eq : (box17503_13_gram1976_run8.bind (run row17503Orientation.signs 3 0x841040989052)) = box17503_13_gram1976_run16 := by decide +kernel

private theorem box17503_13_gram1976_run : box17503_13_gram1975_left.bind (run row17503Orientation.signs 19 0x84104098905295a89285954354a14381a94182a053a851a850a89184918384a140a1a381a081) = box17503_13_gram1976_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x84104098905295a89285954354a14381a94182a053a851a850a89184918384a140a1a381a081 box17503_13_gram1976_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x84104098905295a89285954354a14381a94182a053a8 box17503_13_gram1976_run8_eq (box17503_13_gram1976_run16_eq))

def box17503_13_gram1976 : Tree 11 := .close 19 0x84104098905295a89285954354a14381a94182a053a851a850a89184918384a140a1a381a081
private theorem box17503_13_gram1976_checked : box17503_13_gram1976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1975_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1976_run (by decide +kernel)

private def box17503_13_gram1977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1975_right.bind (run row17503Orientation.signs 8 0x40988094906240519285605454a165714051954182a075a851a850a8a285918487a3918384a1a381a081))).map Grid.toRows)
private def box17503_13_gram1977_run0 : Option (Grid 11) := box17503_13_gram1977_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1977_run0_eq : (box17503_13_gram1975_right.bind (run row17503Orientation.signs 8 0x40988094906240519285605454a165714051954182a075a851a850a8a285918487a3918384a1a381a081)) = box17503_13_gram1977_run0 := by decide +kernel

private def box17503_13_gram1977_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1977_run0.bind (run row17503Orientation.signs 8 0x40988094906240519285605454a165714051954182a075a851a8))).map Grid.toRows)
private def box17503_13_gram1977_run8 : Option (Grid 11) := box17503_13_gram1977_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1977_run8_eq : (box17503_13_gram1977_run0.bind (run row17503Orientation.signs 8 0x40988094906240519285605454a165714051954182a075a851a8)) = box17503_13_gram1977_run8 := by decide +kernel

private def box17503_13_gram1977_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1977_run8.bind (run row17503Orientation.signs 5 0x40988094906240519285))).map Grid.toRows)
private def box17503_13_gram1977_run16 : Option (Grid 11) := box17503_13_gram1977_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1977_run16_eq : (box17503_13_gram1977_run8.bind (run row17503Orientation.signs 5 0x40988094906240519285)) = box17503_13_gram1977_run16 := by decide +kernel

private theorem box17503_13_gram1977_run : box17503_13_gram1975_right.bind (run row17503Orientation.signs 21 0x40988094906240519285605454a165714051954182a075a851a850a8a285918487a3918384a1a381a081) = box17503_13_gram1977_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x40988094906240519285605454a165714051954182a075a851a850a8a285918487a3918384a1a381a081 box17503_13_gram1977_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x40988094906240519285605454a165714051954182a075a851a8 box17503_13_gram1977_run8_eq (box17503_13_gram1977_run16_eq))

def box17503_13_gram1977 : Tree 11 := .close 21 0x40988094906240519285605454a165714051954182a075a851a850a8a285918487a3918384a1a381a081
private theorem box17503_13_gram1977_checked : box17503_13_gram1977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1975_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1977_run (by decide +kernel)

def box17503_13_gram1975 : Tree 11 := .split 16 0x93a851a454a15081a251a94151a4918354a193a851a851a4918484a1a381a941 8 10 (-20757655685272) box17503_13_gram1976 box17503_13_gram1977
private theorem box17503_13_gram1975_checked : box17503_13_gram1975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1971_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1975_run box17503_13_gram1975_left_eq box17503_13_gram1975_right_eq box17503_13_gram1976_checked box17503_13_gram1977_checked

def box17503_13_gram1971 : Tree 11 := .split 2 0x90318031 1 10 (144535717181143) box17503_13_gram1972 box17503_13_gram1975
private theorem box17503_13_gram1971_checked : box17503_13_gram1971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1970_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1971_run box17503_13_gram1971_left_eq box17503_13_gram1971_right_eq box17503_13_gram1972_checked box17503_13_gram1975_checked

private def box17503_13_gram1978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1970_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a882a554a1a251a94151a89183a381508190318031))).map Grid.toRows)
private def box17503_13_gram1978_run0 : Option (Grid 11) := box17503_13_gram1978_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1978_run0_eq : (box17503_13_gram1970_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a882a554a1a251a94151a89183a381508190318031)) = box17503_13_gram1978_run0 := by decide +kernel

private def box17503_13_gram1978_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1978_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a882a554a1))).map Grid.toRows)
private def box17503_13_gram1978_run8 : Option (Grid 11) := box17503_13_gram1978_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1978_run8_eq : (box17503_13_gram1978_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a882a554a1)) = box17503_13_gram1978_run8 := by decide +kernel

private def box17503_13_gram1978_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1978_run8.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_13_gram1978_run16 : Option (Grid 11) := box17503_13_gram1978_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1978_run16_eq : (box17503_13_gram1978_run8.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_13_gram1978_run16 := by decide +kernel

private theorem box17503_13_gram1978_run : box17503_13_gram1970_right.bind (run row17503Orientation.signs 17 0x93a8a941918393a8a941918393a882a554a1a251a94151a89183a381508190318031) = box17503_13_gram1978_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x93a8a941918393a8a941918393a882a554a1a251a94151a89183a381508190318031 box17503_13_gram1978_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x93a8a941918393a8a941918393a882a554a1 box17503_13_gram1978_run8_eq (box17503_13_gram1978_run16_eq))

private def box17503_13_gram1978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1978_run16 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1978_left : Option (Grid 11) := box17503_13_gram1978_leftRows.map Grid.ofRows
private theorem box17503_13_gram1978_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1978_run16 0 0 1 10 (144535717181143) false = box17503_13_gram1978_left := by decide +kernel

private def box17503_13_gram1978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1978_run16 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1978_right : Option (Grid 11) := box17503_13_gram1978_rightRows.map Grid.ofRows
private theorem box17503_13_gram1978_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1978_run16 0 0 1 10 (144535717181143) true = box17503_13_gram1978_right := by decide +kernel

private def box17503_13_gram1979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1978_left.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a980913093a890a8409891849052a9419541849091a89183905254a1a9419541503193a853a891a851a890a89285918384a154a140a1a381a081a9419541))).map Grid.toRows)
private def box17503_13_gram1979_run0 : Option (Grid 11) := box17503_13_gram1979_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1979_run0_eq : (box17503_13_gram1978_left.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a980913093a890a8409891849052a9419541849091a89183905254a1a9419541503193a853a891a851a890a89285918384a154a140a1a381a081a9419541)) = box17503_13_gram1979_run0 := by decide +kernel

private def box17503_13_gram1979_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1979_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a980913093a890a8409891849052a9419541849091a89183905254a1a9419541503193a853a891a851a890a89285))).map Grid.toRows)
private def box17503_13_gram1979_run8 : Option (Grid 11) := box17503_13_gram1979_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1979_run8_eq : (box17503_13_gram1979_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a980913093a890a8409891849052a9419541849091a89183905254a1a9419541503193a853a891a851a890a89285)) = box17503_13_gram1979_run8 := by decide +kernel

private def box17503_13_gram1979_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1979_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a980913093a890a8409891849052a9419541849091a89183905254a1a941))).map Grid.toRows)
private def box17503_13_gram1979_run16 : Option (Grid 11) := box17503_13_gram1979_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1979_run16_eq : (box17503_13_gram1979_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a980913093a890a8409891849052a9419541849091a89183905254a1a941)) = box17503_13_gram1979_run16 := by decide +kernel

private def box17503_13_gram1979_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1979_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a980913093a890a8409891849052))).map Grid.toRows)
private def box17503_13_gram1979_run24 : Option (Grid 11) := box17503_13_gram1979_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1979_run24_eq : (box17503_13_gram1979_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a9419541a041a980913093a890a8409891849052)) = box17503_13_gram1979_run24 := by decide +kernel

private def box17503_13_gram1979_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1979_run24.bind (run row17503Orientation.signs 5 0x905290a150a1a9419541))).map Grid.toRows)
private def box17503_13_gram1979_run32 : Option (Grid 11) := box17503_13_gram1979_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1979_run32_eq : (box17503_13_gram1979_run24.bind (run row17503Orientation.signs 5 0x905290a150a1a9419541)) = box17503_13_gram1979_run32 := by decide +kernel

private theorem box17503_13_gram1979_run : box17503_13_gram1978_left.bind (run row17503Orientation.signs 37 0x905290a150a1a9419541a041a980913093a890a8409891849052a9419541849091a89183905254a1a9419541503193a853a891a851a890a89285918384a154a140a1a381a081a9419541) = box17503_13_gram1979_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x905290a150a1a9419541a041a980913093a890a8409891849052a9419541849091a89183905254a1a9419541503193a853a891a851a890a89285918384a154a140a1a381a081a9419541 box17503_13_gram1979_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x905290a150a1a9419541a041a980913093a890a8409891849052a9419541849091a89183905254a1a9419541503193a853a891a851a890a89285 box17503_13_gram1979_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x905290a150a1a9419541a041a980913093a890a8409891849052a9419541849091a89183905254a1a941 box17503_13_gram1979_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x905290a150a1a9419541a041a980913093a890a8409891849052 box17503_13_gram1979_run24_eq (box17503_13_gram1979_run32_eq))))

def box17503_13_gram1979 : Tree 11 := .close 37 0x905290a150a1a9419541a041a980913093a890a8409891849052a9419541849091a89183905254a1a9419541503193a853a891a851a890a89285918384a154a140a1a381a081a9419541
private theorem box17503_13_gram1979_checked : box17503_13_gram1979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1978_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1979_run (by decide +kernel)

private def box17503_13_gram1980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1978_right.bind (run row17503Orientation.signs 8 0x8490905250819541503153a851a890a8928551a484a154a140a1a0819541))).map Grid.toRows)
private def box17503_13_gram1980_run0 : Option (Grid 11) := box17503_13_gram1980_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1980_run0_eq : (box17503_13_gram1978_right.bind (run row17503Orientation.signs 8 0x8490905250819541503153a851a890a8928551a484a154a140a1a0819541)) = box17503_13_gram1980_run0 := by decide +kernel

private def box17503_13_gram1980_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1980_run0.bind (run row17503Orientation.signs 7 0x8490905250819541503153a851a8))).map Grid.toRows)
private def box17503_13_gram1980_run8 : Option (Grid 11) := box17503_13_gram1980_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1980_run8_eq : (box17503_13_gram1980_run0.bind (run row17503Orientation.signs 7 0x8490905250819541503153a851a8)) = box17503_13_gram1980_run8 := by decide +kernel

private theorem box17503_13_gram1980_run : box17503_13_gram1978_right.bind (run row17503Orientation.signs 15 0x8490905250819541503153a851a890a8928551a484a154a140a1a0819541) = box17503_13_gram1980_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8490905250819541503153a851a890a8928551a484a154a140a1a0819541 box17503_13_gram1980_run0_eq (box17503_13_gram1980_run8_eq)

def box17503_13_gram1980 : Tree 11 := .close 15 0x8490905250819541503153a851a890a8928551a484a154a140a1a0819541
private theorem box17503_13_gram1980_checked : box17503_13_gram1980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1978_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1980_run (by decide +kernel)

def box17503_13_gram1978 : Tree 11 := .split 17 0x93a8a941918393a8a941918393a882a554a1a251a94151a89183a381508190318031 1 10 (144535717181143) box17503_13_gram1979 box17503_13_gram1980
private theorem box17503_13_gram1978_checked : box17503_13_gram1978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1970_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1978_run box17503_13_gram1978_left_eq box17503_13_gram1978_right_eq box17503_13_gram1979_checked box17503_13_gram1980_checked

def box17503_13_gram1970 : Tree 11 := .split 1 0x95a8 1 8 (188213684013902) box17503_13_gram1971 box17503_13_gram1978
private theorem box17503_13_gram1970_checked : box17503_13_gram1970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1969_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1970_run box17503_13_gram1970_left_eq box17503_13_gram1970_right_eq box17503_13_gram1971_checked box17503_13_gram1978_checked

private def box17503_13_gram1981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1969_right.bind (run row17503Orientation.signs 8 0x82a5918393a8a251a941918393a8a941918354a1903195a853a851a89381))).map Grid.toRows)
private def box17503_13_gram1981_run0 : Option (Grid 11) := box17503_13_gram1981_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1981_run0_eq : (box17503_13_gram1969_right.bind (run row17503Orientation.signs 8 0x82a5918393a8a251a941918393a8a941918354a1903195a853a851a89381)) = box17503_13_gram1981_run0 := by decide +kernel

private def box17503_13_gram1981_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1981_run0.bind (run row17503Orientation.signs 7 0x82a5918393a8a251a941918393a8))).map Grid.toRows)
private def box17503_13_gram1981_run8 : Option (Grid 11) := box17503_13_gram1981_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1981_run8_eq : (box17503_13_gram1981_run0.bind (run row17503Orientation.signs 7 0x82a5918393a8a251a941918393a8)) = box17503_13_gram1981_run8 := by decide +kernel

private theorem box17503_13_gram1981_run : box17503_13_gram1969_right.bind (run row17503Orientation.signs 15 0x82a5918393a8a251a941918393a8a941918354a1903195a853a851a89381) = box17503_13_gram1981_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x82a5918393a8a251a941918393a8a941918354a1903195a853a851a89381 box17503_13_gram1981_run0_eq (box17503_13_gram1981_run8_eq)

private def box17503_13_gram1981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1981_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1981_left : Option (Grid 11) := box17503_13_gram1981_leftRows.map Grid.ofRows
private theorem box17503_13_gram1981_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1981_run8 0 0 1 8 (188213684013902) false = box17503_13_gram1981_left := by decide +kernel

private def box17503_13_gram1981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1981_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1981_right : Option (Grid 11) := box17503_13_gram1981_rightRows.map Grid.ofRows
private theorem box17503_13_gram1981_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1981_run8 0 0 1 8 (188213684013902) true = box17503_13_gram1981_right := by decide +kernel

private def box17503_13_gram1982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1981_left.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a8928532546054918354a1657142514051a9419541213075a893a853a851a850a843989184325487a384a1a3814381a08150814251a9418031))).map Grid.toRows)
private def box17503_13_gram1982_run0 : Option (Grid 11) := box17503_13_gram1982_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1982_run0_eq : (box17503_13_gram1981_left.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a8928532546054918354a1657142514051a9419541213075a893a853a851a850a843989184325487a384a1a3814381a08150814251a9418031)) = box17503_13_gram1982_run0 := by decide +kernel

private def box17503_13_gram1982_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1982_run0.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a8928532546054918354a1657142514051a9419541213075a893a853a851a850a843989184325487a3))).map Grid.toRows)
private def box17503_13_gram1982_run8 : Option (Grid 11) := box17503_13_gram1982_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1982_run8_eq : (box17503_13_gram1982_run0.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a8928532546054918354a1657142514051a9419541213075a893a853a851a850a843989184325487a3)) = box17503_13_gram1982_run8 := by decide +kernel

private def box17503_13_gram1982_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1982_run8.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a8928532546054918354a1657142514051a9419541213075a8))).map Grid.toRows)
private def box17503_13_gram1982_run16 : Option (Grid 11) := box17503_13_gram1982_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1982_run16_eq : (box17503_13_gram1982_run8.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a8928532546054918354a1657142514051a9419541213075a8)) = box17503_13_gram1982_run16 := by decide +kernel

private def box17503_13_gram1982_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1982_run16.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a89285325460549183))).map Grid.toRows)
private def box17503_13_gram1982_run24 : Option (Grid 11) := box17503_13_gram1982_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1982_run24_eq : (box17503_13_gram1982_run16.bind (run row17503Orientation.signs 8 0x84104098906292519541213091a89285325460549183)) = box17503_13_gram1982_run24 := by decide +kernel

private def box17503_13_gram1982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1982_run24.bind (run row17503Orientation.signs 3 0x841040989062))).map Grid.toRows)
private def box17503_13_gram1982_run32 : Option (Grid 11) := box17503_13_gram1982_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1982_run32_eq : (box17503_13_gram1982_run24.bind (run row17503Orientation.signs 3 0x841040989062)) = box17503_13_gram1982_run32 := by decide +kernel

private theorem box17503_13_gram1982_run : box17503_13_gram1981_left.bind (run row17503Orientation.signs 35 0x84104098906292519541213091a8928532546054918354a1657142514051a9419541213075a893a853a851a850a843989184325487a384a1a3814381a08150814251a9418031) = box17503_13_gram1982_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x84104098906292519541213091a8928532546054918354a1657142514051a9419541213075a893a853a851a850a843989184325487a384a1a3814381a08150814251a9418031 box17503_13_gram1982_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x84104098906292519541213091a8928532546054918354a1657142514051a9419541213075a893a853a851a850a843989184325487a3 box17503_13_gram1982_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x84104098906292519541213091a8928532546054918354a1657142514051a9419541213075a8 box17503_13_gram1982_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x84104098906292519541213091a89285325460549183 box17503_13_gram1982_run24_eq (box17503_13_gram1982_run32_eq))))

def box17503_13_gram1982 : Tree 11 := .close 35 0x84104098906292519541213091a8928532546054918354a1657142514051a9419541213075a893a853a851a850a843989184325487a384a1a3814381a08150814251a9418031
private theorem box17503_13_gram1982_checked : box17503_13_gram1982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1981_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1982_run (by decide +kernel)

private def box17503_13_gram1983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1981_right.bind (run row17503Orientation.signs 8 0x90529251954150419580913093a891a890a84098a385905254a1538184519251a9419541215051a850a892859184918384a1a081508195418031))).map Grid.toRows)
private def box17503_13_gram1983_run0 : Option (Grid 11) := box17503_13_gram1983_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1983_run0_eq : (box17503_13_gram1981_right.bind (run row17503Orientation.signs 8 0x90529251954150419580913093a891a890a84098a385905254a1538184519251a9419541215051a850a892859184918384a1a081508195418031)) = box17503_13_gram1983_run0 := by decide +kernel

private def box17503_13_gram1983_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1983_run0.bind (run row17503Orientation.signs 8 0x90529251954150419580913093a891a890a84098a385905254a1538184519251a9419541215051a850a8))).map Grid.toRows)
private def box17503_13_gram1983_run8 : Option (Grid 11) := box17503_13_gram1983_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1983_run8_eq : (box17503_13_gram1983_run0.bind (run row17503Orientation.signs 8 0x90529251954150419580913093a891a890a84098a385905254a1538184519251a9419541215051a850a8)) = box17503_13_gram1983_run8 := by decide +kernel

private def box17503_13_gram1983_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1983_run8.bind (run row17503Orientation.signs 8 0x90529251954150419580913093a891a890a84098a385905254a1))).map Grid.toRows)
private def box17503_13_gram1983_run16 : Option (Grid 11) := box17503_13_gram1983_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1983_run16_eq : (box17503_13_gram1983_run8.bind (run row17503Orientation.signs 8 0x90529251954150419580913093a891a890a84098a385905254a1)) = box17503_13_gram1983_run16 := by decide +kernel

private def box17503_13_gram1983_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1983_run16.bind (run row17503Orientation.signs 5 0x90529251954150419580))).map Grid.toRows)
private def box17503_13_gram1983_run24 : Option (Grid 11) := box17503_13_gram1983_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1983_run24_eq : (box17503_13_gram1983_run16.bind (run row17503Orientation.signs 5 0x90529251954150419580)) = box17503_13_gram1983_run24 := by decide +kernel

private theorem box17503_13_gram1983_run : box17503_13_gram1981_right.bind (run row17503Orientation.signs 29 0x90529251954150419580913093a891a890a84098a385905254a1538184519251a9419541215051a850a892859184918384a1a081508195418031) = box17503_13_gram1983_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90529251954150419580913093a891a890a84098a385905254a1538184519251a9419541215051a850a892859184918384a1a081508195418031 box17503_13_gram1983_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90529251954150419580913093a891a890a84098a385905254a1538184519251a9419541215051a850a8 box17503_13_gram1983_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90529251954150419580913093a891a890a84098a385905254a1 box17503_13_gram1983_run16_eq (box17503_13_gram1983_run24_eq)))

def box17503_13_gram1983 : Tree 11 := .close 29 0x90529251954150419580913093a891a890a84098a385905254a1538184519251a9419541215051a850a892859184918384a1a081508195418031
private theorem box17503_13_gram1983_checked : box17503_13_gram1983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1981_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1983_run (by decide +kernel)

def box17503_13_gram1981 : Tree 11 := .split 15 0x82a5918393a8a251a941918393a8a941918354a1903195a853a851a89381 1 8 (188213684013902) box17503_13_gram1982 box17503_13_gram1983
private theorem box17503_13_gram1981_checked : box17503_13_gram1981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1969_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1981_run box17503_13_gram1981_left_eq box17503_13_gram1981_right_eq box17503_13_gram1982_checked box17503_13_gram1983_checked

def box17503_13_gram1969 : Tree 11 := .split 6 0x9183938191a451a49183a371 8 10 (-14568752610478) box17503_13_gram1970 box17503_13_gram1981
theorem box17503_13_gram1969_checked : box17503_13_gram1969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1949_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1969_run box17503_13_gram1969_left_eq box17503_13_gram1969_right_eq box17503_13_gram1970_checked box17503_13_gram1981_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
