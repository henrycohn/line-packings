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
private def box17503_11_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1280_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_11_gram1294_run0 : Option (Grid 11) := box17503_11_gram1294_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1294_run0_eq : (box17503_11_gram1280_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_11_gram1294_run0 := by decide +kernel

private theorem box17503_11_gram1294_run : box17503_11_gram1280_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_11_gram1294_run0 :=
  box17503_11_gram1294_run0_eq

private def box17503_11_gram1294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1294_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1294_left : Option (Grid 11) := box17503_11_gram1294_leftRows.map Grid.ofRows
private theorem box17503_11_gram1294_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1294_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1294_left := by decide +kernel

private def box17503_11_gram1294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1294_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1294_right : Option (Grid 11) := box17503_11_gram1294_rightRows.map Grid.ofRows
private theorem box17503_11_gram1294_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1294_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1294_right := by decide +kernel

private def box17503_11_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1294_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a04381a081a251903151a8a08384a1a38193818031))).map Grid.toRows)
private def box17503_11_gram1295_run0 : Option (Grid 11) := box17503_11_gram1295_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1295_run0_eq : (box17503_11_gram1294_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a04381a081a251903151a8a08384a1a38193818031)) = box17503_11_gram1295_run0 := by decide +kernel

private def box17503_11_gram1295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1295_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a04381a081))).map Grid.toRows)
private def box17503_11_gram1295_run8 : Option (Grid 11) := box17503_11_gram1295_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1295_run8_eq : (box17503_11_gram1295_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a04381a081)) = box17503_11_gram1295_run8 := by decide +kernel

private def box17503_11_gram1295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1295_run8.bind (run row17503Orientation.signs 6 0xa25121a0a25121a0a25121a0))).map Grid.toRows)
private def box17503_11_gram1295_run16 : Option (Grid 11) := box17503_11_gram1295_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1295_run16_eq : (box17503_11_gram1295_run8.bind (run row17503Orientation.signs 6 0xa25121a0a25121a0a25121a0)) = box17503_11_gram1295_run16 := by decide +kernel

private theorem box17503_11_gram1295_run : box17503_11_gram1294_left.bind (run row17503Orientation.signs 22 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a04381a081a251903151a8a08384a1a38193818031) = box17503_11_gram1295_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a04381a081a251903151a8a08384a1a38193818031 box17503_11_gram1295_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a04381a081 box17503_11_gram1295_run8_eq (box17503_11_gram1295_run16_eq))

private def box17503_11_gram1295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1295_run16 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1295_left : Option (Grid 11) := box17503_11_gram1295_leftRows.map Grid.ofRows
private theorem box17503_11_gram1295_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1295_run16 0 0 1 10 (118280064807941) false = box17503_11_gram1295_left := by decide +kernel

private def box17503_11_gram1295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1295_run16 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1295_right : Option (Grid 11) := box17503_11_gram1295_rightRows.map Grid.ofRows
private theorem box17503_11_gram1295_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1295_run16 0 0 1 10 (118280064807941) true = box17503_11_gram1295_right := by decide +kernel

private def box17503_11_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1295_left.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8429872969276a943954397a192a1a2517251425182a021a093a8a285a94375a154a1438182a093a853a851a850a891849084a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1296_run0 : Option (Grid 11) := box17503_11_gram1296_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1296_run0_eq : (box17503_11_gram1295_left.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8429872969276a943954397a192a1a2517251425182a021a093a8a285a94375a154a1438182a093a853a851a850a891849084a94384a140a1a381a081a25121a0)) = box17503_11_gram1296_run0 := by decide +kernel

private def box17503_11_gram1296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1296_run0.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8429872969276a943954397a192a1a2517251425182a021a093a8a285a94375a154a1438182a093a853a851a850a89184))).map Grid.toRows)
private def box17503_11_gram1296_run8 : Option (Grid 11) := box17503_11_gram1296_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1296_run8_eq : (box17503_11_gram1296_run0.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8429872969276a943954397a192a1a2517251425182a021a093a8a285a94375a154a1438182a093a853a851a850a89184)) = box17503_11_gram1296_run8 := by decide +kernel

private def box17503_11_gram1296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1296_run8.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8429872969276a943954397a192a1a2517251425182a021a093a8a285a94375a1))).map Grid.toRows)
private def box17503_11_gram1296_run16 : Option (Grid 11) := box17503_11_gram1296_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1296_run16_eq : (box17503_11_gram1296_run8.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8429872969276a943954397a192a1a2517251425182a021a093a8a285a94375a1)) = box17503_11_gram1296_run16 := by decide +kernel

private def box17503_11_gram1296_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1296_run16.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8429872969276a943954397a192a1a251))).map Grid.toRows)
private def box17503_11_gram1296_run24 : Option (Grid 11) := box17503_11_gram1296_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1296_run24_eq : (box17503_11_gram1296_run16.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8429872969276a943954397a192a1a251)) = box17503_11_gram1296_run24 := by decide +kernel

private def box17503_11_gram1296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1296_run24.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8))).map Grid.toRows)
private def box17503_11_gram1296_run32 : Option (Grid 11) := box17503_11_gram1296_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1296_run32_eq : (box17503_11_gram1296_run24.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8)) = box17503_11_gram1296_run32 := by decide +kernel

private def box17503_11_gram1296_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1296_run32.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a980918021304298409872969276829532949543917297629052))).map Grid.toRows)
private def box17503_11_gram1296_run40 : Option (Grid 11) := box17503_11_gram1296_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1296_run40_eq : (box17503_11_gram1296_run32.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a980918021304298409872969276829532949543917297629052)) = box17503_11_gram1296_run40 := by decide +kernel

private def box17503_11_gram1296_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1296_run40.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a9809180213042984098))).map Grid.toRows)
private def box17503_11_gram1296_run48 : Option (Grid 11) := box17503_11_gram1296_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1296_run48_eq : (box17503_11_gram1296_run40.bind (run row17503Orientation.signs 8 0x9052504292a190a150a1a271a251a941a041a9809180213042984098)) = box17503_11_gram1296_run48 := by decide +kernel

private def box17503_11_gram1296_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1296_run48.bind (run row17503Orientation.signs 6 0x9052504292a190a150a1a271))).map Grid.toRows)
private def box17503_11_gram1296_run56 : Option (Grid 11) := box17503_11_gram1296_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1296_run56_eq : (box17503_11_gram1296_run48.bind (run row17503Orientation.signs 6 0x9052504292a190a150a1a271)) = box17503_11_gram1296_run56 := by decide +kernel

private theorem box17503_11_gram1296_run : box17503_11_gram1295_left.bind (run row17503Orientation.signs 62 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8429872969276a943954397a192a1a2517251425182a021a093a8a285a94375a154a1438182a093a853a851a850a891849084a94384a140a1a381a081a25121a0) = box17503_11_gram1296_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8429872969276a943954397a192a1a2517251425182a021a093a8a285a94375a154a1438182a093a853a851a850a891849084a94384a140a1a381a081a25121a0 box17503_11_gram1296_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8429872969276a943954397a192a1a2517251425182a021a093a8a285a94375a154a1438182a093a853a851a850a89184 box17503_11_gram1296_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8429872969276a943954397a192a1a2517251425182a021a093a8a285a94375a1 box17503_11_gram1296_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8429872969276a943954397a192a1a251 box17503_11_gram1296_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8 box17503_11_gram1296_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x9052504292a190a150a1a271a251a941a041a980918021304298409872969276829532949543917297629052 box17503_11_gram1296_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x9052504292a190a150a1a271a251a941a041a9809180213042984098 box17503_11_gram1296_run48_eq (box17503_11_gram1296_run56_eq)))))))

def box17503_11_gram1296 : Tree 11 := .close 62 0x9052504292a190a150a1a271a251a941a041a98091802130429840987296927682953294954391729762905292a142a1a2517251502121a0321093a8429872969276a943954397a192a1a2517251425182a021a093a8a285a94375a154a1438182a093a853a851a850a891849084a94384a140a1a381a081a25121a0
private theorem box17503_11_gram1296_checked : box17503_11_gram1296.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1295_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1296_run (by decide +kernel)

private def box17503_11_gram1297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1295_right.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94395434381a25121a093a851a891a4a94387a175a184a154a1a381a081))).map Grid.toRows)
private def box17503_11_gram1297_run0 : Option (Grid 11) := box17503_11_gram1297_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1297_run0_eq : (box17503_11_gram1295_right.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94395434381a25121a093a851a891a4a94387a175a184a154a1a381a081)) = box17503_11_gram1297_run0 := by decide +kernel

private def box17503_11_gram1297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1297_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94395434381a25121a093a851a8))).map Grid.toRows)
private def box17503_11_gram1297_run8 : Option (Grid 11) := box17503_11_gram1297_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1297_run8_eq : (box17503_11_gram1297_run0.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94395434381a25121a093a851a8)) = box17503_11_gram1297_run8 := by decide +kernel

private def box17503_11_gram1297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1297_run8.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943a25121a0))).map Grid.toRows)
private def box17503_11_gram1297_run16 : Option (Grid 11) := box17503_11_gram1297_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1297_run16_eq : (box17503_11_gram1297_run8.bind (run row17503Orientation.signs 8 0xa25121a093a8a943a25121a093a8a943a25121a0)) = box17503_11_gram1297_run16 := by decide +kernel

private def box17503_11_gram1297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1297_run16.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_11_gram1297_run24 : Option (Grid 11) := box17503_11_gram1297_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1297_run24_eq : (box17503_11_gram1297_run16.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_11_gram1297_run24 := by decide +kernel

private theorem box17503_11_gram1297_run : box17503_11_gram1295_right.bind (run row17503Orientation.signs 26 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94395434381a25121a093a851a891a4a94387a175a184a154a1a381a081) = box17503_11_gram1297_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94395434381a25121a093a851a891a4a94387a175a184a154a1a381a081 box17503_11_gram1297_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94395434381a25121a093a851a8 box17503_11_gram1297_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a093a8a943a25121a093a8a943a25121a0 box17503_11_gram1297_run16_eq (box17503_11_gram1297_run24_eq)))

private def box17503_11_gram1297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1297_run24 0 0 8 10 (-80851118693625) false).map Grid.toRows)
private def box17503_11_gram1297_left : Option (Grid 11) := box17503_11_gram1297_leftRows.map Grid.ofRows
private theorem box17503_11_gram1297_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1297_run24 0 0 8 10 (-80851118693625) false = box17503_11_gram1297_left := by decide +kernel

private def box17503_11_gram1297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1297_run24 0 0 8 10 (-80851118693625) true).map Grid.toRows)
private def box17503_11_gram1297_right : Option (Grid 11) := box17503_11_gram1297_rightRows.map Grid.ofRows
private theorem box17503_11_gram1297_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1297_run24 0 0 8 10 (-80851118693625) true = box17503_11_gram1297_right := by decide +kernel

private def box17503_11_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1297_left.bind (run row17503Orientation.signs 8 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a941502191802130321097a895a893a88295a9439043905287a175a192a14381a2513251502121a095a893a853a891a851a850a887a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1298_run0 : Option (Grid 11) := box17503_11_gram1298_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1298_run0_eq : (box17503_11_gram1297_left.bind (run row17503Orientation.signs 8 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a941502191802130321097a895a893a88295a9439043905287a175a192a14381a2513251502121a095a893a853a891a851a850a887a3a94384a140a1a381a081a25121a0)) = box17503_11_gram1298_run0 := by decide +kernel

private def box17503_11_gram1298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1298_run0.bind (run row17503Orientation.signs 8 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a941502191802130321097a895a893a88295a9439043905287a175a192a14381a2513251502121a095a893a853a891a851a850a8))).map Grid.toRows)
private def box17503_11_gram1298_run8 : Option (Grid 11) := box17503_11_gram1298_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1298_run8_eq : (box17503_11_gram1298_run0.bind (run row17503Orientation.signs 8 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a941502191802130321097a895a893a88295a9439043905287a175a192a14381a2513251502121a095a893a853a891a851a850a8)) = box17503_11_gram1298_run8 := by decide +kernel

private def box17503_11_gram1298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1298_run8.bind (run row17503Orientation.signs 8 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a941502191802130321097a895a893a88295a9439043905287a175a192a14381a2513251))).map Grid.toRows)
private def box17503_11_gram1298_run16 : Option (Grid 11) := box17503_11_gram1298_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1298_run16_eq : (box17503_11_gram1298_run8.bind (run row17503Orientation.signs 8 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a941502191802130321097a895a893a88295a9439043905287a175a192a14381a2513251)) = box17503_11_gram1298_run16 := by decide +kernel

private def box17503_11_gram1298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1298_run16.bind (run row17503Orientation.signs 8 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a941502191802130321097a895a893a88295a943))).map Grid.toRows)
private def box17503_11_gram1298_run24 : Option (Grid 11) := box17503_11_gram1298_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1298_run24_eq : (box17503_11_gram1298_run16.bind (run row17503Orientation.signs 8 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a941502191802130321097a895a893a88295a943)) = box17503_11_gram1298_run24 := by decide +kernel

private def box17503_11_gram1298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1298_run24.bind (run row17503Orientation.signs 8 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a9415021))).map Grid.toRows)
private def box17503_11_gram1298_run32 : Option (Grid 11) := box17503_11_gram1298_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1298_run32_eq : (box17503_11_gram1298_run24.bind (run row17503Orientation.signs 8 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a9415021)) = box17503_11_gram1298_run32 := by decide +kernel

private def box17503_11_gram1298_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1298_run32.bind (run row17503Orientation.signs 8 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a872969276))).map Grid.toRows)
private def box17503_11_gram1298_run40 : Option (Grid 11) := box17503_11_gram1298_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1298_run40_eq : (box17503_11_gram1298_run32.bind (run row17503Orientation.signs 8 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a872969276)) = box17503_11_gram1298_run40 := by decide +kernel

private def box17503_11_gram1298_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1298_run40.bind (run row17503Orientation.signs 8 0x709297629732703292a13281a271a2517251a941))).map Grid.toRows)
private def box17503_11_gram1298_run48 : Option (Grid 11) := box17503_11_gram1298_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1298_run48_eq : (box17503_11_gram1298_run40.bind (run row17503Orientation.signs 8 0x709297629732703292a13281a271a2517251a941)) = box17503_11_gram1298_run48 := by decide +kernel

private def box17503_11_gram1298_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1298_run48.bind (run row17503Orientation.signs 2 0x70929762))).map Grid.toRows)
private def box17503_11_gram1298_run56 : Option (Grid 11) := box17503_11_gram1298_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1298_run56_eq : (box17503_11_gram1298_run48.bind (run row17503Orientation.signs 2 0x70929762)) = box17503_11_gram1298_run56 := by decide +kernel

private theorem box17503_11_gram1298_run : box17503_11_gram1297_left.bind (run row17503Orientation.signs 58 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a941502191802130321097a895a893a88295a9439043905287a175a192a14381a2513251502121a095a893a853a891a851a850a887a3a94384a140a1a381a081a25121a0) = box17503_11_gram1298_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a941502191802130321097a895a893a88295a9439043905287a175a192a14381a2513251502121a095a893a853a891a851a850a887a3a94384a140a1a381a081a25121a0 box17503_11_gram1298_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a941502191802130321097a895a893a88295a9439043905287a175a192a14381a2513251502121a095a893a853a891a851a850a8 box17503_11_gram1298_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a941502191802130321097a895a893a88295a9439043905287a175a192a14381a2513251 box17503_11_gram1298_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a941502191802130321097a895a893a88295a943 box17503_11_gram1298_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a9415021 box17503_11_gram1298_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a872969276 box17503_11_gram1298_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x709297629732703292a13281a271a2517251a941 box17503_11_gram1298_run48_eq (box17503_11_gram1298_run56_eq)))))))

def box17503_11_gram1298 : Tree 11 := .close 58 0x709297629732703292a13281a271a2517251a94191802130321082a932a993a87296927690439762905292a1a2517251a941502191802130321097a895a893a88295a9439043905287a175a192a14381a2513251502121a095a893a853a891a851a850a887a3a94384a140a1a381a081a25121a0
private theorem box17503_11_gram1298_checked : box17503_11_gram1298.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1297_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1298_run (by decide +kernel)

private def box17503_11_gram1299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1297_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29892768295a943954354a192a14381a251725182a021a097a893a853a851a887a3a94384a1a381a081))).map Grid.toRows)
private def box17503_11_gram1299_run0 : Option (Grid 11) := box17503_11_gram1299_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1299_run0_eq : (box17503_11_gram1297_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29892768295a943954354a192a14381a251725182a021a097a893a853a851a887a3a94384a1a381a081)) = box17503_11_gram1299_run0 := by decide +kernel

private def box17503_11_gram1299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1299_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29892768295a943954354a192a14381a251725182a021a097a8))).map Grid.toRows)
private def box17503_11_gram1299_run8 : Option (Grid 11) := box17503_11_gram1299_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1299_run8_eq : (box17503_11_gram1299_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29892768295a943954354a192a14381a251725182a021a097a8)) = box17503_11_gram1299_run8 := by decide +kernel

private def box17503_11_gram1299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1299_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29892768295a9439543))).map Grid.toRows)
private def box17503_11_gram1299_run16 : Option (Grid 11) := box17503_11_gram1299_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1299_run16_eq : (box17503_11_gram1299_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a29892768295a9439543)) = box17503_11_gram1299_run16 := by decide +kernel

private def box17503_11_gram1299_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1299_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_11_gram1299_run24 : Option (Grid 11) := box17503_11_gram1299_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1299_run24_eq : (box17503_11_gram1299_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_11_gram1299_run24 := by decide +kernel

private theorem box17503_11_gram1299_run : box17503_11_gram1297_right.bind (run row17503Orientation.signs 25 0x321032a921a993a8a29892768295a943954354a192a14381a251725182a021a097a893a853a851a887a3a94384a1a381a081) = box17503_11_gram1299_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a921a993a8a29892768295a943954354a192a14381a251725182a021a097a893a853a851a887a3a94384a1a381a081 box17503_11_gram1299_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a993a8a29892768295a943954354a192a14381a251725182a021a097a8 box17503_11_gram1299_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a993a8a29892768295a9439543 box17503_11_gram1299_run16_eq (box17503_11_gram1299_run24_eq)))

def box17503_11_gram1299 : Tree 11 := .close 25 0x321032a921a993a8a29892768295a943954354a192a14381a251725182a021a097a893a853a851a887a3a94384a1a381a081
private theorem box17503_11_gram1299_checked : box17503_11_gram1299.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1297_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1299_run (by decide +kernel)

def box17503_11_gram1297 : Tree 11 := .split 26 0xa25121a093a8a943a25121a093a8a943a25121a093a8a94395434381a25121a093a851a891a4a94387a175a184a154a1a381a081 8 10 (-80851118693625) box17503_11_gram1298 box17503_11_gram1299
private theorem box17503_11_gram1297_checked : box17503_11_gram1297.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1295_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1297_run box17503_11_gram1297_left_eq box17503_11_gram1297_right_eq box17503_11_gram1298_checked box17503_11_gram1299_checked

def box17503_11_gram1295 : Tree 11 := .split 22 0xa25121a0a25121a0a25121a0a25121a0a25121a0a25121a04381a081a251903151a8a08384a1a38193818031 1 10 (118280064807941) box17503_11_gram1296 box17503_11_gram1297
private theorem box17503_11_gram1295_checked : box17503_11_gram1295.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1294_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1295_run box17503_11_gram1295_left_eq box17503_11_gram1295_right_eq box17503_11_gram1296_checked box17503_11_gram1297_checked

private def box17503_11_gram1300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1294_right.bind (run row17503Orientation.signs 8 0x40319543504354a19381438153a891a851a884a140a1a38184318031))).map Grid.toRows)
private def box17503_11_gram1300_run0 : Option (Grid 11) := box17503_11_gram1300_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1300_run0_eq : (box17503_11_gram1294_right.bind (run row17503Orientation.signs 8 0x40319543504354a19381438153a891a851a884a140a1a38184318031)) = box17503_11_gram1300_run0 := by decide +kernel

private def box17503_11_gram1300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1300_run0.bind (run row17503Orientation.signs 6 0x40319543504354a193814381))).map Grid.toRows)
private def box17503_11_gram1300_run8 : Option (Grid 11) := box17503_11_gram1300_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1300_run8_eq : (box17503_11_gram1300_run0.bind (run row17503Orientation.signs 6 0x40319543504354a193814381)) = box17503_11_gram1300_run8 := by decide +kernel

private theorem box17503_11_gram1300_run : box17503_11_gram1294_right.bind (run row17503Orientation.signs 14 0x40319543504354a19381438153a891a851a884a140a1a38184318031) = box17503_11_gram1300_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x40319543504354a19381438153a891a851a884a140a1a38184318031 box17503_11_gram1300_run0_eq (box17503_11_gram1300_run8_eq)

private def box17503_11_gram1300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1300_run8 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1300_left : Option (Grid 11) := box17503_11_gram1300_leftRows.map Grid.ofRows
private theorem box17503_11_gram1300_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1300_run8 0 0 1 10 (118280064807941) false = box17503_11_gram1300_left := by decide +kernel

private def box17503_11_gram1300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1300_run8 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1300_right : Option (Grid 11) := box17503_11_gram1300_rightRows.map Grid.ofRows
private theorem box17503_11_gram1300_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1300_run8 0 0 1 10 (118280064807941) true = box17503_11_gram1300_right := by decide +kernel

private def box17503_11_gram1301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1300_left.bind (run row17503Orientation.signs 6 0x215051a850a8a081a941a041))).map Grid.toRows)
private def box17503_11_gram1301_run0 : Option (Grid 11) := box17503_11_gram1301_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1301_run0_eq : (box17503_11_gram1300_left.bind (run row17503Orientation.signs 6 0x215051a850a8a081a941a041)) = box17503_11_gram1301_run0 := by decide +kernel

private theorem box17503_11_gram1301_run : box17503_11_gram1300_left.bind (run row17503Orientation.signs 6 0x215051a850a8a081a941a041) = box17503_11_gram1301_run0 :=
  box17503_11_gram1301_run0_eq

private def box17503_11_gram1301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1301_run0 0 0 8 10 (-80851118693625) false).map Grid.toRows)
private def box17503_11_gram1301_left : Option (Grid 11) := box17503_11_gram1301_leftRows.map Grid.ofRows
private theorem box17503_11_gram1301_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1301_run0 0 0 8 10 (-80851118693625) false = box17503_11_gram1301_left := by decide +kernel

private def box17503_11_gram1301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1301_run0 0 0 8 10 (-80851118693625) true).map Grid.toRows)
private def box17503_11_gram1301_right : Option (Grid 11) := box17503_11_gram1301_rightRows.map Grid.ofRows
private theorem box17503_11_gram1301_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1301_run0 0 0 8 10 (-80851118693625) true = box17503_11_gram1301_right := by decide +kernel

private def box17503_11_gram1302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1301_left.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25121304210321032a8409882a58295905292a1a2515021213032104251325121304351325121a0321095a893a8a251a94121a053a891a851a850a884a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1302_run0 : Option (Grid 11) := box17503_11_gram1302_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1302_run0_eq : (box17503_11_gram1301_left.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25121304210321032a8409882a58295905292a1a2515021213032104251325121304351325121a0321095a893a8a251a94121a053a891a851a850a884a1a381a081a251)) = box17503_11_gram1302_run0 := by decide +kernel

private def box17503_11_gram1302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1302_run0.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25121304210321032a8409882a58295905292a1a2515021213032104251325121304351325121a0321095a893a8a251a94121a0))).map Grid.toRows)
private def box17503_11_gram1302_run8 : Option (Grid 11) := box17503_11_gram1302_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1302_run8_eq : (box17503_11_gram1302_run0.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25121304210321032a8409882a58295905292a1a2515021213032104251325121304351325121a0321095a893a8a251a94121a0)) = box17503_11_gram1302_run8 := by decide +kernel

private def box17503_11_gram1302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1302_run8.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25121304210321032a8409882a58295905292a1a2515021213032104251325121304351))).map Grid.toRows)
private def box17503_11_gram1302_run16 : Option (Grid 11) := box17503_11_gram1302_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1302_run16_eq : (box17503_11_gram1302_run8.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25121304210321032a8409882a58295905292a1a2515021213032104251325121304351)) = box17503_11_gram1302_run16 := by decide +kernel

private def box17503_11_gram1302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1302_run16.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25121304210321032a8409882a58295905292a1))).map Grid.toRows)
private def box17503_11_gram1302_run24 : Option (Grid 11) := box17503_11_gram1302_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1302_run24_eq : (box17503_11_gram1302_run16.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a25121304210321032a8409882a58295905292a1)) = box17503_11_gram1302_run24 := by decide +kernel

private def box17503_11_gram1302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1302_run24.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a2512130))).map Grid.toRows)
private def box17503_11_gram1302_run32 : Option (Grid 11) := box17503_11_gram1302_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1302_run32_eq : (box17503_11_gram1302_run24.bind (run row17503Orientation.signs 8 0x321032a821a48294429392a142a1a2512130)) = box17503_11_gram1302_run32 := by decide +kernel

private def box17503_11_gram1302_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1302_run32.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_11_gram1302_run40 : Option (Grid 11) := box17503_11_gram1302_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1302_run40_eq : (box17503_11_gram1302_run32.bind (run row17503Orientation.signs 1 0x3210)) = box17503_11_gram1302_run40 := by decide +kernel

private theorem box17503_11_gram1302_run : box17503_11_gram1301_left.bind (run row17503Orientation.signs 41 0x321032a821a48294429392a142a1a25121304210321032a8409882a58295905292a1a2515021213032104251325121304351325121a0321095a893a8a251a94121a053a891a851a850a884a1a381a081a251) = box17503_11_gram1302_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x321032a821a48294429392a142a1a25121304210321032a8409882a58295905292a1a2515021213032104251325121304351325121a0321095a893a8a251a94121a053a891a851a850a884a1a381a081a251 box17503_11_gram1302_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x321032a821a48294429392a142a1a25121304210321032a8409882a58295905292a1a2515021213032104251325121304351325121a0321095a893a8a251a94121a0 box17503_11_gram1302_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a821a48294429392a142a1a25121304210321032a8409882a58295905292a1a2515021213032104251325121304351 box17503_11_gram1302_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a821a48294429392a142a1a25121304210321032a8409882a58295905292a1 box17503_11_gram1302_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a821a48294429392a142a1a2512130 box17503_11_gram1302_run32_eq (box17503_11_gram1302_run40_eq)))))

def box17503_11_gram1302 : Tree 11 := .close 41 0x321032a821a48294429392a142a1a25121304210321032a8409882a58295905292a1a2515021213032104251325121304351325121a0321095a893a8a251a94121a053a891a851a850a884a1a381a081a251
private theorem box17503_11_gram1302_checked : box17503_11_gram1302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1301_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1302_run (by decide +kernel)

private def box17503_11_gram1303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1301_right.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a943325121303210829532512130321095a893a8325121a0a285a9434351a25121a093a88295a94354a192a14381a25121a095a893a853a891a851a850a884a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1303_run0 : Option (Grid 11) := box17503_11_gram1303_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1303_run0_eq : (box17503_11_gram1301_right.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a943325121303210829532512130321095a893a8325121a0a285a9434351a25121a093a88295a94354a192a14381a25121a095a893a853a891a851a850a884a1a381a081a251)) = box17503_11_gram1303_run0 := by decide +kernel

private def box17503_11_gram1303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1303_run0.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a943325121303210829532512130321095a893a8325121a0a285a9434351a25121a093a88295a94354a192a14381a25121a095a893a8))).map Grid.toRows)
private def box17503_11_gram1303_run8 : Option (Grid 11) := box17503_11_gram1303_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1303_run8_eq : (box17503_11_gram1303_run0.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a943325121303210829532512130321095a893a8325121a0a285a9434351a25121a093a88295a94354a192a14381a25121a095a893a8)) = box17503_11_gram1303_run8 := by decide +kernel

private def box17503_11_gram1303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1303_run8.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a943325121303210829532512130321095a893a8325121a0a285a9434351a25121a093a88295))).map Grid.toRows)
private def box17503_11_gram1303_run16 : Option (Grid 11) := box17503_11_gram1303_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1303_run16_eq : (box17503_11_gram1303_run8.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a943325121303210829532512130321095a893a8325121a0a285a9434351a25121a093a88295)) = box17503_11_gram1303_run16 := by decide +kernel

private def box17503_11_gram1303_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1303_run16.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a943325121303210829532512130321095a893a83251))).map Grid.toRows)
private def box17503_11_gram1303_run24 : Option (Grid 11) := box17503_11_gram1303_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1303_run24_eq : (box17503_11_gram1303_run16.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a943325121303210829532512130321095a893a83251)) = box17503_11_gram1303_run24 := by decide +kernel

private def box17503_11_gram1303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1303_run24.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a94332512130))).map Grid.toRows)
private def box17503_11_gram1303_run32 : Option (Grid 11) := box17503_11_gram1303_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1303_run32_eq : (box17503_11_gram1303_run24.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a94332512130)) = box17503_11_gram1303_run32 := by decide +kernel

private def box17503_11_gram1303_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1303_run32.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a2513251))).map Grid.toRows)
private def box17503_11_gram1303_run40 : Option (Grid 11) := box17503_11_gram1303_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1303_run40_eq : (box17503_11_gram1303_run32.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a2513251)) = box17503_11_gram1303_run40 := by decide +kernel

private def box17503_11_gram1303_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1303_run40.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251))).map Grid.toRows)
private def box17503_11_gram1303_run48 : Option (Grid 11) := box17503_11_gram1303_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1303_run48_eq : (box17503_11_gram1303_run40.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251)) = box17503_11_gram1303_run48 := by decide +kernel

private def box17503_11_gram1303_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1303_run48.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1))).map Grid.toRows)
private def box17503_11_gram1303_run56 : Option (Grid 11) := box17503_11_gram1303_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1303_run56_eq : (box17503_11_gram1303_run48.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1)) = box17503_11_gram1303_run56 := by decide +kernel

private def box17503_11_gram1303_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1303_run56.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a2512130))).map Grid.toRows)
private def box17503_11_gram1303_run64 : Option (Grid 11) := box17503_11_gram1303_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1303_run64_eq : (box17503_11_gram1303_run56.bind (run row17503Orientation.signs 8 0x321021a432544293924342a1a2512130)) = box17503_11_gram1303_run64 := by decide +kernel

private theorem box17503_11_gram1303_run : box17503_11_gram1301_right.bind (run row17503Orientation.signs 72 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a943325121303210829532512130321095a893a8325121a0a285a9434351a25121a093a88295a94354a192a14381a25121a095a893a853a891a851a850a884a1a381a081a251) = box17503_11_gram1303_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a943325121303210829532512130321095a893a8325121a0a285a9434351a25121a093a88295a94354a192a14381a25121a095a893a853a891a851a850a884a1a381a081a251 box17503_11_gram1303_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a943325121303210829532512130321095a893a8325121a0a285a9434351a25121a093a88295a94354a192a14381a25121a095a893a8 box17503_11_gram1303_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a943325121303210829532512130321095a893a8325121a0a285a9434351a25121a093a88295 box17503_11_gram1303_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a943325121303210829532512130321095a893a83251 box17503_11_gram1303_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a94332512130 box17503_11_gram1303_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a2513251 box17503_11_gram1303_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251 box17503_11_gram1303_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1 box17503_11_gram1303_run56_eq (box17503_11_gram1303_run64_eq))))))))

def box17503_11_gram1303 : Tree 11 := .close 72 0x321021a432544293924342a1a25121304210321093a853a84098a943905292a1a2514251325150212130a31032103251a041213032104098905292a1a251325150212130321095a8a285a943325121303210829532512130321095a893a8325121a0a285a9434351a25121a093a88295a94354a192a14381a25121a095a893a853a891a851a850a884a1a381a081a251
private theorem box17503_11_gram1303_checked : box17503_11_gram1303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1301_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1303_run (by decide +kernel)

def box17503_11_gram1301 : Tree 11 := .split 6 0x215051a850a8a081a941a041 8 10 (-80851118693625) box17503_11_gram1302 box17503_11_gram1303
private theorem box17503_11_gram1301_checked : box17503_11_gram1301.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1300_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1301_run box17503_11_gram1301_left_eq box17503_11_gram1301_right_eq box17503_11_gram1302_checked box17503_11_gram1303_checked

private def box17503_11_gram1304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1300_right.bind (run row17503Orientation.signs 8 0xa251215050a8a041403154a14381a94191a851a891a451a484a1a081))).map Grid.toRows)
private def box17503_11_gram1304_run0 : Option (Grid 11) := box17503_11_gram1304_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1304_run0_eq : (box17503_11_gram1300_right.bind (run row17503Orientation.signs 8 0xa251215050a8a041403154a14381a94191a851a891a451a484a1a081)) = box17503_11_gram1304_run0 := by decide +kernel

private def box17503_11_gram1304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1304_run0.bind (run row17503Orientation.signs 6 0xa251215050a8a041403154a1))).map Grid.toRows)
private def box17503_11_gram1304_run8 : Option (Grid 11) := box17503_11_gram1304_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1304_run8_eq : (box17503_11_gram1304_run0.bind (run row17503Orientation.signs 6 0xa251215050a8a041403154a1)) = box17503_11_gram1304_run8 := by decide +kernel

private theorem box17503_11_gram1304_run : box17503_11_gram1300_right.bind (run row17503Orientation.signs 14 0xa251215050a8a041403154a14381a94191a851a891a451a484a1a081) = box17503_11_gram1304_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa251215050a8a041403154a14381a94191a851a891a451a484a1a081 box17503_11_gram1304_run0_eq (box17503_11_gram1304_run8_eq)

private def box17503_11_gram1304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1304_run8 0 0 8 10 (-80851118693625) false).map Grid.toRows)
private def box17503_11_gram1304_left : Option (Grid 11) := box17503_11_gram1304_leftRows.map Grid.ofRows
private theorem box17503_11_gram1304_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1304_run8 0 0 8 10 (-80851118693625) false = box17503_11_gram1304_left := by decide +kernel

private def box17503_11_gram1304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1304_run8 0 0 8 10 (-80851118693625) true).map Grid.toRows)
private def box17503_11_gram1304_right : Option (Grid 11) := box17503_11_gram1304_rightRows.map Grid.ofRows
private theorem box17503_11_gram1304_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1304_run8 0 0 8 10 (-80851118693625) true = box17503_11_gram1304_right := by decide +kernel

private def box17503_11_gram1305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1304_left.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251403121a0321065988295a28561944351a251a0414031215064a995a893a88295504375a154a192a14351a251a941215095a853a891a851a850a840a1a381a081))).map Grid.toRows)
private def box17503_11_gram1305_run0 : Option (Grid 11) := box17503_11_gram1305_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1305_run0_eq : (box17503_11_gram1304_left.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251403121a0321065988295a28561944351a251a0414031215064a995a893a88295504375a154a192a14351a251a941215095a853a891a851a850a840a1a381a081)) = box17503_11_gram1305_run0 := by decide +kernel

private def box17503_11_gram1305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1305_run0.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251403121a0321065988295a28561944351a251a0414031215064a995a893a88295504375a154a192a14351a251a9412150))).map Grid.toRows)
private def box17503_11_gram1305_run8 : Option (Grid 11) := box17503_11_gram1305_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1305_run8_eq : (box17503_11_gram1305_run0.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251403121a0321065988295a28561944351a251a0414031215064a995a893a88295504375a154a192a14351a251a9412150)) = box17503_11_gram1305_run8 := by decide +kernel

private def box17503_11_gram1305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1305_run8.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251403121a0321065988295a28561944351a251a0414031215064a995a893a88295))).map Grid.toRows)
private def box17503_11_gram1305_run16 : Option (Grid 11) := box17503_11_gram1305_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1305_run16_eq : (box17503_11_gram1305_run8.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251403121a0321065988295a28561944351a251a0414031215064a995a893a88295)) = box17503_11_gram1305_run16 := by decide +kernel

private def box17503_11_gram1305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1305_run16.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251403121a0321065988295a28561944351))).map Grid.toRows)
private def box17503_11_gram1305_run24 : Option (Grid 11) := box17503_11_gram1305_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1305_run24_eq : (box17503_11_gram1305_run16.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251403121a0321065988295a28561944351)) = box17503_11_gram1305_run24 := by decide +kernel

private def box17503_11_gram1305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1305_run24.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251))).map Grid.toRows)
private def box17503_11_gram1305_run32 : Option (Grid 11) := box17503_11_gram1305_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1305_run32_eq : (box17503_11_gram1305_run24.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251)) = box17503_11_gram1305_run32 := by decide +kernel

private def box17503_11_gram1305_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1305_run32.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251))).map Grid.toRows)
private def box17503_11_gram1305_run40 : Option (Grid 11) := box17503_11_gram1305_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1305_run40_eq : (box17503_11_gram1305_run32.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251)) = box17503_11_gram1305_run40 := by decide +kernel

private def box17503_11_gram1305_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1305_run40.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130))).map Grid.toRows)
private def box17503_11_gram1305_run48 : Option (Grid 11) := box17503_11_gram1305_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1305_run48_eq : (box17503_11_gram1305_run40.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130)) = box17503_11_gram1305_run48 := by decide +kernel

private def box17503_11_gram1305_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1305_run48.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251))).map Grid.toRows)
private def box17503_11_gram1305_run56 : Option (Grid 11) := box17503_11_gram1305_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1305_run56_eq : (box17503_11_gram1305_run48.bind (run row17503Orientation.signs 8 0x2176619464929172976292a142a172616451a2517251)) = box17503_11_gram1305_run56 := by decide +kernel

private def box17503_11_gram1305_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1305_run56.bind (run row17503Orientation.signs 3 0x217661946492))).map Grid.toRows)
private def box17503_11_gram1305_run64 : Option (Grid 11) := box17503_11_gram1305_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1305_run64_eq : (box17503_11_gram1305_run56.bind (run row17503Orientation.signs 3 0x217661946492)) = box17503_11_gram1305_run64 := by decide +kernel

private theorem box17503_11_gram1305_run : box17503_11_gram1304_left.bind (run row17503Orientation.signs 67 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251403121a0321065988295a28561944351a251a0414031215064a995a893a88295504375a154a192a14351a251a941215095a853a891a851a850a840a1a381a081) = box17503_11_gram1305_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251403121a0321065988295a28561944351a251a0414031215064a995a893a88295504375a154a192a14351a251a941215095a853a891a851a850a840a1a381a081 box17503_11_gram1305_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251403121a0321065988295a28561944351a251a0414031215064a995a893a88295504375a154a192a14351a251a9412150 box17503_11_gram1305_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251403121a0321065988295a28561944351a251a0414031215064a995a893a88295 box17503_11_gram1305_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251403121a0321065988295a28561944351 box17503_11_gram1305_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251 box17503_11_gram1305_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251 box17503_11_gram1305_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130 box17503_11_gram1305_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x2176619464929172976292a142a172616451a2517251 box17503_11_gram1305_run56_eq (box17503_11_gram1305_run64_eq))))))))

def box17503_11_gram1305 : Tree 11 := .close 67 0x2176619464929172976292a142a172616451a2517251652121306120321032a8a25182312130321032a8429682a58295605292a1a251502121303295a285504392a1a2514251403121a0321065988295a28561944351a251a0414031215064a995a893a88295504375a154a192a14351a251a941215095a853a891a851a850a840a1a381a081
private theorem box17503_11_gram1305_checked : box17503_11_gram1305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1304_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1305_run (by decide +kernel)

private def box17503_11_gram1306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1304_right.bind (run row17503Orientation.signs 8 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a882a58295a943a2512130321095a893a832a882a58295a285a94392a14351a25121a095a893a88295a94354a192a14351a25121a095a893a853a851a8a381a081))).map Grid.toRows)
private def box17503_11_gram1306_run0 : Option (Grid 11) := box17503_11_gram1306_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1306_run0_eq : (box17503_11_gram1304_right.bind (run row17503Orientation.signs 8 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a882a58295a943a2512130321095a893a832a882a58295a285a94392a14351a25121a095a893a88295a94354a192a14351a25121a095a893a853a851a8a381a081)) = box17503_11_gram1306_run0 := by decide +kernel

private def box17503_11_gram1306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1306_run0.bind (run row17503Orientation.signs 8 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a882a58295a943a2512130321095a893a832a882a58295a285a94392a14351a25121a095a893a88295a94354a192a14351))).map Grid.toRows)
private def box17503_11_gram1306_run8 : Option (Grid 11) := box17503_11_gram1306_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1306_run8_eq : (box17503_11_gram1306_run0.bind (run row17503Orientation.signs 8 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a882a58295a943a2512130321095a893a832a882a58295a285a94392a14351a25121a095a893a88295a94354a192a14351)) = box17503_11_gram1306_run8 := by decide +kernel

private def box17503_11_gram1306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1306_run8.bind (run row17503Orientation.signs 8 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a882a58295a943a2512130321095a893a832a882a58295a285a94392a14351a251))).map Grid.toRows)
private def box17503_11_gram1306_run16 : Option (Grid 11) := box17503_11_gram1306_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1306_run16_eq : (box17503_11_gram1306_run8.bind (run row17503Orientation.signs 8 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a882a58295a943a2512130321095a893a832a882a58295a285a94392a14351a251)) = box17503_11_gram1306_run16 := by decide +kernel

private def box17503_11_gram1306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1306_run16.bind (run row17503Orientation.signs 8 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a882a58295a943a2512130321095a893a8))).map Grid.toRows)
private def box17503_11_gram1306_run24 : Option (Grid 11) := box17503_11_gram1306_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1306_run24_eq : (box17503_11_gram1306_run16.bind (run row17503Orientation.signs 8 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a882a58295a943a2512130321095a893a8)) = box17503_11_gram1306_run24 := by decide +kernel

private def box17503_11_gram1306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1306_run24.bind (run row17503Orientation.signs 8 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a8))).map Grid.toRows)
private def box17503_11_gram1306_run32 : Option (Grid 11) := box17503_11_gram1306_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1306_run32_eq : (box17503_11_gram1306_run24.bind (run row17503Orientation.signs 8 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a8)) = box17503_11_gram1306_run32 := by decide +kernel

private def box17503_11_gram1306_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1306_run32.bind (run row17503Orientation.signs 6 0x21a4429392a142a1a2512130))).map Grid.toRows)
private def box17503_11_gram1306_run40 : Option (Grid 11) := box17503_11_gram1306_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1306_run40_eq : (box17503_11_gram1306_run32.bind (run row17503Orientation.signs 6 0x21a4429392a142a1a2512130)) = box17503_11_gram1306_run40 := by decide +kernel

private theorem box17503_11_gram1306_run : box17503_11_gram1304_right.bind (run row17503Orientation.signs 46 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a882a58295a943a2512130321095a893a832a882a58295a285a94392a14351a25121a095a893a88295a94354a192a14351a25121a095a893a853a851a8a381a081) = box17503_11_gram1306_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a882a58295a943a2512130321095a893a832a882a58295a285a94392a14351a25121a095a893a88295a94354a192a14351a25121a095a893a853a851a8a381a081 box17503_11_gram1306_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a882a58295a943a2512130321095a893a832a882a58295a285a94392a14351a25121a095a893a88295a94354a192a14351 box17503_11_gram1306_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a882a58295a943a2512130321095a893a832a882a58295a285a94392a14351a251 box17503_11_gram1306_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a882a58295a943a2512130321095a893a8 box17503_11_gram1306_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a8 box17503_11_gram1306_run32_eq (box17503_11_gram1306_run40_eq)))))

def box17503_11_gram1306 : Tree 11 := .close 46 0x21a4429392a142a1a2512130321093a832a882a5a2512130321032a882a58295a943a2512130321095a893a832a882a58295a285a94392a14351a25121a095a893a88295a94354a192a14351a25121a095a893a853a851a8a381a081
private theorem box17503_11_gram1306_checked : box17503_11_gram1306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1304_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1306_run (by decide +kernel)

def box17503_11_gram1304 : Tree 11 := .split 14 0xa251215050a8a041403154a14381a94191a851a891a451a484a1a081 8 10 (-80851118693625) box17503_11_gram1305 box17503_11_gram1306
private theorem box17503_11_gram1304_checked : box17503_11_gram1304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1300_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1304_run box17503_11_gram1304_left_eq box17503_11_gram1304_right_eq box17503_11_gram1305_checked box17503_11_gram1306_checked

def box17503_11_gram1300 : Tree 11 := .split 14 0x40319543504354a19381438153a891a851a884a140a1a38184318031 1 10 (118280064807941) box17503_11_gram1301 box17503_11_gram1304
private theorem box17503_11_gram1300_checked : box17503_11_gram1300.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1294_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1300_run box17503_11_gram1300_left_eq box17503_11_gram1300_right_eq box17503_11_gram1301_checked box17503_11_gram1304_checked

def box17503_11_gram1294 : Tree 11 := .split 2 0xa94191a8 1 8 (187267179800668) box17503_11_gram1295 box17503_11_gram1300
theorem box17503_11_gram1294_checked : box17503_11_gram1294.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1280_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1294_run box17503_11_gram1294_left_eq box17503_11_gram1294_right_eq box17503_11_gram1295_checked box17503_11_gram1300_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
