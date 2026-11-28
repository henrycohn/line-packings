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
private def box17503_13_gram1660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1630_right.bind (run row17503Orientation.signs 7 0x54a1519891a891a451a484a1a371))).map Grid.toRows)
private def box17503_13_gram1660_run0 : Option (Grid 11) := box17503_13_gram1660_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1660_run0_eq : (box17503_13_gram1630_right.bind (run row17503Orientation.signs 7 0x54a1519891a891a451a484a1a371)) = box17503_13_gram1660_run0 := by decide +kernel

private theorem box17503_13_gram1660_run : box17503_13_gram1630_right.bind (run row17503Orientation.signs 7 0x54a1519891a891a451a484a1a371) = box17503_13_gram1660_run0 :=
  box17503_13_gram1660_run0_eq

private def box17503_13_gram1660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1660_run0 0 0 8 10 (-64079977208828) false).map Grid.toRows)
private def box17503_13_gram1660_left : Option (Grid 11) := box17503_13_gram1660_leftRows.map Grid.ofRows
private theorem box17503_13_gram1660_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1660_run0 0 0 8 10 (-64079977208828) false = box17503_13_gram1660_left := by decide +kernel

private def box17503_13_gram1660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1660_run0 0 0 8 10 (-64079977208828) true).map Grid.toRows)
private def box17503_13_gram1660_right : Option (Grid 11) := box17503_13_gram1660_rightRows.map Grid.ofRows
private theorem box17503_13_gram1660_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1660_run0 0 0 8 10 (-64079977208828) true = box17503_13_gram1660_right := by decide +kernel

private def box17503_13_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1660_left.bind (run row17503Orientation.signs 6 0x95419031503153a891a851a8))).map Grid.toRows)
private def box17503_13_gram1661_run0 : Option (Grid 11) := box17503_13_gram1661_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1661_run0_eq : (box17503_13_gram1660_left.bind (run row17503Orientation.signs 6 0x95419031503153a891a851a8)) = box17503_13_gram1661_run0 := by decide +kernel

private theorem box17503_13_gram1661_run : box17503_13_gram1660_left.bind (run row17503Orientation.signs 6 0x95419031503153a891a851a8) = box17503_13_gram1661_run0 :=
  box17503_13_gram1661_run0_eq

private def box17503_13_gram1661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1661_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1661_left : Option (Grid 11) := box17503_13_gram1661_leftRows.map Grid.ofRows
private theorem box17503_13_gram1661_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1661_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1661_left := by decide +kernel

private def box17503_13_gram1661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1661_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1661_right : Option (Grid 11) := box17503_13_gram1661_rightRows.map Grid.ofRows
private theorem box17503_13_gram1661_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1661_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1661_right := by decide +kernel

private def box17503_13_gram1662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1661_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_13_gram1662_run0 : Option (Grid 11) := box17503_13_gram1662_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1662_run0_eq : (box17503_13_gram1661_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_13_gram1662_run0 := by decide +kernel

private theorem box17503_13_gram1662_run : box17503_13_gram1661_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_13_gram1662_run0 :=
  box17503_13_gram1662_run0_eq

private def box17503_13_gram1662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1662_run0 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1662_left : Option (Grid 11) := box17503_13_gram1662_leftRows.map Grid.ofRows
private theorem box17503_13_gram1662_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1662_run0 0 0 1 10 (144535717181143) false = box17503_13_gram1662_left := by decide +kernel

private def box17503_13_gram1662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1662_run0 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1662_right : Option (Grid 11) := box17503_13_gram1662_rightRows.map Grid.ofRows
private theorem box17503_13_gram1662_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1662_run0 0 0 1 10 (144535717181143) true = box17503_13_gram1662_right := by decide +kernel

private def box17503_13_gram1663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1662_left.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a28595a88295a94392a195a893a8a9434381a251215093a851a850a884a154a1a381a081a941a031))).map Grid.toRows)
private def box17503_13_gram1663_run0 : Option (Grid 11) := box17503_13_gram1663_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1663_run0_eq : (box17503_13_gram1662_left.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a28595a88295a94392a195a893a8a9434381a251215093a851a850a884a154a1a381a081a941a031)) = box17503_13_gram1663_run0 := by decide +kernel

private def box17503_13_gram1663_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1663_run0.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a28595a88295a94392a195a893a8a9434381a251215093a8))).map Grid.toRows)
private def box17503_13_gram1663_run8 : Option (Grid 11) := box17503_13_gram1663_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1663_run8_eq : (box17503_13_gram1663_run0.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a28595a88295a94392a195a893a8a9434381a251215093a8)) = box17503_13_gram1663_run8 := by decide +kernel

private def box17503_13_gram1663_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1663_run8.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a28595a88295a943))).map Grid.toRows)
private def box17503_13_gram1663_run16 : Option (Grid 11) := box17503_13_gram1663_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1663_run16_eq : (box17503_13_gram1663_run8.bind (run row17503Orientation.signs 8 0x829592a1a285829592a1a28595a88295a943)) = box17503_13_gram1663_run16 := by decide +kernel

private def box17503_13_gram1663_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1663_run16.bind (run row17503Orientation.signs 1 0x8295))).map Grid.toRows)
private def box17503_13_gram1663_run24 : Option (Grid 11) := box17503_13_gram1663_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1663_run24_eq : (box17503_13_gram1663_run16.bind (run row17503Orientation.signs 1 0x8295)) = box17503_13_gram1663_run24 := by decide +kernel

private theorem box17503_13_gram1663_run : box17503_13_gram1662_left.bind (run row17503Orientation.signs 25 0x829592a1a285829592a1a28595a88295a94392a195a893a8a9434381a251215093a851a850a884a154a1a381a081a941a031) = box17503_13_gram1663_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x829592a1a285829592a1a28595a88295a94392a195a893a8a9434381a251215093a851a850a884a154a1a381a081a941a031 box17503_13_gram1663_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x829592a1a285829592a1a28595a88295a94392a195a893a8a9434381a251215093a8 box17503_13_gram1663_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x829592a1a285829592a1a28595a88295a943 box17503_13_gram1663_run16_eq (box17503_13_gram1663_run24_eq)))

private def box17503_13_gram1663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1663_run24 0 0 8 10 (-70268880283622) false).map Grid.toRows)
private def box17503_13_gram1663_left : Option (Grid 11) := box17503_13_gram1663_leftRows.map Grid.ofRows
private theorem box17503_13_gram1663_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1663_run24 0 0 8 10 (-70268880283622) false = box17503_13_gram1663_left := by decide +kernel

private def box17503_13_gram1663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1663_run24 0 0 8 10 (-70268880283622) true).map Grid.toRows)
private def box17503_13_gram1663_right : Option (Grid 11) := box17503_13_gram1663_rightRows.map Grid.ofRows
private theorem box17503_13_gram1663_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1663_run24 0 0 8 10 (-70268880283622) true = box17503_13_gram1663_right := by decide +kernel

private def box17503_13_gram1664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1663_left.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351a251425150212130321064a997a895a832a8659886a78295a285a943504354a192a14351a251215095a893a853a891a851a850a8a94387a184a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1664_run0 : Option (Grid 11) := box17503_13_gram1664_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1664_run0_eq : (box17503_13_gram1663_left.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351a251425150212130321064a997a895a832a8659886a78295a285a943504354a192a14351a251215095a893a853a891a851a850a8a94387a184a140a1a381a081)) = box17503_13_gram1664_run0 := by decide +kernel

private def box17503_13_gram1664_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1664_run0.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351a251425150212130321064a997a895a832a8659886a78295a285a943504354a192a14351a251215095a893a853a891a8))).map Grid.toRows)
private def box17503_13_gram1664_run8 : Option (Grid 11) := box17503_13_gram1664_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1664_run8_eq : (box17503_13_gram1664_run0.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351a251425150212130321064a997a895a832a8659886a78295a285a943504354a192a14351a251215095a893a853a891a8)) = box17503_13_gram1664_run8 := by decide +kernel

private def box17503_13_gram1664_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1664_run8.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351a251425150212130321064a997a895a832a8659886a78295a285a943504354a1))).map Grid.toRows)
private def box17503_13_gram1664_run16 : Option (Grid 11) := box17503_13_gram1664_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1664_run16_eq : (box17503_13_gram1664_run8.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351a251425150212130321064a997a895a832a8659886a78295a285a943504354a1)) = box17503_13_gram1664_run16 := by decide +kernel

private def box17503_13_gram1664_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1664_run16.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351a251425150212130321064a997a895a8))).map Grid.toRows)
private def box17503_13_gram1664_run24 : Option (Grid 11) := box17503_13_gram1664_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1664_run24_eq : (box17503_13_gram1664_run16.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351a251425150212130321064a997a895a8)) = box17503_13_gram1664_run24 := by decide +kernel

private def box17503_13_gram1664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1664_run24.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351))).map Grid.toRows)
private def box17503_13_gram1664_run32 : Option (Grid 11) := box17503_13_gram1664_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1664_run32_eq : (box17503_13_gram1664_run24.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351)) = box17503_13_gram1664_run32 := by decide +kernel

private def box17503_13_gram1664_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1664_run32.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a5))).map Grid.toRows)
private def box17503_13_gram1664_run40 : Option (Grid 11) := box17503_13_gram1664_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1664_run40_eq : (box17503_13_gram1664_run32.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a5)) = box17503_13_gram1664_run40 := by decide +kernel

private def box17503_13_gram1664_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1664_run40.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120))).map Grid.toRows)
private def box17503_13_gram1664_run48 : Option (Grid 11) := box17503_13_gram1664_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1664_run48_eq : (box17503_13_gram1664_run40.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120)) = box17503_13_gram1664_run48 := by decide +kernel

private def box17503_13_gram1664_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1664_run48.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a1))).map Grid.toRows)
private def box17503_13_gram1664_run56 : Option (Grid 11) := box17503_13_gram1664_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1664_run56_eq : (box17503_13_gram1664_run48.bind (run row17503Orientation.signs 8 0x80648692649260926082865264529052605292a1)) = box17503_13_gram1664_run56 := by decide +kernel

private def box17503_13_gram1664_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1664_run56.bind (run row17503Orientation.signs 2 0x80648692))).map Grid.toRows)
private def box17503_13_gram1664_run64 : Option (Grid 11) := box17503_13_gram1664_run64Rows.map Grid.ofRows
private theorem box17503_13_gram1664_run64_eq : (box17503_13_gram1664_run56.bind (run row17503Orientation.signs 2 0x80648692)) = box17503_13_gram1664_run64 := by decide +kernel

private theorem box17503_13_gram1664_run : box17503_13_gram1663_left.bind (run row17503Orientation.signs 66 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351a251425150212130321064a997a895a832a8659886a78295a285a943504354a192a14351a251215095a893a853a891a851a850a8a94387a184a140a1a381a081) = box17503_13_gram1664_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351a251425150212130321064a997a895a832a8659886a78295a285a943504354a192a14351a251215095a893a853a891a851a850a8a94387a184a140a1a381a081 box17503_13_gram1664_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351a251425150212130321064a997a895a832a8659886a78295a285a943504354a192a14351a251215095a893a853a891a8 box17503_13_gram1664_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351a251425150212130321064a997a895a832a8659886a78295a285a943504354a1 box17503_13_gram1664_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351a251425150212130321064a997a895a8 box17503_13_gram1664_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351 box17503_13_gram1664_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a5 box17503_13_gram1664_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120 box17503_13_gram1664_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x80648692649260926082865264529052605292a1 box17503_13_gram1664_run56_eq (box17503_13_gram1664_run64_eq))))))))

def box17503_13_gram1664 : Tree 11 := .close 66 0x80648692649260926082865264529052605292a142a19081a25182316521502121306120321032a86598509886a7a697429682a58295a2856194a9439052605292a14351a251425150212130321064a997a895a832a8659886a78295a285a943504354a192a14351a251215095a893a853a891a851a850a8a94387a184a140a1a381a081
private theorem box17503_13_gram1664_checked : box17503_13_gram1664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1663_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1664_run (by decide +kernel)

private def box17503_13_gram1665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1663_right.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251a941502191802130321093a832a8509882a58295a2859043905292a1a25150212130321095a832a882a58295a94392a14381a25121a095a893a851a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1665_run0 : Option (Grid 11) := box17503_13_gram1665_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1665_run0_eq : (box17503_13_gram1663_right.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251a941502191802130321093a832a8509882a58295a2859043905292a1a25150212130321095a832a882a58295a94392a14381a25121a095a893a851a850a8a285a94384a140a1a381a081)) = box17503_13_gram1665_run0 := by decide +kernel

private def box17503_13_gram1665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1665_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251a941502191802130321093a832a8509882a58295a2859043905292a1a25150212130321095a832a882a58295a94392a14381a25121a095a893a8))).map Grid.toRows)
private def box17503_13_gram1665_run8 : Option (Grid 11) := box17503_13_gram1665_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1665_run8_eq : (box17503_13_gram1665_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251a941502191802130321093a832a8509882a58295a2859043905292a1a25150212130321095a832a882a58295a94392a14381a25121a095a893a8)) = box17503_13_gram1665_run8 := by decide +kernel

private def box17503_13_gram1665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1665_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251a941502191802130321093a832a8509882a58295a2859043905292a1a25150212130321095a832a882a5))).map Grid.toRows)
private def box17503_13_gram1665_run16 : Option (Grid 11) := box17503_13_gram1665_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1665_run16_eq : (box17503_13_gram1665_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251a941502191802130321093a832a8509882a58295a2859043905292a1a25150212130321095a832a882a5)) = box17503_13_gram1665_run16 := by decide +kernel

private def box17503_13_gram1665_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1665_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251a941502191802130321093a832a8509882a58295a28590439052))).map Grid.toRows)
private def box17503_13_gram1665_run24 : Option (Grid 11) := box17503_13_gram1665_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1665_run24_eq : (box17503_13_gram1665_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251a941502191802130321093a832a8509882a58295a28590439052)) = box17503_13_gram1665_run24 := by decide +kernel

private def box17503_13_gram1665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1665_run24.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251a9415021918021303210))).map Grid.toRows)
private def box17503_13_gram1665_run32 : Option (Grid 11) := box17503_13_gram1665_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1665_run32_eq : (box17503_13_gram1665_run24.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251a9415021918021303210)) = box17503_13_gram1665_run32 := by decide +kernel

private def box17503_13_gram1665_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1665_run32.bind (run row17503Orientation.signs 3 0x409880944093))).map Grid.toRows)
private def box17503_13_gram1665_run40 : Option (Grid 11) := box17503_13_gram1665_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1665_run40_eq : (box17503_13_gram1665_run32.bind (run row17503Orientation.signs 3 0x409880944093)) = box17503_13_gram1665_run40 := by decide +kernel

private theorem box17503_13_gram1665_run : box17503_13_gram1663_right.bind (run row17503Orientation.signs 43 0x409880944093905292a1a251a941502191802130321093a832a8509882a58295a2859043905292a1a25150212130321095a832a882a58295a94392a14381a25121a095a893a851a850a8a285a94384a140a1a381a081) = box17503_13_gram1665_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x409880944093905292a1a251a941502191802130321093a832a8509882a58295a2859043905292a1a25150212130321095a832a882a58295a94392a14381a25121a095a893a851a850a8a285a94384a140a1a381a081 box17503_13_gram1665_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x409880944093905292a1a251a941502191802130321093a832a8509882a58295a2859043905292a1a25150212130321095a832a882a58295a94392a14381a25121a095a893a8 box17503_13_gram1665_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x409880944093905292a1a251a941502191802130321093a832a8509882a58295a2859043905292a1a25150212130321095a832a882a5 box17503_13_gram1665_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x409880944093905292a1a251a941502191802130321093a832a8509882a58295a28590439052 box17503_13_gram1665_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x409880944093905292a1a251a9415021918021303210 box17503_13_gram1665_run32_eq (box17503_13_gram1665_run40_eq)))))

def box17503_13_gram1665 : Tree 11 := .close 43 0x409880944093905292a1a251a941502191802130321093a832a8509882a58295a2859043905292a1a25150212130321095a832a882a58295a94392a14381a25121a095a893a851a850a8a285a94384a140a1a381a081
private theorem box17503_13_gram1665_checked : box17503_13_gram1665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1663_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1665_run (by decide +kernel)

def box17503_13_gram1663 : Tree 11 := .split 25 0x829592a1a285829592a1a28595a88295a94392a195a893a8a9434381a251215093a851a850a884a154a1a381a081a941a031 8 10 (-70268880283622) box17503_13_gram1664 box17503_13_gram1665
private theorem box17503_13_gram1663_checked : box17503_13_gram1663.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1662_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1663_run box17503_13_gram1663_left_eq box17503_13_gram1663_right_eq box17503_13_gram1664_checked box17503_13_gram1665_checked

private def box17503_13_gram1666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1662_right.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130321032a88295a2859285a251215064a995a882a5829551a4504354a192a14351a251a941215095a853a891a851a850a891a451a454a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_13_gram1666_run0 : Option (Grid 11) := box17503_13_gram1666_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1666_run0_eq : (box17503_13_gram1662_right.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130321032a88295a2859285a251215064a995a882a5829551a4504354a192a14351a251a941215095a853a891a851a850a891a451a454a140a1a381a081a941a031)) = box17503_13_gram1666_run0 := by decide +kernel

private def box17503_13_gram1666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1666_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130321032a88295a2859285a251215064a995a882a5829551a4504354a192a14351a251a941215095a853a891a851a850a8))).map Grid.toRows)
private def box17503_13_gram1666_run8 : Option (Grid 11) := box17503_13_gram1666_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1666_run8_eq : (box17503_13_gram1666_run0.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130321032a88295a2859285a251215064a995a882a5829551a4504354a192a14351a251a941215095a853a891a851a850a8)) = box17503_13_gram1666_run8 := by decide +kernel

private def box17503_13_gram1666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1666_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130321032a88295a2859285a251215064a995a882a5829551a4504354a192a14351))).map Grid.toRows)
private def box17503_13_gram1666_run16 : Option (Grid 11) := box17503_13_gram1666_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1666_run16_eq : (box17503_13_gram1666_run8.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130321032a88295a2859285a251215064a995a882a5829551a4504354a192a14351)) = box17503_13_gram1666_run16 := by decide +kernel

private def box17503_13_gram1666_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1666_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130321032a88295a2859285a251215064a9))).map Grid.toRows)
private def box17503_13_gram1666_run24 : Option (Grid 11) := box17503_13_gram1666_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1666_run24_eq : (box17503_13_gram1666_run16.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130321032a88295a2859285a251215064a9)) = box17503_13_gram1666_run24 := by decide +kernel

private def box17503_13_gram1666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1666_run24.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130))).map Grid.toRows)
private def box17503_13_gram1666_run32 : Option (Grid 11) := box17503_13_gram1666_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1666_run32_eq : (box17503_13_gram1666_run24.bind (run row17503Orientation.signs 8 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130)) = box17503_13_gram1666_run32 := by decide +kernel

private def box17503_13_gram1666_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1666_run32.bind (run row17503Orientation.signs 8 0x321032942194429392a1a251425121303210))).map Grid.toRows)
private def box17503_13_gram1666_run40 : Option (Grid 11) := box17503_13_gram1666_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1666_run40_eq : (box17503_13_gram1666_run32.bind (run row17503Orientation.signs 8 0x321032942194429392a1a251425121303210)) = box17503_13_gram1666_run40 := by decide +kernel

private def box17503_13_gram1666_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1666_run40.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_13_gram1666_run48 : Option (Grid 11) := box17503_13_gram1666_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1666_run48_eq : (box17503_13_gram1666_run40.bind (run row17503Orientation.signs 1 0x3210)) = box17503_13_gram1666_run48 := by decide +kernel

private theorem box17503_13_gram1666_run : box17503_13_gram1662_right.bind (run row17503Orientation.signs 49 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130321032a88295a2859285a251215064a995a882a5829551a4504354a192a14351a251a941215095a853a891a851a850a891a451a454a140a1a381a081a941a031) = box17503_13_gram1666_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130321032a88295a2859285a251215064a995a882a5829551a4504354a192a14351a251a941215095a853a891a851a850a891a451a454a140a1a381a081a941a031 box17503_13_gram1666_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130321032a88295a2859285a251215064a995a882a5829551a4504354a192a14351a251a941215095a853a891a851a850a8 box17503_13_gram1666_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130321032a88295a2859285a251215064a995a882a5829551a4504354a192a14351 box17503_13_gram1666_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130321032a88295a2859285a251215064a9 box17503_13_gram1666_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130 box17503_13_gram1666_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x321032942194429392a1a251425121303210 box17503_13_gram1666_run40_eq (box17503_13_gram1666_run48_eq))))))

def box17503_13_gram1666 : Tree 11 := .close 49 0x321032942194429392a1a25142512130321093a832a8429682a592a14351a2512130321032a88295a2859285a251215064a995a882a5829551a4504354a192a14351a251a941215095a853a891a851a850a891a451a454a140a1a381a081a941a031
private theorem box17503_13_gram1666_checked : box17503_13_gram1666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1662_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1666_run (by decide +kernel)

def box17503_13_gram1662 : Tree 11 := .split 1 0x8031 1 10 (144535717181143) box17503_13_gram1663 box17503_13_gram1666
private theorem box17503_13_gram1662_checked : box17503_13_gram1662.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1661_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1662_run box17503_13_gram1662_left_eq box17503_13_gram1662_right_eq box17503_13_gram1663_checked box17503_13_gram1666_checked

private def box17503_13_gram1667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1661_right.bind (run row17503Orientation.signs 8 0xa142a2512130321032a8429682a592a16451a25165212130321032a88295619492434351a2514251215064a995a893a8519854a192a1a251a941503153a891a861a851a8a381))).map Grid.toRows)
private def box17503_13_gram1667_run0 : Option (Grid 11) := box17503_13_gram1667_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1667_run0_eq : (box17503_13_gram1661_right.bind (run row17503Orientation.signs 8 0xa142a2512130321032a8429682a592a16451a25165212130321032a88295619492434351a2514251215064a995a893a8519854a192a1a251a941503153a891a861a851a8a381)) = box17503_13_gram1667_run0 := by decide +kernel

private def box17503_13_gram1667_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1667_run0.bind (run row17503Orientation.signs 8 0xa142a2512130321032a8429682a592a16451a25165212130321032a88295619492434351a2514251215064a995a893a8519854a192a1))).map Grid.toRows)
private def box17503_13_gram1667_run8 : Option (Grid 11) := box17503_13_gram1667_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1667_run8_eq : (box17503_13_gram1667_run0.bind (run row17503Orientation.signs 8 0xa142a2512130321032a8429682a592a16451a25165212130321032a88295619492434351a2514251215064a995a893a8519854a192a1)) = box17503_13_gram1667_run8 := by decide +kernel

private def box17503_13_gram1667_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1667_run8.bind (run row17503Orientation.signs 8 0xa142a2512130321032a8429682a592a16451a25165212130321032a88295619492434351a251))).map Grid.toRows)
private def box17503_13_gram1667_run16 : Option (Grid 11) := box17503_13_gram1667_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1667_run16_eq : (box17503_13_gram1667_run8.bind (run row17503Orientation.signs 8 0xa142a2512130321032a8429682a592a16451a25165212130321032a88295619492434351a251)) = box17503_13_gram1667_run16 := by decide +kernel

private def box17503_13_gram1667_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1667_run16.bind (run row17503Orientation.signs 8 0xa142a2512130321032a8429682a592a16451a2516521))).map Grid.toRows)
private def box17503_13_gram1667_run24 : Option (Grid 11) := box17503_13_gram1667_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1667_run24_eq : (box17503_13_gram1667_run16.bind (run row17503Orientation.signs 8 0xa142a2512130321032a8429682a592a16451a2516521)) = box17503_13_gram1667_run24 := by decide +kernel

private def box17503_13_gram1667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1667_run24.bind (run row17503Orientation.signs 3 0xa142a2512130))).map Grid.toRows)
private def box17503_13_gram1667_run32 : Option (Grid 11) := box17503_13_gram1667_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1667_run32_eq : (box17503_13_gram1667_run24.bind (run row17503Orientation.signs 3 0xa142a2512130)) = box17503_13_gram1667_run32 := by decide +kernel

private theorem box17503_13_gram1667_run : box17503_13_gram1661_right.bind (run row17503Orientation.signs 35 0xa142a2512130321032a8429682a592a16451a25165212130321032a88295619492434351a2514251215064a995a893a8519854a192a1a251a941503153a891a861a851a8a381) = box17503_13_gram1667_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa142a2512130321032a8429682a592a16451a25165212130321032a88295619492434351a2514251215064a995a893a8519854a192a1a251a941503153a891a861a851a8a381 box17503_13_gram1667_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa142a2512130321032a8429682a592a16451a25165212130321032a88295619492434351a2514251215064a995a893a8519854a192a1 box17503_13_gram1667_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa142a2512130321032a8429682a592a16451a25165212130321032a88295619492434351a251 box17503_13_gram1667_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa142a2512130321032a8429682a592a16451a2516521 box17503_13_gram1667_run24_eq (box17503_13_gram1667_run32_eq))))

def box17503_13_gram1667 : Tree 11 := .close 35 0xa142a2512130321032a8429682a592a16451a25165212130321032a88295619492434351a2514251215064a995a893a8519854a192a1a251a941503153a891a861a851a8a381
private theorem box17503_13_gram1667_checked : box17503_13_gram1667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1661_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1667_run (by decide +kernel)

def box17503_13_gram1661 : Tree 11 := .split 6 0x95419031503153a891a851a8 1 8 (188213684013902) box17503_13_gram1662 box17503_13_gram1667
private theorem box17503_13_gram1661_checked : box17503_13_gram1661.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1660_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1661_run box17503_13_gram1661_left_eq box17503_13_gram1661_right_eq box17503_13_gram1662_checked box17503_13_gram1667_checked

private def box17503_13_gram1668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1660_right.bind (run row17503Orientation.signs 6 0x903193a854a1a94153a851a8))).map Grid.toRows)
private def box17503_13_gram1668_run0 : Option (Grid 11) := box17503_13_gram1668_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1668_run0_eq : (box17503_13_gram1660_right.bind (run row17503Orientation.signs 6 0x903193a854a1a94153a851a8)) = box17503_13_gram1668_run0 := by decide +kernel

private theorem box17503_13_gram1668_run : box17503_13_gram1660_right.bind (run row17503Orientation.signs 6 0x903193a854a1a94153a851a8) = box17503_13_gram1668_run0 :=
  box17503_13_gram1668_run0_eq

private def box17503_13_gram1668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1668_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram1668_left : Option (Grid 11) := box17503_13_gram1668_leftRows.map Grid.ofRows
private theorem box17503_13_gram1668_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1668_run0 0 0 1 8 (188213684013902) false = box17503_13_gram1668_left := by decide +kernel

private def box17503_13_gram1668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1668_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram1668_right : Option (Grid 11) := box17503_13_gram1668_rightRows.map Grid.ofRows
private theorem box17503_13_gram1668_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1668_run0 0 0 1 8 (188213684013902) true = box17503_13_gram1668_right := by decide +kernel

private def box17503_13_gram1669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1668_left.bind (run row17503Orientation.signs 5 0x954350a14381a0818031))).map Grid.toRows)
private def box17503_13_gram1669_run0 : Option (Grid 11) := box17503_13_gram1669_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1669_run0_eq : (box17503_13_gram1668_left.bind (run row17503Orientation.signs 5 0x954350a14381a0818031)) = box17503_13_gram1669_run0 := by decide +kernel

private theorem box17503_13_gram1669_run : box17503_13_gram1668_left.bind (run row17503Orientation.signs 5 0x954350a14381a0818031) = box17503_13_gram1669_run0 :=
  box17503_13_gram1669_run0_eq

private def box17503_13_gram1669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1669_run0 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1669_left : Option (Grid 11) := box17503_13_gram1669_leftRows.map Grid.ofRows
private theorem box17503_13_gram1669_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1669_run0 0 0 1 10 (144535717181143) false = box17503_13_gram1669_left := by decide +kernel

private def box17503_13_gram1669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1669_run0 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1669_right : Option (Grid 11) := box17503_13_gram1669_rightRows.map Grid.ofRows
private theorem box17503_13_gram1669_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1669_run0 0 0 1 10 (144535717181143) true = box17503_13_gram1669_right := by decide +kernel

private def box17503_13_gram1670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1669_left.bind (run row17503Orientation.signs 8 0x8295928582a095a893a8a94393a8a94393a8a9434381a251215051a850a884a1a381a081))).map Grid.toRows)
private def box17503_13_gram1670_run0 : Option (Grid 11) := box17503_13_gram1670_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1670_run0_eq : (box17503_13_gram1669_left.bind (run row17503Orientation.signs 8 0x8295928582a095a893a8a94393a8a94393a8a9434381a251215051a850a884a1a381a081)) = box17503_13_gram1670_run0 := by decide +kernel

private def box17503_13_gram1670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1670_run0.bind (run row17503Orientation.signs 8 0x8295928582a095a893a8a94393a8a94393a8a943))).map Grid.toRows)
private def box17503_13_gram1670_run8 : Option (Grid 11) := box17503_13_gram1670_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1670_run8_eq : (box17503_13_gram1670_run0.bind (run row17503Orientation.signs 8 0x8295928582a095a893a8a94393a8a94393a8a943)) = box17503_13_gram1670_run8 := by decide +kernel

private def box17503_13_gram1670_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1670_run8.bind (run row17503Orientation.signs 2 0x82959285))).map Grid.toRows)
private def box17503_13_gram1670_run16 : Option (Grid 11) := box17503_13_gram1670_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1670_run16_eq : (box17503_13_gram1670_run8.bind (run row17503Orientation.signs 2 0x82959285)) = box17503_13_gram1670_run16 := by decide +kernel

private theorem box17503_13_gram1670_run : box17503_13_gram1669_left.bind (run row17503Orientation.signs 18 0x8295928582a095a893a8a94393a8a94393a8a9434381a251215051a850a884a1a381a081) = box17503_13_gram1670_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8295928582a095a893a8a94393a8a94393a8a9434381a251215051a850a884a1a381a081 box17503_13_gram1670_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8295928582a095a893a8a94393a8a94393a8a943 box17503_13_gram1670_run8_eq (box17503_13_gram1670_run16_eq))

private def box17503_13_gram1670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1670_run16 0 0 8 10 (-57891074134034) false).map Grid.toRows)
private def box17503_13_gram1670_left : Option (Grid 11) := box17503_13_gram1670_leftRows.map Grid.ofRows
private theorem box17503_13_gram1670_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1670_run16 0 0 8 10 (-57891074134034) false = box17503_13_gram1670_left := by decide +kernel

private def box17503_13_gram1670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1670_run16 0 0 8 10 (-57891074134034) true).map Grid.toRows)
private def box17503_13_gram1670_right : Option (Grid 11) := box17503_13_gram1670_rightRows.map Grid.ofRows
private theorem box17503_13_gram1670_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1670_run16 0 0 8 10 (-57891074134034) true = box17503_13_gram1670_right := by decide +kernel

private def box17503_13_gram1671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1670_left.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a84296829592a1a25182a021a064a995a8a94354a14381a25121a093a853a891a851a8a285a94384a1a381a081))).map Grid.toRows)
private def box17503_13_gram1671_run0 : Option (Grid 11) := box17503_13_gram1671_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1671_run0_eq : (box17503_13_gram1670_left.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a84296829592a1a25182a021a064a995a8a94354a14381a25121a093a853a891a851a8a285a94384a1a381a081)) = box17503_13_gram1671_run0 := by decide +kernel

private def box17503_13_gram1671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1671_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a84296829592a1a25182a021a064a995a8a94354a14381a25121a093a8))).map Grid.toRows)
private def box17503_13_gram1671_run8 : Option (Grid 11) := box17503_13_gram1671_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1671_run8_eq : (box17503_13_gram1671_run0.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a84296829592a1a25182a021a064a995a8a94354a14381a25121a093a8)) = box17503_13_gram1671_run8 := by decide +kernel

private def box17503_13_gram1671_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1671_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a84296829592a1a25182a021a0))).map Grid.toRows)
private def box17503_13_gram1671_run16 : Option (Grid 11) := box17503_13_gram1671_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1671_run16_eq : (box17503_13_gram1671_run8.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a2512130321093a832a84296829592a1a25182a021a0)) = box17503_13_gram1671_run16 := by decide +kernel

private def box17503_13_gram1671_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1671_run16.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25121303210))).map Grid.toRows)
private def box17503_13_gram1671_run24 : Option (Grid 11) := box17503_13_gram1671_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1671_run24_eq : (box17503_13_gram1671_run16.bind (run row17503Orientation.signs 8 0x321021a43254429392a1a25121303210)) = box17503_13_gram1671_run24 := by decide +kernel

private theorem box17503_13_gram1671_run : box17503_13_gram1670_left.bind (run row17503Orientation.signs 32 0x321021a43254429392a1a2512130321093a832a84296829592a1a25182a021a064a995a8a94354a14381a25121a093a853a891a851a8a285a94384a1a381a081) = box17503_13_gram1671_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321021a43254429392a1a2512130321093a832a84296829592a1a25182a021a064a995a8a94354a14381a25121a093a853a891a851a8a285a94384a1a381a081 box17503_13_gram1671_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321021a43254429392a1a2512130321093a832a84296829592a1a25182a021a064a995a8a94354a14381a25121a093a8 box17503_13_gram1671_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321021a43254429392a1a2512130321093a832a84296829592a1a25182a021a0 box17503_13_gram1671_run16_eq (box17503_13_gram1671_run24_eq)))

def box17503_13_gram1671 : Tree 11 := .close 32 0x321021a43254429392a1a2512130321093a832a84296829592a1a25182a021a064a995a8a94354a14381a25121a093a853a891a851a8a285a94384a1a381a081
private theorem box17503_13_gram1671_checked : box17503_13_gram1671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1670_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1671_run (by decide +kernel)

private def box17503_13_gram1672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1670_right.bind (run row17503Orientation.signs 8 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a38490849052425182a021a0849095a8a098509840989285a9435043905254a192a14381a251503182a0215095a893a853a891a851a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1672_run0 : Option (Grid 11) := box17503_13_gram1672_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1672_run0_eq : (box17503_13_gram1670_right.bind (run row17503Orientation.signs 8 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a38490849052425182a021a0849095a8a098509840989285a9435043905254a192a14381a251503182a0215095a893a853a891a851a850a8a285a94384a140a1a381a081)) = box17503_13_gram1672_run0 := by decide +kernel

private def box17503_13_gram1672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1672_run0.bind (run row17503Orientation.signs 8 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a38490849052425182a021a0849095a8a098509840989285a9435043905254a192a14381a251503182a0215095a893a853a891a8))).map Grid.toRows)
private def box17503_13_gram1672_run8 : Option (Grid 11) := box17503_13_gram1672_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1672_run8_eq : (box17503_13_gram1672_run0.bind (run row17503Orientation.signs 8 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a38490849052425182a021a0849095a8a098509840989285a9435043905254a192a14381a251503182a0215095a893a853a891a8)) = box17503_13_gram1672_run8 := by decide +kernel

private def box17503_13_gram1672_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1672_run8.bind (run row17503Orientation.signs 8 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a38490849052425182a021a0849095a8a098509840989285a9435043905254a192a14381))).map Grid.toRows)
private def box17503_13_gram1672_run16 : Option (Grid 11) := box17503_13_gram1672_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1672_run16_eq : (box17503_13_gram1672_run8.bind (run row17503Orientation.signs 8 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a38490849052425182a021a0849095a8a098509840989285a9435043905254a192a14381)) = box17503_13_gram1672_run16 := by decide +kernel

private def box17503_13_gram1672_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1672_run16.bind (run row17503Orientation.signs 8 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a38490849052425182a021a0849095a8a0985098))).map Grid.toRows)
private def box17503_13_gram1672_run24 : Option (Grid 11) := box17503_13_gram1672_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1672_run24_eq : (box17503_13_gram1672_run16.bind (run row17503Orientation.signs 8 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a38490849052425182a021a0849095a8a0985098)) = box17503_13_gram1672_run24 := by decide +kernel

private def box17503_13_gram1672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1672_run24.bind (run row17503Orientation.signs 8 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a3849084))).map Grid.toRows)
private def box17503_13_gram1672_run32 : Option (Grid 11) := box17503_13_gram1672_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1672_run32_eq : (box17503_13_gram1672_run24.bind (run row17503Orientation.signs 8 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a3849084)) = box17503_13_gram1672_run32 := by decide +kernel

private def box17503_13_gram1672_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1672_run32.bind (run row17503Orientation.signs 8 0x829092808240923042308420841082a932a993a8))).map Grid.toRows)
private def box17503_13_gram1672_run40 : Option (Grid 11) := box17503_13_gram1672_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1672_run40_eq : (box17503_13_gram1672_run32.bind (run row17503Orientation.signs 8 0x829092808240923042308420841082a932a993a8)) = box17503_13_gram1672_run40 := by decide +kernel

private def box17503_13_gram1672_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1672_run40.bind (run row17503Orientation.signs 2 0x82909280))).map Grid.toRows)
private def box17503_13_gram1672_run48 : Option (Grid 11) := box17503_13_gram1672_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1672_run48_eq : (box17503_13_gram1672_run40.bind (run row17503Orientation.signs 2 0x82909280)) = box17503_13_gram1672_run48 := by decide +kernel

private theorem box17503_13_gram1672_run : box17503_13_gram1670_right.bind (run row17503Orientation.signs 50 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a38490849052425182a021a0849095a8a098509840989285a9435043905254a192a14381a251503182a0215095a893a853a891a851a850a8a285a94384a140a1a381a081) = box17503_13_gram1672_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a38490849052425182a021a0849095a8a098509840989285a9435043905254a192a14381a251503182a0215095a893a853a891a851a850a8a285a94384a140a1a381a081 box17503_13_gram1672_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a38490849052425182a021a0849095a8a098509840989285a9435043905254a192a14381a251503182a0215095a893a853a891a8 box17503_13_gram1672_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a38490849052425182a021a0849095a8a098509840989285a9435043905254a192a14381 box17503_13_gram1672_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a38490849052425182a021a0849095a8a0985098 box17503_13_gram1672_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a3849084 box17503_13_gram1672_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x829092808240923042308420841082a932a993a8 box17503_13_gram1672_run40_eq (box17503_13_gram1672_run48_eq))))))

def box17503_13_gram1672 : Tree 11 := .close 50 0x829092808240923042308420841082a932a993a8429840988295a2858094a984a38490849052425182a021a0849095a8a098509840989285a9435043905254a192a14381a251503182a0215095a893a853a891a851a850a8a285a94384a140a1a381a081
private theorem box17503_13_gram1672_checked : box17503_13_gram1672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1670_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1672_run (by decide +kernel)

def box17503_13_gram1670 : Tree 11 := .split 18 0x8295928582a095a893a8a94393a8a94393a8a9434381a251215051a850a884a1a381a081 8 10 (-57891074134034) box17503_13_gram1671 box17503_13_gram1672
private theorem box17503_13_gram1670_checked : box17503_13_gram1670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1669_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1670_run box17503_13_gram1670_left_eq box17503_13_gram1670_right_eq box17503_13_gram1671_checked box17503_13_gram1672_checked

private def box17503_13_gram1673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1669_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a285928595a893a882a582959285a943a25195a893a882a551a4a94354a14381a251215093a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_13_gram1673_run0 : Option (Grid 11) := box17503_13_gram1673_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1673_run0_eq : (box17503_13_gram1669_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a285928595a893a882a582959285a943a25195a893a882a551a4a94354a14381a251215093a851a850a884a1a381a081)) = box17503_13_gram1673_run0 := by decide +kernel

private def box17503_13_gram1673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1673_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a285928595a893a882a582959285a943a25195a893a882a551a4a94354a14381))).map Grid.toRows)
private def box17503_13_gram1673_run8 : Option (Grid 11) := box17503_13_gram1673_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1673_run8_eq : (box17503_13_gram1673_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a285928595a893a882a582959285a943a25195a893a882a551a4a94354a14381)) = box17503_13_gram1673_run8 := by decide +kernel

private def box17503_13_gram1673_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1673_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a285928595a893a882a582959285a943))).map Grid.toRows)
private def box17503_13_gram1673_run16 : Option (Grid 11) := box17503_13_gram1673_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1673_run16_eq : (box17503_13_gram1673_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295a285928595a893a882a582959285a943)) = box17503_13_gram1673_run16 := by decide +kernel

private def box17503_13_gram1673_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1673_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295))).map Grid.toRows)
private def box17503_13_gram1673_run24 : Option (Grid 11) := box17503_13_gram1673_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1673_run24_eq : (box17503_13_gram1673_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295)) = box17503_13_gram1673_run24 := by decide +kernel

private theorem box17503_13_gram1673_run : box17503_13_gram1669_right.bind (run row17503Orientation.signs 32 0xa25121a0a25121a0a285a25121a08295a285928595a893a882a582959285a943a25195a893a882a551a4a94354a14381a251215093a851a850a884a1a381a081) = box17503_13_gram1673_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa25121a0a25121a0a285a25121a08295a285928595a893a882a582959285a943a25195a893a882a551a4a94354a14381a251215093a851a850a884a1a381a081 box17503_13_gram1673_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa25121a0a25121a0a285a25121a08295a285928595a893a882a582959285a943a25195a893a882a551a4a94354a14381 box17503_13_gram1673_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa25121a0a25121a0a285a25121a08295a285928595a893a882a582959285a943 box17503_13_gram1673_run16_eq (box17503_13_gram1673_run24_eq)))

private def box17503_13_gram1673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1673_run24 0 0 8 10 (-57891074134034) false).map Grid.toRows)
private def box17503_13_gram1673_left : Option (Grid 11) := box17503_13_gram1673_leftRows.map Grid.ofRows
private theorem box17503_13_gram1673_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1673_run24 0 0 8 10 (-57891074134034) false = box17503_13_gram1673_left := by decide +kernel

private def box17503_13_gram1673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1673_run24 0 0 8 10 (-57891074134034) true).map Grid.toRows)
private def box17503_13_gram1673_right : Option (Grid 11) := box17503_13_gram1673_rightRows.map Grid.ofRows
private theorem box17503_13_gram1673_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1673_run24 0 0 8 10 (-57891074134034) true = box17503_13_gram1673_right := by decide +kernel

private def box17503_13_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1673_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a25142512130321032a8429682a5829592a1a25121a064a995a893a8a943a381a081))).map Grid.toRows)
private def box17503_13_gram1674_run0 : Option (Grid 11) := box17503_13_gram1674_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1674_run0_eq : (box17503_13_gram1673_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a25142512130321032a8429682a5829592a1a25121a064a995a893a8a943a381a081)) = box17503_13_gram1674_run0 := by decide +kernel

private def box17503_13_gram1674_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1674_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a25142512130321032a8429682a5829592a1))).map Grid.toRows)
private def box17503_13_gram1674_run8 : Option (Grid 11) := box17503_13_gram1674_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1674_run8_eq : (box17503_13_gram1674_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a1a25142512130321032a8429682a5829592a1)) = box17503_13_gram1674_run8 := by decide +kernel

private def box17503_13_gram1674_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1674_run8.bind (run row17503Orientation.signs 6 0x321021a43294429392a1a251))).map Grid.toRows)
private def box17503_13_gram1674_run16 : Option (Grid 11) := box17503_13_gram1674_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1674_run16_eq : (box17503_13_gram1674_run8.bind (run row17503Orientation.signs 6 0x321021a43294429392a1a251)) = box17503_13_gram1674_run16 := by decide +kernel

private theorem box17503_13_gram1674_run : box17503_13_gram1673_left.bind (run row17503Orientation.signs 22 0x321021a43294429392a1a25142512130321032a8429682a5829592a1a25121a064a995a893a8a943a381a081) = box17503_13_gram1674_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321021a43294429392a1a25142512130321032a8429682a5829592a1a25121a064a995a893a8a943a381a081 box17503_13_gram1674_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a43294429392a1a25142512130321032a8429682a5829592a1 box17503_13_gram1674_run8_eq (box17503_13_gram1674_run16_eq))

def box17503_13_gram1674 : Tree 11 := .close 22 0x321021a43294429392a1a25142512130321032a8429682a5829592a1a25121a064a995a893a8a943a381a081
private theorem box17503_13_gram1674_checked : box17503_13_gram1674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1673_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1674_run (by decide +kernel)

private def box17503_13_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1673_right.bind (run row17503Orientation.signs 8 0x80944093905292a1438150218490a28091802130321093a832a8a09850988295a9439043905292a14381a251503182a021a095a893a853a891a851a850a8a28591a4a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_13_gram1675_run0 : Option (Grid 11) := box17503_13_gram1675_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1675_run0_eq : (box17503_13_gram1673_right.bind (run row17503Orientation.signs 8 0x80944093905292a1438150218490a28091802130321093a832a8a09850988295a9439043905292a14381a251503182a021a095a893a853a891a851a850a8a28591a4a94384a140a1a381a081a25121a0)) = box17503_13_gram1675_run0 := by decide +kernel

private def box17503_13_gram1675_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1675_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1438150218490a28091802130321093a832a8a09850988295a9439043905292a14381a251503182a021a095a893a853a891a851a850a8a285))).map Grid.toRows)
private def box17503_13_gram1675_run8 : Option (Grid 11) := box17503_13_gram1675_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1675_run8_eq : (box17503_13_gram1675_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1438150218490a28091802130321093a832a8a09850988295a9439043905292a14381a251503182a021a095a893a853a891a851a850a8a285)) = box17503_13_gram1675_run8 := by decide +kernel

private def box17503_13_gram1675_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1675_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1438150218490a28091802130321093a832a8a09850988295a9439043905292a14381a251503182a0))).map Grid.toRows)
private def box17503_13_gram1675_run16 : Option (Grid 11) := box17503_13_gram1675_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1675_run16_eq : (box17503_13_gram1675_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1438150218490a28091802130321093a832a8a09850988295a9439043905292a14381a251503182a0)) = box17503_13_gram1675_run16 := by decide +kernel

private def box17503_13_gram1675_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1675_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1438150218490a28091802130321093a832a8a09850988295))).map Grid.toRows)
private def box17503_13_gram1675_run24 : Option (Grid 11) := box17503_13_gram1675_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1675_run24_eq : (box17503_13_gram1675_run16.bind (run row17503Orientation.signs 8 0x80944093905292a1438150218490a28091802130321093a832a8a09850988295)) = box17503_13_gram1675_run24 := by decide +kernel

private def box17503_13_gram1675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1675_run24.bind (run row17503Orientation.signs 8 0x80944093905292a1438150218490a280))).map Grid.toRows)
private def box17503_13_gram1675_run32 : Option (Grid 11) := box17503_13_gram1675_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1675_run32_eq : (box17503_13_gram1675_run24.bind (run row17503Orientation.signs 8 0x80944093905292a1438150218490a280)) = box17503_13_gram1675_run32 := by decide +kernel

private theorem box17503_13_gram1675_run : box17503_13_gram1673_right.bind (run row17503Orientation.signs 40 0x80944093905292a1438150218490a28091802130321093a832a8a09850988295a9439043905292a14381a251503182a021a095a893a853a891a851a850a8a28591a4a94384a140a1a381a081a25121a0) = box17503_13_gram1675_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x80944093905292a1438150218490a28091802130321093a832a8a09850988295a9439043905292a14381a251503182a021a095a893a853a891a851a850a8a28591a4a94384a140a1a381a081a25121a0 box17503_13_gram1675_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x80944093905292a1438150218490a28091802130321093a832a8a09850988295a9439043905292a14381a251503182a021a095a893a853a891a851a850a8a285 box17503_13_gram1675_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x80944093905292a1438150218490a28091802130321093a832a8a09850988295a9439043905292a14381a251503182a0 box17503_13_gram1675_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x80944093905292a1438150218490a28091802130321093a832a8a09850988295 box17503_13_gram1675_run24_eq (box17503_13_gram1675_run32_eq))))

def box17503_13_gram1675 : Tree 11 := .close 40 0x80944093905292a1438150218490a28091802130321093a832a8a09850988295a9439043905292a14381a251503182a021a095a893a853a891a851a850a8a28591a4a94384a140a1a381a081a25121a0
private theorem box17503_13_gram1675_checked : box17503_13_gram1675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1673_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1675_run (by decide +kernel)

def box17503_13_gram1673 : Tree 11 := .split 32 0xa25121a0a25121a0a285a25121a08295a285928595a893a882a582959285a943a25195a893a882a551a4a94354a14381a251215093a851a850a884a1a381a081 8 10 (-57891074134034) box17503_13_gram1674 box17503_13_gram1675
private theorem box17503_13_gram1673_checked : box17503_13_gram1673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1669_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1673_run box17503_13_gram1673_left_eq box17503_13_gram1673_right_eq box17503_13_gram1674_checked box17503_13_gram1675_checked

def box17503_13_gram1669 : Tree 11 := .split 5 0x954350a14381a0818031 1 10 (144535717181143) box17503_13_gram1670 box17503_13_gram1673
private theorem box17503_13_gram1669_checked : box17503_13_gram1669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1668_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1669_run box17503_13_gram1669_left_eq box17503_13_gram1669_right_eq box17503_13_gram1670_checked box17503_13_gram1673_checked

private def box17503_13_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1668_right.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a54351a251a941215053a891a851a850a89543a3814381a08150818031))).map Grid.toRows)
private def box17503_13_gram1676_run0 : Option (Grid 11) := box17503_13_gram1676_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1676_run0_eq : (box17503_13_gram1668_right.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a54351a251a941215053a891a851a850a89543a3814381a08150818031)) = box17503_13_gram1676_run0 := by decide +kernel

private def box17503_13_gram1676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1676_run0.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a54351a251a941215053a891a8))).map Grid.toRows)
private def box17503_13_gram1676_run8 : Option (Grid 11) := box17503_13_gram1676_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1676_run8_eq : (box17503_13_gram1676_run0.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a54351a251a941215053a891a8)) = box17503_13_gram1676_run8 := by decide +kernel

private def box17503_13_gram1676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1676_run8.bind (run row17503Orientation.signs 4 0xa2858295928595a8))).map Grid.toRows)
private def box17503_13_gram1676_run16 : Option (Grid 11) := box17503_13_gram1676_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1676_run16_eq : (box17503_13_gram1676_run8.bind (run row17503Orientation.signs 4 0xa2858295928595a8)) = box17503_13_gram1676_run16 := by decide +kernel

private theorem box17503_13_gram1676_run : box17503_13_gram1668_right.bind (run row17503Orientation.signs 20 0xa2858295928595a893a882a54351a251a941215053a891a851a850a89543a3814381a08150818031) = box17503_13_gram1676_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa2858295928595a893a882a54351a251a941215053a891a851a850a89543a3814381a08150818031 box17503_13_gram1676_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa2858295928595a893a882a54351a251a941215053a891a8 box17503_13_gram1676_run8_eq (box17503_13_gram1676_run16_eq))

private def box17503_13_gram1676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1676_run16 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1676_left : Option (Grid 11) := box17503_13_gram1676_leftRows.map Grid.ofRows
private theorem box17503_13_gram1676_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1676_run16 0 0 1 10 (144535717181143) false = box17503_13_gram1676_left := by decide +kernel

private def box17503_13_gram1676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1676_run16 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1676_right : Option (Grid 11) := box17503_13_gram1676_rightRows.map Grid.ofRows
private theorem box17503_13_gram1676_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1676_run16 0 0 1 10 (144535717181143) true = box17503_13_gram1676_right := by decide +kernel

private def box17503_13_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1676_left.bind (run row17503Orientation.signs 8 0x8295435195a893a853a851a854a1a381a251a941a031))).map Grid.toRows)
private def box17503_13_gram1677_run0 : Option (Grid 11) := box17503_13_gram1677_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1677_run0_eq : (box17503_13_gram1676_left.bind (run row17503Orientation.signs 8 0x8295435195a893a853a851a854a1a381a251a941a031)) = box17503_13_gram1677_run0 := by decide +kernel

private def box17503_13_gram1677_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1677_run0.bind (run row17503Orientation.signs 3 0x8295435195a8))).map Grid.toRows)
private def box17503_13_gram1677_run8 : Option (Grid 11) := box17503_13_gram1677_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1677_run8_eq : (box17503_13_gram1677_run0.bind (run row17503Orientation.signs 3 0x8295435195a8)) = box17503_13_gram1677_run8 := by decide +kernel

private theorem box17503_13_gram1677_run : box17503_13_gram1676_left.bind (run row17503Orientation.signs 11 0x8295435195a893a853a851a854a1a381a251a941a031) = box17503_13_gram1677_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8295435195a893a853a851a854a1a381a251a941a031 box17503_13_gram1677_run0_eq (box17503_13_gram1677_run8_eq)

private def box17503_13_gram1677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1677_run8 0 0 8 10 (-57891074134034) false).map Grid.toRows)
private def box17503_13_gram1677_left : Option (Grid 11) := box17503_13_gram1677_leftRows.map Grid.ofRows
private theorem box17503_13_gram1677_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1677_run8 0 0 8 10 (-57891074134034) false = box17503_13_gram1677_left := by decide +kernel

private def box17503_13_gram1677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1677_run8 0 0 8 10 (-57891074134034) true).map Grid.toRows)
private def box17503_13_gram1677_right : Option (Grid 11) := box17503_13_gram1677_rightRows.map Grid.ofRows
private theorem box17503_13_gram1677_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1677_run8 0 0 8 10 (-57891074134034) true = box17503_13_gram1677_right := by decide +kernel

private def box17503_13_gram1678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1677_left.bind (run row17503Orientation.signs 8 0x321032542154429392a1a2512130321093a832a8429682a58295a9434351a25164a995a893a853a892a851a8a943a381))).map Grid.toRows)
private def box17503_13_gram1678_run0 : Option (Grid 11) := box17503_13_gram1678_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1678_run0_eq : (box17503_13_gram1677_left.bind (run row17503Orientation.signs 8 0x321032542154429392a1a2512130321093a832a8429682a58295a9434351a25164a995a893a853a892a851a8a943a381)) = box17503_13_gram1678_run0 := by decide +kernel

private def box17503_13_gram1678_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1678_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a1a2512130321093a832a8429682a58295a9434351a251))).map Grid.toRows)
private def box17503_13_gram1678_run8 : Option (Grid 11) := box17503_13_gram1678_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1678_run8_eq : (box17503_13_gram1678_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a1a2512130321093a832a8429682a58295a9434351a251)) = box17503_13_gram1678_run8 := by decide +kernel

private def box17503_13_gram1678_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1678_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a1a25121303210))).map Grid.toRows)
private def box17503_13_gram1678_run16 : Option (Grid 11) := box17503_13_gram1678_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1678_run16_eq : (box17503_13_gram1678_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a1a25121303210)) = box17503_13_gram1678_run16 := by decide +kernel

private theorem box17503_13_gram1678_run : box17503_13_gram1677_left.bind (run row17503Orientation.signs 24 0x321032542154429392a1a2512130321093a832a8429682a58295a9434351a25164a995a893a853a892a851a8a943a381) = box17503_13_gram1678_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032542154429392a1a2512130321093a832a8429682a58295a9434351a25164a995a893a853a892a851a8a943a381 box17503_13_gram1678_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032542154429392a1a2512130321093a832a8429682a58295a9434351a251 box17503_13_gram1678_run8_eq (box17503_13_gram1678_run16_eq))

def box17503_13_gram1678 : Tree 11 := .close 24 0x321032542154429392a1a2512130321093a832a8429682a58295a9434351a25164a995a893a853a892a851a8a943a381
private theorem box17503_13_gram1678_checked : box17503_13_gram1678.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1677_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1678_run (by decide +kernel)

private def box17503_13_gram1679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1677_right.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a251425121a0321064a995a893a853a851a8a285a943a381a25121a0))).map Grid.toRows)
private def box17503_13_gram1679_run0 : Option (Grid 11) := box17503_13_gram1679_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1679_run0_eq : (box17503_13_gram1677_right.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a251425121a0321064a995a893a853a851a8a285a943a381a25121a0)) = box17503_13_gram1679_run0 := by decide +kernel

private def box17503_13_gram1679_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1679_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a251425121a0321064a995a8))).map Grid.toRows)
private def box17503_13_gram1679_run8 : Option (Grid 11) := box17503_13_gram1679_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1679_run8_eq : (box17503_13_gram1679_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a251425121a0321064a995a8)) = box17503_13_gram1679_run8 := by decide +kernel

private def box17503_13_gram1679_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1679_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321093a832a8429682a58295a9439243))).map Grid.toRows)
private def box17503_13_gram1679_run16 : Option (Grid 11) := box17503_13_gram1679_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1679_run16_eq : (box17503_13_gram1679_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321093a832a8429682a58295a9439243)) = box17503_13_gram1679_run16 := by decide +kernel

private def box17503_13_gram1679_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1679_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130))).map Grid.toRows)
private def box17503_13_gram1679_run24 : Option (Grid 11) := box17503_13_gram1679_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1679_run24_eq : (box17503_13_gram1679_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130)) = box17503_13_gram1679_run24 := by decide +kernel

private theorem box17503_13_gram1679_run : box17503_13_gram1677_right.bind (run row17503Orientation.signs 32 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a251425121a0321064a995a893a853a851a8a285a943a381a25121a0) = box17503_13_gram1679_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a251425121a0321064a995a893a853a851a8a285a943a381a25121a0 box17503_13_gram1679_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a251425121a0321064a995a8 box17503_13_gram1679_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321032542154429392a14351a2512130321093a832a8429682a58295a9439243 box17503_13_gram1679_run16_eq (box17503_13_gram1679_run24_eq)))

def box17503_13_gram1679 : Tree 11 := .close 32 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a251425121a0321064a995a893a853a851a8a285a943a381a25121a0
private theorem box17503_13_gram1679_checked : box17503_13_gram1679.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1677_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1679_run (by decide +kernel)

def box17503_13_gram1677 : Tree 11 := .split 11 0x8295435195a893a853a851a854a1a381a251a941a031 8 10 (-57891074134034) box17503_13_gram1678 box17503_13_gram1679
private theorem box17503_13_gram1677_checked : box17503_13_gram1677.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1676_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1677_run box17503_13_gram1677_left_eq box17503_13_gram1677_right_eq box17503_13_gram1678_checked box17503_13_gram1679_checked

private def box17503_13_gram1680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1676_right.bind (run row17503Orientation.signs 8 0x321032542154429392a1a2512130321032a993a8429692a3a9434351a25121a064a993a853a851a891a451a4a94354a1a381a081a031))).map Grid.toRows)
private def box17503_13_gram1680_run0 : Option (Grid 11) := box17503_13_gram1680_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1680_run0_eq : (box17503_13_gram1676_right.bind (run row17503Orientation.signs 8 0x321032542154429392a1a2512130321032a993a8429692a3a9434351a25121a064a993a853a851a891a451a4a94354a1a381a081a031)) = box17503_13_gram1680_run0 := by decide +kernel

private def box17503_13_gram1680_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1680_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a1a2512130321032a993a8429692a3a9434351a25121a064a993a853a8))).map Grid.toRows)
private def box17503_13_gram1680_run8 : Option (Grid 11) := box17503_13_gram1680_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1680_run8_eq : (box17503_13_gram1680_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a1a2512130321032a993a8429692a3a9434351a25121a064a993a853a8)) = box17503_13_gram1680_run8 := by decide +kernel

private def box17503_13_gram1680_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1680_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a1a2512130321032a993a84296))).map Grid.toRows)
private def box17503_13_gram1680_run16 : Option (Grid 11) := box17503_13_gram1680_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1680_run16_eq : (box17503_13_gram1680_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a1a2512130321032a993a84296)) = box17503_13_gram1680_run16 := by decide +kernel

private def box17503_13_gram1680_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1680_run16.bind (run row17503Orientation.signs 3 0x321032542154))).map Grid.toRows)
private def box17503_13_gram1680_run24 : Option (Grid 11) := box17503_13_gram1680_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1680_run24_eq : (box17503_13_gram1680_run16.bind (run row17503Orientation.signs 3 0x321032542154)) = box17503_13_gram1680_run24 := by decide +kernel

private theorem box17503_13_gram1680_run : box17503_13_gram1676_right.bind (run row17503Orientation.signs 27 0x321032542154429392a1a2512130321032a993a8429692a3a9434351a25121a064a993a853a851a891a451a4a94354a1a381a081a031) = box17503_13_gram1680_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032542154429392a1a2512130321032a993a8429692a3a9434351a25121a064a993a853a851a891a451a4a94354a1a381a081a031 box17503_13_gram1680_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032542154429392a1a2512130321032a993a8429692a3a9434351a25121a064a993a853a8 box17503_13_gram1680_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032542154429392a1a2512130321032a993a84296 box17503_13_gram1680_run16_eq (box17503_13_gram1680_run24_eq)))

def box17503_13_gram1680 : Tree 11 := .close 27 0x321032542154429392a1a2512130321032a993a8429692a3a9434351a25121a064a993a853a851a891a451a4a94354a1a381a081a031
private theorem box17503_13_gram1680_checked : box17503_13_gram1680.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1676_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1680_run (by decide +kernel)

def box17503_13_gram1676 : Tree 11 := .split 20 0xa2858295928595a893a882a54351a251a941215053a891a851a850a89543a3814381a08150818031 1 10 (144535717181143) box17503_13_gram1677 box17503_13_gram1680
private theorem box17503_13_gram1676_checked : box17503_13_gram1676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1668_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1676_run box17503_13_gram1676_left_eq box17503_13_gram1676_right_eq box17503_13_gram1677_checked box17503_13_gram1680_checked

def box17503_13_gram1668 : Tree 11 := .split 6 0x903193a854a1a94153a851a8 1 8 (188213684013902) box17503_13_gram1669 box17503_13_gram1676
private theorem box17503_13_gram1668_checked : box17503_13_gram1668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1660_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1668_run box17503_13_gram1668_left_eq box17503_13_gram1668_right_eq box17503_13_gram1669_checked box17503_13_gram1676_checked

def box17503_13_gram1660 : Tree 11 := .split 7 0x54a1519891a891a451a484a1a371 8 10 (-64079977208828) box17503_13_gram1661 box17503_13_gram1668
theorem box17503_13_gram1660_checked : box17503_13_gram1660.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1630_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1660_run box17503_13_gram1660_left_eq box17503_13_gram1660_right_eq box17503_13_gram1661_checked box17503_13_gram1668_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
