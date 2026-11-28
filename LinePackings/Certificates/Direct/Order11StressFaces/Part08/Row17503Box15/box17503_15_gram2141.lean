module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram2141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2140_left.bind (run row17503Orientation.signs 8 0x9381745187a59184918375a184a154a1))).map Grid.toRows)
private def box17503_15_gram2141_run0 : Option (Grid 11) := box17503_15_gram2141_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2141_run0_eq : (box17503_15_gram2140_left.bind (run row17503Orientation.signs 8 0x9381745187a59184918375a184a154a1)) = box17503_15_gram2141_run0 := by decide +kernel

private theorem box17503_15_gram2141_run : box17503_15_gram2140_left.bind (run row17503Orientation.signs 8 0x9381745187a59184918375a184a154a1) = box17503_15_gram2141_run0 :=
  box17503_15_gram2141_run0_eq

private def box17503_15_gram2141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2141_run0 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2141_left : Option (Grid 11) := box17503_15_gram2141_leftRows.map Grid.ofRows
private theorem box17503_15_gram2141_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2141_run0 0 0 8 10 (-16915968338578) false = box17503_15_gram2141_left := by decide +kernel

private def box17503_15_gram2141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2141_run0 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2141_right : Option (Grid 11) := box17503_15_gram2141_rightRows.map Grid.ofRows
private theorem box17503_15_gram2141_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2141_run0 0 0 8 10 (-16915968338578) true = box17503_15_gram2141_right := by decide +kernel

private def box17503_15_gram2142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2141_left.bind (run row17503Orientation.signs 2 0x87a19031))).map Grid.toRows)
private def box17503_15_gram2142_run0 : Option (Grid 11) := box17503_15_gram2142_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2142_run0_eq : (box17503_15_gram2141_left.bind (run row17503Orientation.signs 2 0x87a19031)) = box17503_15_gram2142_run0 := by decide +kernel

private theorem box17503_15_gram2142_run : box17503_15_gram2141_left.bind (run row17503Orientation.signs 2 0x87a19031) = box17503_15_gram2142_run0 :=
  box17503_15_gram2142_run0_eq

private def box17503_15_gram2142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2142_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2142_left : Option (Grid 11) := box17503_15_gram2142_leftRows.map Grid.ofRows
private theorem box17503_15_gram2142_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2142_run0 0 0 1 8 (189161105121101) false = box17503_15_gram2142_left := by decide +kernel

private def box17503_15_gram2142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2142_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2142_right : Option (Grid 11) := box17503_15_gram2142_rightRows.map Grid.ofRows
private theorem box17503_15_gram2142_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2142_run0 0 0 1 8 (189161105121101) true = box17503_15_gram2142_right := by decide +kernel

private def box17503_15_gram2143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2142_left.bind (run row17503Orientation.signs 8 0x93a8325491834251a94193a89183a941213093a8325491834251a94193a8a087918354a19381a94153a871a851a870a843989184918387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram2143_run0 : Option (Grid 11) := box17503_15_gram2143_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2143_run0_eq : (box17503_15_gram2142_left.bind (run row17503Orientation.signs 8 0x93a8325491834251a94193a89183a941213093a8325491834251a94193a8a087918354a19381a94153a871a851a870a843989184918387a184a1a38193814381a0818031)) = box17503_15_gram2143_run0 := by decide +kernel

private def box17503_15_gram2143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2143_run0.bind (run row17503Orientation.signs 8 0x93a8325491834251a94193a89183a941213093a8325491834251a94193a8a087918354a19381a94153a871a851a870a843989184))).map Grid.toRows)
private def box17503_15_gram2143_run8 : Option (Grid 11) := box17503_15_gram2143_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2143_run8_eq : (box17503_15_gram2143_run0.bind (run row17503Orientation.signs 8 0x93a8325491834251a94193a89183a941213093a8325491834251a94193a8a087918354a19381a94153a871a851a870a843989184)) = box17503_15_gram2143_run8 := by decide +kernel

private def box17503_15_gram2143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2143_run8.bind (run row17503Orientation.signs 8 0x93a8325491834251a94193a89183a941213093a8325491834251a94193a8a087918354a1))).map Grid.toRows)
private def box17503_15_gram2143_run16 : Option (Grid 11) := box17503_15_gram2143_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2143_run16_eq : (box17503_15_gram2143_run8.bind (run row17503Orientation.signs 8 0x93a8325491834251a94193a89183a941213093a8325491834251a94193a8a087918354a1)) = box17503_15_gram2143_run16 := by decide +kernel

private def box17503_15_gram2143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2143_run16.bind (run row17503Orientation.signs 8 0x93a8325491834251a94193a89183a941213093a8))).map Grid.toRows)
private def box17503_15_gram2143_run24 : Option (Grid 11) := box17503_15_gram2143_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2143_run24_eq : (box17503_15_gram2143_run16.bind (run row17503Orientation.signs 8 0x93a8325491834251a94193a89183a941213093a8)) = box17503_15_gram2143_run24 := by decide +kernel

private def box17503_15_gram2143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2143_run24.bind (run row17503Orientation.signs 2 0x93a83254))).map Grid.toRows)
private def box17503_15_gram2143_run32 : Option (Grid 11) := box17503_15_gram2143_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2143_run32_eq : (box17503_15_gram2143_run24.bind (run row17503Orientation.signs 2 0x93a83254)) = box17503_15_gram2143_run32 := by decide +kernel

private theorem box17503_15_gram2143_run : box17503_15_gram2142_left.bind (run row17503Orientation.signs 34 0x93a8325491834251a94193a89183a941213093a8325491834251a94193a8a087918354a19381a94153a871a851a870a843989184918387a184a1a38193814381a0818031) = box17503_15_gram2143_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x93a8325491834251a94193a89183a941213093a8325491834251a94193a8a087918354a19381a94153a871a851a870a843989184918387a184a1a38193814381a0818031 box17503_15_gram2143_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x93a8325491834251a94193a89183a941213093a8325491834251a94193a8a087918354a19381a94153a871a851a870a843989184 box17503_15_gram2143_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x93a8325491834251a94193a89183a941213093a8325491834251a94193a8a087918354a1 box17503_15_gram2143_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8325491834251a94193a89183a941213093a8 box17503_15_gram2143_run24_eq (box17503_15_gram2143_run32_eq))))

private def box17503_15_gram2143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2143_run32 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram2143_left : Option (Grid 11) := box17503_15_gram2143_leftRows.map Grid.ofRows
private theorem box17503_15_gram2143_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2143_run32 0 0 1 10 (109005771662428) false = box17503_15_gram2143_left := by decide +kernel

private def box17503_15_gram2143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2143_run32 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram2143_right : Option (Grid 11) := box17503_15_gram2143_rightRows.map Grid.ofRows
private theorem box17503_15_gram2143_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2143_run32 0 0 1 10 (109005771662428) true = box17503_15_gram2143_right := by decide +kernel

private def box17503_15_gram2144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2143_left.bind (run row17503Orientation.signs 8 0x8094906292312130321021939183607232407296927697814381425192313240723093a871a851a870a8918487a184a154a140a1a981a381a081))).map Grid.toRows)
private def box17503_15_gram2144_run0 : Option (Grid 11) := box17503_15_gram2144_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2144_run0_eq : (box17503_15_gram2143_left.bind (run row17503Orientation.signs 8 0x8094906292312130321021939183607232407296927697814381425192313240723093a871a851a870a8918487a184a154a140a1a981a381a081)) = box17503_15_gram2144_run0 := by decide +kernel

private def box17503_15_gram2144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2144_run0.bind (run row17503Orientation.signs 8 0x8094906292312130321021939183607232407296927697814381425192313240723093a871a851a870a8))).map Grid.toRows)
private def box17503_15_gram2144_run8 : Option (Grid 11) := box17503_15_gram2144_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2144_run8_eq : (box17503_15_gram2144_run0.bind (run row17503Orientation.signs 8 0x8094906292312130321021939183607232407296927697814381425192313240723093a871a851a870a8)) = box17503_15_gram2144_run8 := by decide +kernel

private def box17503_15_gram2144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2144_run8.bind (run row17503Orientation.signs 8 0x8094906292312130321021939183607232407296927697814381))).map Grid.toRows)
private def box17503_15_gram2144_run16 : Option (Grid 11) := box17503_15_gram2144_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2144_run16_eq : (box17503_15_gram2144_run8.bind (run row17503Orientation.signs 8 0x8094906292312130321021939183607232407296927697814381)) = box17503_15_gram2144_run16 := by decide +kernel

private def box17503_15_gram2144_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2144_run16.bind (run row17503Orientation.signs 5 0x80949062923121303210))).map Grid.toRows)
private def box17503_15_gram2144_run24 : Option (Grid 11) := box17503_15_gram2144_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2144_run24_eq : (box17503_15_gram2144_run16.bind (run row17503Orientation.signs 5 0x80949062923121303210)) = box17503_15_gram2144_run24 := by decide +kernel

private theorem box17503_15_gram2144_run : box17503_15_gram2143_left.bind (run row17503Orientation.signs 29 0x8094906292312130321021939183607232407296927697814381425192313240723093a871a851a870a8918487a184a154a140a1a981a381a081) = box17503_15_gram2144_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8094906292312130321021939183607232407296927697814381425192313240723093a871a851a870a8918487a184a154a140a1a981a381a081 box17503_15_gram2144_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8094906292312130321021939183607232407296927697814381425192313240723093a871a851a870a8 box17503_15_gram2144_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8094906292312130321021939183607232407296927697814381 box17503_15_gram2144_run16_eq (box17503_15_gram2144_run24_eq)))

def box17503_15_gram2144 : Tree 11 := .close 29 0x8094906292312130321021939183607232407296927697814381425192313240723093a871a851a870a8918487a184a154a140a1a981a381a081
private theorem box17503_15_gram2144_checked : box17503_15_gram2144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2143_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2144_run (by decide +kernel)

private def box17503_15_gram2145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2143_right.bind (run row17503Orientation.signs 8 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a94192313240213097a89183a9814251a9413240213093a83254918354a143814251a941213093a853a851a8439891843254918384a174a154a140a1a3814251a9412130))).map Grid.toRows)
private def box17503_15_gram2145_run0 : Option (Grid 11) := box17503_15_gram2145_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2145_run0_eq : (box17503_15_gram2143_right.bind (run row17503Orientation.signs 8 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a94192313240213097a89183a9814251a9413240213093a83254918354a143814251a941213093a853a851a8439891843254918384a174a154a140a1a3814251a9412130)) = box17503_15_gram2145_run0 := by decide +kernel

private def box17503_15_gram2145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2145_run0.bind (run row17503Orientation.signs 8 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a94192313240213097a89183a9814251a9413240213093a83254918354a143814251a941213093a853a851a84398918432549183))).map Grid.toRows)
private def box17503_15_gram2145_run8 : Option (Grid 11) := box17503_15_gram2145_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2145_run8_eq : (box17503_15_gram2145_run0.bind (run row17503Orientation.signs 8 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a94192313240213097a89183a9814251a9413240213093a83254918354a143814251a941213093a853a851a84398918432549183)) = box17503_15_gram2145_run8 := by decide +kernel

private def box17503_15_gram2145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2145_run8.bind (run row17503Orientation.signs 8 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a94192313240213097a89183a9814251a9413240213093a83254918354a143814251a941))).map Grid.toRows)
private def box17503_15_gram2145_run16 : Option (Grid 11) := box17503_15_gram2145_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2145_run16_eq : (box17503_15_gram2145_run8.bind (run row17503Orientation.signs 8 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a94192313240213097a89183a9814251a9413240213093a83254918354a143814251a941)) = box17503_15_gram2145_run16 := by decide +kernel

private def box17503_15_gram2145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2145_run16.bind (run row17503Orientation.signs 8 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a94192313240213097a89183a9814251a9413240))).map Grid.toRows)
private def box17503_15_gram2145_run24 : Option (Grid 11) := box17503_15_gram2145_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2145_run24_eq : (box17503_15_gram2145_run16.bind (run row17503Orientation.signs 8 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a94192313240213097a89183a9814251a9413240)) = box17503_15_gram2145_run24 := by decide +kernel

private def box17503_15_gram2145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2145_run24.bind (run row17503Orientation.signs 8 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a9419231))).map Grid.toRows)
private def box17503_15_gram2145_run32 : Option (Grid 11) := box17503_15_gram2145_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2145_run32_eq : (box17503_15_gram2145_run24.bind (run row17503Orientation.signs 8 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a9419231)) = box17503_15_gram2145_run32 := by decide +kernel

private def box17503_15_gram2145_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2145_run32.bind (run row17503Orientation.signs 8 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240))).map Grid.toRows)
private def box17503_15_gram2145_run40 : Option (Grid 11) := box17503_15_gram2145_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2145_run40_eq : (box17503_15_gram2145_run32.bind (run row17503Orientation.signs 8 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240)) = box17503_15_gram2145_run40 := by decide +kernel

private def box17503_15_gram2145_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2145_run40.bind (run row17503Orientation.signs 8 0x8410409890629231849090a8907697a491a46072a941))).map Grid.toRows)
private def box17503_15_gram2145_run48 : Option (Grid 11) := box17503_15_gram2145_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2145_run48_eq : (box17503_15_gram2145_run40.bind (run row17503Orientation.signs 8 0x8410409890629231849090a8907697a491a46072a941)) = box17503_15_gram2145_run48 := by decide +kernel

private def box17503_15_gram2145_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2145_run48.bind (run row17503Orientation.signs 3 0x841040989062))).map Grid.toRows)
private def box17503_15_gram2145_run56 : Option (Grid 11) := box17503_15_gram2145_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2145_run56_eq : (box17503_15_gram2145_run48.bind (run row17503Orientation.signs 3 0x841040989062)) = box17503_15_gram2145_run56 := by decide +kernel

private theorem box17503_15_gram2145_run : box17503_15_gram2143_right.bind (run row17503Orientation.signs 59 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a94192313240213097a89183a9814251a9413240213093a83254918354a143814251a941213093a853a851a8439891843254918384a174a154a140a1a3814251a9412130) = box17503_15_gram2145_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a94192313240213097a89183a9814251a9413240213093a83254918354a143814251a941213093a853a851a8439891843254918384a174a154a140a1a3814251a9412130 box17503_15_gram2145_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a94192313240213097a89183a9814251a9413240213093a83254918354a143814251a941213093a853a851a84398918432549183 box17503_15_gram2145_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a94192313240213097a89183a9814251a9413240213093a83254918354a143814251a941 box17503_15_gram2145_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a94192313240213097a89183a9814251a9413240 box17503_15_gram2145_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a9419231 box17503_15_gram2145_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240 box17503_15_gram2145_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x8410409890629231849090a8907697a491a46072a941 box17503_15_gram2145_run48_eq (box17503_15_gram2145_run56_eq)))))))

def box17503_15_gram2145 : Tree 11 := .close 59 0x8410409890629231849090a8907697a491a46072a941a9802130729690769183607292313240213097a893a87296a9814251a94192313240213097a89183a9814251a9413240213093a83254918354a143814251a941213093a853a851a8439891843254918384a174a154a140a1a3814251a9412130
private theorem box17503_15_gram2145_checked : box17503_15_gram2145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2143_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2145_run (by decide +kernel)

def box17503_15_gram2143 : Tree 11 := .split 34 0x93a8325491834251a94193a89183a941213093a8325491834251a94193a8a087918354a19381a94153a871a851a870a843989184918387a184a1a38193814381a0818031 1 10 (109005771662428) box17503_15_gram2144 box17503_15_gram2145
private theorem box17503_15_gram2143_checked : box17503_15_gram2143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2142_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2143_run box17503_15_gram2143_left_eq box17503_15_gram2143_right_eq box17503_15_gram2144_checked box17503_15_gram2145_checked

private def box17503_15_gram2146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2142_right.bind (run row17503Orientation.signs 8 0x918393a8a9419183938151a89184918384a1a3818031))).map Grid.toRows)
private def box17503_15_gram2146_run0 : Option (Grid 11) := box17503_15_gram2146_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2146_run0_eq : (box17503_15_gram2142_right.bind (run row17503Orientation.signs 8 0x918393a8a9419183938151a89184918384a1a3818031)) = box17503_15_gram2146_run0 := by decide +kernel

private def box17503_15_gram2146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2146_run0.bind (run row17503Orientation.signs 3 0x918393a8a941))).map Grid.toRows)
private def box17503_15_gram2146_run8 : Option (Grid 11) := box17503_15_gram2146_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2146_run8_eq : (box17503_15_gram2146_run0.bind (run row17503Orientation.signs 3 0x918393a8a941)) = box17503_15_gram2146_run8 := by decide +kernel

private theorem box17503_15_gram2146_run : box17503_15_gram2142_right.bind (run row17503Orientation.signs 11 0x918393a8a9419183938151a89184918384a1a3818031) = box17503_15_gram2146_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x918393a8a9419183938151a89184918384a1a3818031 box17503_15_gram2146_run0_eq (box17503_15_gram2146_run8_eq)

private def box17503_15_gram2146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2146_run8 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram2146_left : Option (Grid 11) := box17503_15_gram2146_leftRows.map Grid.ofRows
private theorem box17503_15_gram2146_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2146_run8 0 0 1 10 (109005771662428) false = box17503_15_gram2146_left := by decide +kernel

private def box17503_15_gram2146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2146_run8 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram2146_right : Option (Grid 11) := box17503_15_gram2146_rightRows.map Grid.ofRows
private theorem box17503_15_gram2146_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2146_run8 0 0 1 10 (109005771662428) true = box17503_15_gram2146_right := by decide +kernel

private def box17503_15_gram2147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2146_left.bind (run row17503Orientation.signs 8 0x97a891a891834251a9413240213093a891a891834251a9413240213093a891a84251a9414031324021303254918354a140a14381425193a853a891a851a84398a08787a184a154a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram2147_run0 : Option (Grid 11) := box17503_15_gram2147_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2147_run0_eq : (box17503_15_gram2146_left.bind (run row17503Orientation.signs 8 0x97a891a891834251a9413240213093a891a891834251a9413240213093a891a84251a9414031324021303254918354a140a14381425193a853a891a851a84398a08787a184a154a1a381a081a941)) = box17503_15_gram2147_run0 := by decide +kernel

private def box17503_15_gram2147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2147_run0.bind (run row17503Orientation.signs 8 0x97a891a891834251a9413240213093a891a891834251a9413240213093a891a84251a9414031324021303254918354a140a14381425193a853a891a851a8))).map Grid.toRows)
private def box17503_15_gram2147_run8 : Option (Grid 11) := box17503_15_gram2147_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2147_run8_eq : (box17503_15_gram2147_run0.bind (run row17503Orientation.signs 8 0x97a891a891834251a9413240213093a891a891834251a9413240213093a891a84251a9414031324021303254918354a140a14381425193a853a891a851a8)) = box17503_15_gram2147_run8 := by decide +kernel

private def box17503_15_gram2147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2147_run8.bind (run row17503Orientation.signs 8 0x97a891a891834251a9413240213093a891a891834251a9413240213093a891a84251a94140313240213032549183))).map Grid.toRows)
private def box17503_15_gram2147_run16 : Option (Grid 11) := box17503_15_gram2147_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2147_run16_eq : (box17503_15_gram2147_run8.bind (run row17503Orientation.signs 8 0x97a891a891834251a9413240213093a891a891834251a9413240213093a891a84251a94140313240213032549183)) = box17503_15_gram2147_run16 := by decide +kernel

private def box17503_15_gram2147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2147_run16.bind (run row17503Orientation.signs 8 0x97a891a891834251a9413240213093a891a891834251a9413240213093a8))).map Grid.toRows)
private def box17503_15_gram2147_run24 : Option (Grid 11) := box17503_15_gram2147_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2147_run24_eq : (box17503_15_gram2147_run16.bind (run row17503Orientation.signs 8 0x97a891a891834251a9413240213093a891a891834251a9413240213093a8)) = box17503_15_gram2147_run24 := by decide +kernel

private def box17503_15_gram2147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2147_run24.bind (run row17503Orientation.signs 7 0x97a891a891834251a94132402130))).map Grid.toRows)
private def box17503_15_gram2147_run32 : Option (Grid 11) := box17503_15_gram2147_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2147_run32_eq : (box17503_15_gram2147_run24.bind (run row17503Orientation.signs 7 0x97a891a891834251a94132402130)) = box17503_15_gram2147_run32 := by decide +kernel

private theorem box17503_15_gram2147_run : box17503_15_gram2146_left.bind (run row17503Orientation.signs 39 0x97a891a891834251a9413240213093a891a891834251a9413240213093a891a84251a9414031324021303254918354a140a14381425193a853a891a851a84398a08787a184a154a1a381a081a941) = box17503_15_gram2147_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x97a891a891834251a9413240213093a891a891834251a9413240213093a891a84251a9414031324021303254918354a140a14381425193a853a891a851a84398a08787a184a154a1a381a081a941 box17503_15_gram2147_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x97a891a891834251a9413240213093a891a891834251a9413240213093a891a84251a9414031324021303254918354a140a14381425193a853a891a851a8 box17503_15_gram2147_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x97a891a891834251a9413240213093a891a891834251a9413240213093a891a84251a94140313240213032549183 box17503_15_gram2147_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x97a891a891834251a9413240213093a891a891834251a9413240213093a8 box17503_15_gram2147_run24_eq (box17503_15_gram2147_run32_eq))))

private def box17503_15_gram2147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2147_run32 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2147_left : Option (Grid 11) := box17503_15_gram2147_leftRows.map Grid.ofRows
private theorem box17503_15_gram2147_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2147_run32 0 0 8 10 (-23055288560168) false = box17503_15_gram2147_left := by decide +kernel

private def box17503_15_gram2147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2147_run32 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2147_right : Option (Grid 11) := box17503_15_gram2147_rightRows.map Grid.ofRows
private theorem box17503_15_gram2147_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2147_run32 0 0 8 10 (-23055288560168) true = box17503_15_gram2147_right := by decide +kernel

private def box17503_15_gram2148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2147_left.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a87296607292a1a271a251a94140313240213072963254918354a192a14381a2514251a941213097a893a853a891a851a870a884a1a381a9413240))).map Grid.toRows)
private def box17503_15_gram2148_run0 : Option (Grid 11) := box17503_15_gram2148_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2148_run0_eq : (box17503_15_gram2147_left.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a87296607292a1a271a251a94140313240213072963254918354a192a14381a2514251a941213097a893a853a891a851a870a884a1a381a9413240)) = box17503_15_gram2148_run0 := by decide +kernel

private def box17503_15_gram2148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2148_run0.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a87296607292a1a271a251a94140313240213072963254918354a192a14381a2514251a941213097a893a8))).map Grid.toRows)
private def box17503_15_gram2148_run8 : Option (Grid 11) := box17503_15_gram2148_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2148_run8_eq : (box17503_15_gram2148_run0.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a87296607292a1a271a251a94140313240213072963254918354a192a14381a2514251a941213097a893a8)) = box17503_15_gram2148_run8 := by decide +kernel

private def box17503_15_gram2148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2148_run8.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a87296607292a1a271a251a94140313240213072963254918354a1))).map Grid.toRows)
private def box17503_15_gram2148_run16 : Option (Grid 11) := box17503_15_gram2148_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2148_run16_eq : (box17503_15_gram2148_run8.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a87296607292a1a271a251a94140313240213072963254918354a1)) = box17503_15_gram2148_run16 := by decide +kernel

private def box17503_15_gram2148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2148_run16.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a87296607292a1a271a251))).map Grid.toRows)
private def box17503_15_gram2148_run24 : Option (Grid 11) := box17503_15_gram2148_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2148_run24_eq : (box17503_15_gram2148_run16.bind (run row17503Orientation.signs 8 0x43104098906292a1a271a251a941213091a87296607292a1a271a251)) = box17503_15_gram2148_run24 := by decide +kernel

private def box17503_15_gram2148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2148_run24.bind (run row17503Orientation.signs 6 0x43104098906292a1a271a251))).map Grid.toRows)
private def box17503_15_gram2148_run32 : Option (Grid 11) := box17503_15_gram2148_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2148_run32_eq : (box17503_15_gram2148_run24.bind (run row17503Orientation.signs 6 0x43104098906292a1a271a251)) = box17503_15_gram2148_run32 := by decide +kernel

private theorem box17503_15_gram2148_run : box17503_15_gram2147_left.bind (run row17503Orientation.signs 38 0x43104098906292a1a271a251a941213091a87296607292a1a271a251a94140313240213072963254918354a192a14381a2514251a941213097a893a853a891a851a870a884a1a381a9413240) = box17503_15_gram2148_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x43104098906292a1a271a251a941213091a87296607292a1a271a251a94140313240213072963254918354a192a14381a2514251a941213097a893a853a891a851a870a884a1a381a9413240 box17503_15_gram2148_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x43104098906292a1a271a251a941213091a87296607292a1a271a251a94140313240213072963254918354a192a14381a2514251a941213097a893a8 box17503_15_gram2148_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x43104098906292a1a271a251a941213091a87296607292a1a271a251a94140313240213072963254918354a1 box17503_15_gram2148_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x43104098906292a1a271a251a941213091a87296607292a1a271a251 box17503_15_gram2148_run24_eq (box17503_15_gram2148_run32_eq))))

def box17503_15_gram2148 : Tree 11 := .close 38 0x43104098906292a1a271a251a941213091a87296607292a1a271a251a94140313240213072963254918354a192a14381a2514251a941213097a893a853a891a851a870a884a1a381a9413240
private theorem box17503_15_gram2148_checked : box17503_15_gram2148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2147_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2148_run (by decide +kernel)

private def box17503_15_gram2149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2147_right.bind (run row17503Orientation.signs 8 0x906292313240213060a991a890a8a69792769076325460724251a94197a853a891a851a870a8729687a140a1a981a081a941923132402130))).map Grid.toRows)
private def box17503_15_gram2149_run0 : Option (Grid 11) := box17503_15_gram2149_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2149_run0_eq : (box17503_15_gram2147_right.bind (run row17503Orientation.signs 8 0x906292313240213060a991a890a8a69792769076325460724251a94197a853a891a851a870a8729687a140a1a981a081a941923132402130)) = box17503_15_gram2149_run0 := by decide +kernel

private def box17503_15_gram2149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2149_run0.bind (run row17503Orientation.signs 8 0x906292313240213060a991a890a8a69792769076325460724251a94197a853a891a851a870a87296))).map Grid.toRows)
private def box17503_15_gram2149_run8 : Option (Grid 11) := box17503_15_gram2149_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2149_run8_eq : (box17503_15_gram2149_run0.bind (run row17503Orientation.signs 8 0x906292313240213060a991a890a8a69792769076325460724251a94197a853a891a851a870a87296)) = box17503_15_gram2149_run8 := by decide +kernel

private def box17503_15_gram2149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2149_run8.bind (run row17503Orientation.signs 8 0x906292313240213060a991a890a8a6979276907632546072))).map Grid.toRows)
private def box17503_15_gram2149_run16 : Option (Grid 11) := box17503_15_gram2149_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2149_run16_eq : (box17503_15_gram2149_run8.bind (run row17503Orientation.signs 8 0x906292313240213060a991a890a8a6979276907632546072)) = box17503_15_gram2149_run16 := by decide +kernel

private def box17503_15_gram2149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2149_run16.bind (run row17503Orientation.signs 4 0x9062923132402130))).map Grid.toRows)
private def box17503_15_gram2149_run24 : Option (Grid 11) := box17503_15_gram2149_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2149_run24_eq : (box17503_15_gram2149_run16.bind (run row17503Orientation.signs 4 0x9062923132402130)) = box17503_15_gram2149_run24 := by decide +kernel

private theorem box17503_15_gram2149_run : box17503_15_gram2147_right.bind (run row17503Orientation.signs 28 0x906292313240213060a991a890a8a69792769076325460724251a94197a853a891a851a870a8729687a140a1a981a081a941923132402130) = box17503_15_gram2149_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x906292313240213060a991a890a8a69792769076325460724251a94197a853a891a851a870a8729687a140a1a981a081a941923132402130 box17503_15_gram2149_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x906292313240213060a991a890a8a69792769076325460724251a94197a853a891a851a870a87296 box17503_15_gram2149_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x906292313240213060a991a890a8a6979276907632546072 box17503_15_gram2149_run16_eq (box17503_15_gram2149_run24_eq)))

def box17503_15_gram2149 : Tree 11 := .close 28 0x906292313240213060a991a890a8a69792769076325460724251a94197a853a891a851a870a8729687a140a1a981a081a941923132402130
private theorem box17503_15_gram2149_checked : box17503_15_gram2149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2147_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2149_run (by decide +kernel)

def box17503_15_gram2147 : Tree 11 := .split 39 0x97a891a891834251a9413240213093a891a891834251a9413240213093a891a84251a9414031324021303254918354a140a14381425193a853a891a851a84398a08787a184a154a1a381a081a941 8 10 (-23055288560168) box17503_15_gram2148 box17503_15_gram2149
private theorem box17503_15_gram2147_checked : box17503_15_gram2147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2146_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2147_run box17503_15_gram2147_left_eq box17503_15_gram2147_right_eq box17503_15_gram2148_checked box17503_15_gram2149_checked

private def box17503_15_gram2150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2146_right.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a143814251a94193a853a891a851a8439884a154a140a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram2150_run0 : Option (Grid 11) := box17503_15_gram2150_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2150_run0_eq : (box17503_15_gram2146_right.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a143814251a94193a853a891a851a8439884a154a140a1a381a081a941)) = box17503_15_gram2150_run0 := by decide +kernel

private def box17503_15_gram2150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2150_run0.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a143814251a94193a853a891a8))).map Grid.toRows)
private def box17503_15_gram2150_run8 : Option (Grid 11) := box17503_15_gram2150_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2150_run8_eq : (box17503_15_gram2150_run0.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a143814251a94193a853a891a8)) = box17503_15_gram2150_run8 := by decide +kernel

private def box17503_15_gram2150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2150_run8.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254))).map Grid.toRows)
private def box17503_15_gram2150_run16 : Option (Grid 11) := box17503_15_gram2150_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2150_run16_eq : (box17503_15_gram2150_run8.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254)) = box17503_15_gram2150_run16 := by decide +kernel

private def box17503_15_gram2150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2150_run16.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a891a8325491834251a941213093a891a8))).map Grid.toRows)
private def box17503_15_gram2150_run24 : Option (Grid 11) := box17503_15_gram2150_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2150_run24_eq : (box17503_15_gram2150_run16.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a891a8325491834251a941213093a891a8)) = box17503_15_gram2150_run24 := by decide +kernel

private def box17503_15_gram2150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2150_run24.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a8))).map Grid.toRows)
private def box17503_15_gram2150_run32 : Option (Grid 11) := box17503_15_gram2150_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2150_run32_eq : (box17503_15_gram2150_run24.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a8)) = box17503_15_gram2150_run32 := by decide +kernel

private def box17503_15_gram2150_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2150_run32.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a941))).map Grid.toRows)
private def box17503_15_gram2150_run40 : Option (Grid 11) := box17503_15_gram2150_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2150_run40_eq : (box17503_15_gram2150_run32.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a941)) = box17503_15_gram2150_run40 := by decide +kernel

private def box17503_15_gram2150_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2150_run40.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a8))).map Grid.toRows)
private def box17503_15_gram2150_run48 : Option (Grid 11) := box17503_15_gram2150_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2150_run48_eq : (box17503_15_gram2150_run40.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a8)) = box17503_15_gram2150_run48 := by decide +kernel

private def box17503_15_gram2150_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2150_run48.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941))).map Grid.toRows)
private def box17503_15_gram2150_run56 : Option (Grid 11) := box17503_15_gram2150_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2150_run56_eq : (box17503_15_gram2150_run48.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941)) = box17503_15_gram2150_run56 := by decide +kernel

private def box17503_15_gram2150_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2150_run56.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a8))).map Grid.toRows)
private def box17503_15_gram2150_run64 : Option (Grid 11) := box17503_15_gram2150_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2150_run64_eq : (box17503_15_gram2150_run56.bind (run row17503Orientation.signs 8 0x93a891a891834251a941213093a891a89183a941324093a891a8)) = box17503_15_gram2150_run64 := by decide +kernel

private def box17503_15_gram2150_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2150_run64.bind (run row17503Orientation.signs 5 0x93a891a891834251a941))).map Grid.toRows)
private def box17503_15_gram2150_run72 : Option (Grid 11) := box17503_15_gram2150_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2150_run72_eq : (box17503_15_gram2150_run64.bind (run row17503Orientation.signs 5 0x93a891a891834251a941)) = box17503_15_gram2150_run72 := by decide +kernel

private theorem box17503_15_gram2150_run : box17503_15_gram2146_right.bind (run row17503Orientation.signs 77 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a143814251a94193a853a891a851a8439884a154a140a1a381a081a941) = box17503_15_gram2150_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a143814251a94193a853a891a851a8439884a154a140a1a381a081a941 box17503_15_gram2150_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a143814251a94193a853a891a8 box17503_15_gram2150_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254 box17503_15_gram2150_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a891a8325491834251a941213093a891a8 box17503_15_gram2150_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a8 box17503_15_gram2150_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a941 box17503_15_gram2150_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a8 box17503_15_gram2150_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941 box17503_15_gram2150_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x93a891a891834251a941213093a891a89183a941324093a891a8 box17503_15_gram2150_run64_eq (box17503_15_gram2150_run72_eq)))))))))

private def box17503_15_gram2150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2150_run72 0 0 8 10 (-23055288560168) false).map Grid.toRows)
private def box17503_15_gram2150_left : Option (Grid 11) := box17503_15_gram2150_leftRows.map Grid.ofRows
private theorem box17503_15_gram2150_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2150_run72 0 0 8 10 (-23055288560168) false = box17503_15_gram2150_left := by decide +kernel

private def box17503_15_gram2150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2150_run72 0 0 8 10 (-23055288560168) true).map Grid.toRows)
private def box17503_15_gram2150_right : Option (Grid 11) := box17503_15_gram2150_rightRows.map Grid.ofRows
private theorem box17503_15_gram2150_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2150_run72 0 0 8 10 (-23055288560168) true = box17503_15_gram2150_right := by decide +kernel

private def box17503_15_gram2151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2150_left.bind (run row17503Orientation.signs 8 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a872969183607292a1a2514251a9413240213097a893a891a872963254918354a192a14381a2514251a941213097a893a853a891a851a870a8918384a140a1a381a081a9413240))).map Grid.toRows)
private def box17503_15_gram2151_run0 : Option (Grid 11) := box17503_15_gram2151_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2151_run0_eq : (box17503_15_gram2150_left.bind (run row17503Orientation.signs 8 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a872969183607292a1a2514251a9413240213097a893a891a872963254918354a192a14381a2514251a941213097a893a853a891a851a870a8918384a140a1a381a081a9413240)) = box17503_15_gram2151_run0 := by decide +kernel

private def box17503_15_gram2151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2151_run0.bind (run row17503Orientation.signs 8 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a872969183607292a1a2514251a9413240213097a893a891a872963254918354a192a14381a2514251a941213097a893a853a891a851a8))).map Grid.toRows)
private def box17503_15_gram2151_run8 : Option (Grid 11) := box17503_15_gram2151_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2151_run8_eq : (box17503_15_gram2151_run0.bind (run row17503Orientation.signs 8 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a872969183607292a1a2514251a9413240213097a893a891a872963254918354a192a14381a2514251a941213097a893a853a891a851a8)) = box17503_15_gram2151_run8 := by decide +kernel

private def box17503_15_gram2151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2151_run8.bind (run row17503Orientation.signs 8 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a872969183607292a1a2514251a9413240213097a893a891a872963254918354a192a14381a251))).map Grid.toRows)
private def box17503_15_gram2151_run16 : Option (Grid 11) := box17503_15_gram2151_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2151_run16_eq : (box17503_15_gram2151_run8.bind (run row17503Orientation.signs 8 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a872969183607292a1a2514251a9413240213097a893a891a872963254918354a192a14381a251)) = box17503_15_gram2151_run16 := by decide +kernel

private def box17503_15_gram2151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2151_run16.bind (run row17503Orientation.signs 8 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a872969183607292a1a2514251a9413240213097a893a8))).map Grid.toRows)
private def box17503_15_gram2151_run24 : Option (Grid 11) := box17503_15_gram2151_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2151_run24_eq : (box17503_15_gram2151_run16.bind (run row17503Orientation.signs 8 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a872969183607292a1a2514251a9413240213097a893a8)) = box17503_15_gram2151_run24 := by decide +kernel

private def box17503_15_gram2151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2151_run24.bind (run row17503Orientation.signs 8 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a8729691836072))).map Grid.toRows)
private def box17503_15_gram2151_run32 : Option (Grid 11) := box17503_15_gram2151_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2151_run32_eq : (box17503_15_gram2151_run24.bind (run row17503Orientation.signs 8 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a8729691836072)) = box17503_15_gram2151_run32 := by decide +kernel

private def box17503_15_gram2151_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2151_run32.bind (run row17503Orientation.signs 8 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251))).map Grid.toRows)
private def box17503_15_gram2151_run40 : Option (Grid 11) := box17503_15_gram2151_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2151_run40_eq : (box17503_15_gram2151_run32.bind (run row17503Orientation.signs 8 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251)) = box17503_15_gram2151_run40 := by decide +kernel

private def box17503_15_gram2151_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2151_run40.bind (run row17503Orientation.signs 8 0x3190938090a891a4906292a1a271a251a941a9809180))).map Grid.toRows)
private def box17503_15_gram2151_run48 : Option (Grid 11) := box17503_15_gram2151_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2151_run48_eq : (box17503_15_gram2151_run40.bind (run row17503Orientation.signs 8 0x3190938090a891a4906292a1a271a251a941a9809180)) = box17503_15_gram2151_run48 := by decide +kernel

private def box17503_15_gram2151_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2151_run48.bind (run row17503Orientation.signs 3 0x3190938090a8))).map Grid.toRows)
private def box17503_15_gram2151_run56 : Option (Grid 11) := box17503_15_gram2151_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2151_run56_eq : (box17503_15_gram2151_run48.bind (run row17503Orientation.signs 3 0x3190938090a8)) = box17503_15_gram2151_run56 := by decide +kernel

private theorem box17503_15_gram2151_run : box17503_15_gram2150_left.bind (run row17503Orientation.signs 59 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a872969183607292a1a2514251a9413240213097a893a891a872963254918354a192a14381a2514251a941213097a893a853a891a851a870a8918384a140a1a381a081a9413240) = box17503_15_gram2151_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a872969183607292a1a2514251a9413240213097a893a891a872963254918354a192a14381a2514251a941213097a893a853a891a851a870a8918384a140a1a381a081a9413240 box17503_15_gram2151_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a872969183607292a1a2514251a9413240213097a893a891a872963254918354a192a14381a2514251a941213097a893a853a891a851a8 box17503_15_gram2151_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a872969183607292a1a2514251a9413240213097a893a891a872963254918354a192a14381a251 box17503_15_gram2151_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a872969183607292a1a2514251a9413240213097a893a8 box17503_15_gram2151_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a8729691836072 box17503_15_gram2151_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251 box17503_15_gram2151_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x3190938090a891a4906292a1a271a251a941a9809180 box17503_15_gram2151_run48_eq (box17503_15_gram2151_run56_eq)))))))

def box17503_15_gram2151 : Tree 11 := .close 59 0x3190938090a891a4906292a1a271a251a941a9809180213091a890a872966072906292a1a251a9413240213097a891a872969183607292a1a2514251a9413240213097a893a891a872963254918354a192a14381a2514251a941213097a893a853a891a851a870a8918384a140a1a381a081a9413240
private theorem box17503_15_gram2151_checked : box17503_15_gram2151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2150_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2151_run (by decide +kernel)

private def box17503_15_gram2152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2150_right.bind (run row17503Orientation.signs 8 0x90629231213060a991a890a8a69790766072a981a94132407296918392a1a2514251403197a893a891a851a870a8439887a184a1a981a381a081))).map Grid.toRows)
private def box17503_15_gram2152_run0 : Option (Grid 11) := box17503_15_gram2152_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2152_run0_eq : (box17503_15_gram2150_right.bind (run row17503Orientation.signs 8 0x90629231213060a991a890a8a69790766072a981a94132407296918392a1a2514251403197a893a891a851a870a8439887a184a1a981a381a081)) = box17503_15_gram2152_run0 := by decide +kernel

private def box17503_15_gram2152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2152_run0.bind (run row17503Orientation.signs 8 0x90629231213060a991a890a8a69790766072a981a94132407296918392a1a2514251403197a893a891a8))).map Grid.toRows)
private def box17503_15_gram2152_run8 : Option (Grid 11) := box17503_15_gram2152_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2152_run8_eq : (box17503_15_gram2152_run0.bind (run row17503Orientation.signs 8 0x90629231213060a991a890a8a69790766072a981a94132407296918392a1a2514251403197a893a891a8)) = box17503_15_gram2152_run8 := by decide +kernel

private def box17503_15_gram2152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2152_run8.bind (run row17503Orientation.signs 8 0x90629231213060a991a890a8a69790766072a981a94132407296))).map Grid.toRows)
private def box17503_15_gram2152_run16 : Option (Grid 11) := box17503_15_gram2152_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2152_run16_eq : (box17503_15_gram2152_run8.bind (run row17503Orientation.signs 8 0x90629231213060a991a890a8a69790766072a981a94132407296)) = box17503_15_gram2152_run16 := by decide +kernel

private def box17503_15_gram2152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2152_run16.bind (run row17503Orientation.signs 5 0x90629231213060a991a8))).map Grid.toRows)
private def box17503_15_gram2152_run24 : Option (Grid 11) := box17503_15_gram2152_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2152_run24_eq : (box17503_15_gram2152_run16.bind (run row17503Orientation.signs 5 0x90629231213060a991a8)) = box17503_15_gram2152_run24 := by decide +kernel

private theorem box17503_15_gram2152_run : box17503_15_gram2150_right.bind (run row17503Orientation.signs 29 0x90629231213060a991a890a8a69790766072a981a94132407296918392a1a2514251403197a893a891a851a870a8439887a184a1a981a381a081) = box17503_15_gram2152_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90629231213060a991a890a8a69790766072a981a94132407296918392a1a2514251403197a893a891a851a870a8439887a184a1a981a381a081 box17503_15_gram2152_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90629231213060a991a890a8a69790766072a981a94132407296918392a1a2514251403197a893a891a8 box17503_15_gram2152_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90629231213060a991a890a8a69790766072a981a94132407296 box17503_15_gram2152_run16_eq (box17503_15_gram2152_run24_eq)))

def box17503_15_gram2152 : Tree 11 := .close 29 0x90629231213060a991a890a8a69790766072a981a94132407296918392a1a2514251403197a893a891a851a870a8439887a184a1a981a381a081
private theorem box17503_15_gram2152_checked : box17503_15_gram2152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2150_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2152_run (by decide +kernel)

def box17503_15_gram2150 : Tree 11 := .split 77 0x93a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a891834251a941213093a891a89183a941324093a891a89183a94193a891a8325491834251a941213093a891a8325491834251a941213093a891a8325491834251a941213093a891a83254918354a143814251a94193a853a891a851a8439884a154a140a1a381a081a941 8 10 (-23055288560168) box17503_15_gram2151 box17503_15_gram2152
private theorem box17503_15_gram2150_checked : box17503_15_gram2150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2146_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2150_run box17503_15_gram2150_left_eq box17503_15_gram2150_right_eq box17503_15_gram2151_checked box17503_15_gram2152_checked

def box17503_15_gram2146 : Tree 11 := .split 11 0x918393a8a9419183938151a89184918384a1a3818031 1 10 (109005771662428) box17503_15_gram2147 box17503_15_gram2150
private theorem box17503_15_gram2146_checked : box17503_15_gram2146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2142_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2146_run box17503_15_gram2146_left_eq box17503_15_gram2146_right_eq box17503_15_gram2147_checked box17503_15_gram2150_checked

def box17503_15_gram2142 : Tree 11 := .split 2 0x87a19031 1 8 (189161105121101) box17503_15_gram2143 box17503_15_gram2146
private theorem box17503_15_gram2142_checked : box17503_15_gram2142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2141_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2142_run box17503_15_gram2142_left_eq box17503_15_gram2142_right_eq box17503_15_gram2143_checked box17503_15_gram2146_checked

private def box17503_15_gram2153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2141_right.bind (run row17503Orientation.signs 8 0x918393819183938153a8a2859184918387a184a1a3819031))).map Grid.toRows)
private def box17503_15_gram2153_run0 : Option (Grid 11) := box17503_15_gram2153_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2153_run0_eq : (box17503_15_gram2141_right.bind (run row17503Orientation.signs 8 0x918393819183938153a8a2859184918387a184a1a3819031)) = box17503_15_gram2153_run0 := by decide +kernel

private def box17503_15_gram2153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2153_run0.bind (run row17503Orientation.signs 4 0x9183938191839381))).map Grid.toRows)
private def box17503_15_gram2153_run8 : Option (Grid 11) := box17503_15_gram2153_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2153_run8_eq : (box17503_15_gram2153_run0.bind (run row17503Orientation.signs 4 0x9183938191839381)) = box17503_15_gram2153_run8 := by decide +kernel

private theorem box17503_15_gram2153_run : box17503_15_gram2141_right.bind (run row17503Orientation.signs 12 0x918393819183938153a8a2859184918387a184a1a3819031) = box17503_15_gram2153_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x918393819183938153a8a2859184918387a184a1a3819031 box17503_15_gram2153_run0_eq (box17503_15_gram2153_run8_eq)

private def box17503_15_gram2153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2153_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2153_left : Option (Grid 11) := box17503_15_gram2153_leftRows.map Grid.ofRows
private theorem box17503_15_gram2153_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2153_run8 0 0 1 8 (189161105121101) false = box17503_15_gram2153_left := by decide +kernel

private def box17503_15_gram2153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2153_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2153_right : Option (Grid 11) := box17503_15_gram2153_rightRows.map Grid.ofRows
private theorem box17503_15_gram2153_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2153_run8 0 0 1 8 (189161105121101) true = box17503_15_gram2153_right := by decide +kernel

private def box17503_15_gram2154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2153_left.bind (run row17503Orientation.signs 8 0x40989076607297629781923121a0723021307296927632a5a28591839781938192317031403182a021a0a380a25032507230213093a853a871a870a850a84398a387a08732a59184918387a184a1a38193814381a081a9418031))).map Grid.toRows)
private def box17503_15_gram2154_run0 : Option (Grid 11) := box17503_15_gram2154_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2154_run0_eq : (box17503_15_gram2153_left.bind (run row17503Orientation.signs 8 0x40989076607297629781923121a0723021307296927632a5a28591839781938192317031403182a021a0a380a25032507230213093a853a871a870a850a84398a387a08732a59184918387a184a1a38193814381a081a9418031)) = box17503_15_gram2154_run0 := by decide +kernel

private def box17503_15_gram2154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2154_run0.bind (run row17503Orientation.signs 8 0x40989076607297629781923121a0723021307296927632a5a28591839781938192317031403182a021a0a380a25032507230213093a853a871a870a850a84398a387a08732a591849183))).map Grid.toRows)
private def box17503_15_gram2154_run8 : Option (Grid 11) := box17503_15_gram2154_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2154_run8_eq : (box17503_15_gram2154_run0.bind (run row17503Orientation.signs 8 0x40989076607297629781923121a0723021307296927632a5a28591839781938192317031403182a021a0a380a25032507230213093a853a871a870a850a84398a387a08732a591849183)) = box17503_15_gram2154_run8 := by decide +kernel

private def box17503_15_gram2154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2154_run8.bind (run row17503Orientation.signs 8 0x40989076607297629781923121a0723021307296927632a5a28591839781938192317031403182a021a0a380a25032507230213093a853a871a8))).map Grid.toRows)
private def box17503_15_gram2154_run16 : Option (Grid 11) := box17503_15_gram2154_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2154_run16_eq : (box17503_15_gram2154_run8.bind (run row17503Orientation.signs 8 0x40989076607297629781923121a0723021307296927632a5a28591839781938192317031403182a021a0a380a25032507230213093a853a871a8)) = box17503_15_gram2154_run16 := by decide +kernel

private def box17503_15_gram2154_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2154_run16.bind (run row17503Orientation.signs 8 0x40989076607297629781923121a0723021307296927632a5a28591839781938192317031403182a021a0))).map Grid.toRows)
private def box17503_15_gram2154_run24 : Option (Grid 11) := box17503_15_gram2154_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2154_run24_eq : (box17503_15_gram2154_run16.bind (run row17503Orientation.signs 8 0x40989076607297629781923121a0723021307296927632a5a28591839781938192317031403182a021a0)) = box17503_15_gram2154_run24 := by decide +kernel

private def box17503_15_gram2154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2154_run24.bind (run row17503Orientation.signs 8 0x40989076607297629781923121a0723021307296927632a5a285))).map Grid.toRows)
private def box17503_15_gram2154_run32 : Option (Grid 11) := box17503_15_gram2154_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2154_run32_eq : (box17503_15_gram2154_run24.bind (run row17503Orientation.signs 8 0x40989076607297629781923121a0723021307296927632a5a285)) = box17503_15_gram2154_run32 := by decide +kernel

private def box17503_15_gram2154_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2154_run32.bind (run row17503Orientation.signs 5 0x40989076607297629781))).map Grid.toRows)
private def box17503_15_gram2154_run40 : Option (Grid 11) := box17503_15_gram2154_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2154_run40_eq : (box17503_15_gram2154_run32.bind (run row17503Orientation.signs 5 0x40989076607297629781)) = box17503_15_gram2154_run40 := by decide +kernel

private theorem box17503_15_gram2154_run : box17503_15_gram2153_left.bind (run row17503Orientation.signs 45 0x40989076607297629781923121a0723021307296927632a5a28591839781938192317031403182a021a0a380a25032507230213093a853a871a870a850a84398a387a08732a59184918387a184a1a38193814381a081a9418031) = box17503_15_gram2154_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x40989076607297629781923121a0723021307296927632a5a28591839781938192317031403182a021a0a380a25032507230213093a853a871a870a850a84398a387a08732a59184918387a184a1a38193814381a081a9418031 box17503_15_gram2154_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x40989076607297629781923121a0723021307296927632a5a28591839781938192317031403182a021a0a380a25032507230213093a853a871a870a850a84398a387a08732a591849183 box17503_15_gram2154_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x40989076607297629781923121a0723021307296927632a5a28591839781938192317031403182a021a0a380a25032507230213093a853a871a8 box17503_15_gram2154_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x40989076607297629781923121a0723021307296927632a5a28591839781938192317031403182a021a0 box17503_15_gram2154_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x40989076607297629781923121a0723021307296927632a5a285 box17503_15_gram2154_run32_eq (box17503_15_gram2154_run40_eq)))))

def box17503_15_gram2154 : Tree 11 := .close 45 0x40989076607297629781923121a0723021307296927632a5a28591839781938192317031403182a021a0a380a25032507230213093a853a871a870a850a84398a387a08732a59184918387a184a1a38193814381a081a9418031
private theorem box17503_15_gram2154_checked : box17503_15_gram2154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2153_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2154_run (by decide +kernel)

private def box17503_15_gram2155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2153_right.bind (run row17503Orientation.signs 8 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183a9814251a9419231213097a893a891a832a59183a941a38093a8918354a19381a251a941403153a851a870a84398a0879184918384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram2155_run0 : Option (Grid 11) := box17503_15_gram2155_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2155_run0_eq : (box17503_15_gram2153_right.bind (run row17503Orientation.signs 8 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183a9814251a9419231213097a893a891a832a59183a941a38093a8918354a19381a251a941403153a851a870a84398a0879184918384a1a38193814381a0818031)) = box17503_15_gram2155_run0 := by decide +kernel

private def box17503_15_gram2155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2155_run0.bind (run row17503Orientation.signs 8 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183a9814251a9419231213097a893a891a832a59183a941a38093a8918354a19381a251a941403153a851a870a84398a087))).map Grid.toRows)
private def box17503_15_gram2155_run8 : Option (Grid 11) := box17503_15_gram2155_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2155_run8_eq : (box17503_15_gram2155_run0.bind (run row17503Orientation.signs 8 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183a9814251a9419231213097a893a891a832a59183a941a38093a8918354a19381a251a941403153a851a870a84398a087)) = box17503_15_gram2155_run8 := by decide +kernel

private def box17503_15_gram2155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2155_run8.bind (run row17503Orientation.signs 8 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183a9814251a9419231213097a893a891a832a59183a941a38093a8918354a19381))).map Grid.toRows)
private def box17503_15_gram2155_run16 : Option (Grid 11) := box17503_15_gram2155_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2155_run16_eq : (box17503_15_gram2155_run8.bind (run row17503Orientation.signs 8 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183a9814251a9419231213097a893a891a832a59183a941a38093a8918354a19381)) = box17503_15_gram2155_run16 := by decide +kernel

private def box17503_15_gram2155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2155_run16.bind (run row17503Orientation.signs 8 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183a9814251a9419231213097a893a891a8))).map Grid.toRows)
private def box17503_15_gram2155_run24 : Option (Grid 11) := box17503_15_gram2155_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2155_run24_eq : (box17503_15_gram2155_run16.bind (run row17503Orientation.signs 8 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183a9814251a9419231213097a893a891a8)) = box17503_15_gram2155_run24 := by decide +kernel

private def box17503_15_gram2155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2155_run24.bind (run row17503Orientation.signs 8 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183))).map Grid.toRows)
private def box17503_15_gram2155_run32 : Option (Grid 11) := box17503_15_gram2155_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2155_run32_eq : (box17503_15_gram2155_run24.bind (run row17503Orientation.signs 8 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183)) = box17503_15_gram2155_run32 := by decide +kernel

private def box17503_15_gram2155_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2155_run32.bind (run row17503Orientation.signs 8 0x906292313240431091a890a8409860729062a941923191a8729691836072))).map Grid.toRows)
private def box17503_15_gram2155_run40 : Option (Grid 11) := box17503_15_gram2155_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2155_run40_eq : (box17503_15_gram2155_run32.bind (run row17503Orientation.signs 8 0x906292313240431091a890a8409860729062a941923191a8729691836072)) = box17503_15_gram2155_run40 := by decide +kernel

private def box17503_15_gram2155_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2155_run40.bind (run row17503Orientation.signs 7 0x906292313240431091a890a84098))).map Grid.toRows)
private def box17503_15_gram2155_run48 : Option (Grid 11) := box17503_15_gram2155_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2155_run48_eq : (box17503_15_gram2155_run40.bind (run row17503Orientation.signs 7 0x906292313240431091a890a84098)) = box17503_15_gram2155_run48 := by decide +kernel

private theorem box17503_15_gram2155_run : box17503_15_gram2153_right.bind (run row17503Orientation.signs 55 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183a9814251a9419231213097a893a891a832a59183a941a38093a8918354a19381a251a941403153a851a870a84398a0879184918384a1a38193814381a0818031) = box17503_15_gram2155_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183a9814251a9419231213097a893a891a832a59183a941a38093a8918354a19381a251a941403153a851a870a84398a0879184918384a1a38193814381a0818031 box17503_15_gram2155_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183a9814251a9419231213097a893a891a832a59183a941a38093a8918354a19381a251a941403153a851a870a84398a087 box17503_15_gram2155_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183a9814251a9419231213097a893a891a832a59183a941a38093a8918354a19381 box17503_15_gram2155_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183a9814251a9419231213097a893a891a8 box17503_15_gram2155_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183 box17503_15_gram2155_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x906292313240431091a890a8409860729062a941923191a8729691836072 box17503_15_gram2155_run40_eq (box17503_15_gram2155_run48_eq))))))

def box17503_15_gram2155 : Tree 11 := .close 55 0x906292313240431091a890a8409860729062a941923191a8729691836072a9419231324097a893a891a872969183a9814251a9419231213097a893a891a832a59183a941a38093a8918354a19381a251a941403153a851a870a84398a0879184918384a1a38193814381a0818031
private theorem box17503_15_gram2155_checked : box17503_15_gram2155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2153_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2155_run (by decide +kernel)

def box17503_15_gram2153 : Tree 11 := .split 12 0x918393819183938153a8a2859184918387a184a1a3819031 1 8 (189161105121101) box17503_15_gram2154 box17503_15_gram2155
private theorem box17503_15_gram2153_checked : box17503_15_gram2153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2141_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2153_run box17503_15_gram2153_left_eq box17503_15_gram2153_right_eq box17503_15_gram2154_checked box17503_15_gram2155_checked

def box17503_15_gram2141 : Tree 11 := .split 8 0x9381745187a59184918375a184a154a1 8 10 (-16915968338578) box17503_15_gram2142 box17503_15_gram2153
theorem box17503_15_gram2141_checked : box17503_15_gram2141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2140_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2141_run box17503_15_gram2141_left_eq box17503_15_gram2141_right_eq box17503_15_gram2142_checked box17503_15_gram2153_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
