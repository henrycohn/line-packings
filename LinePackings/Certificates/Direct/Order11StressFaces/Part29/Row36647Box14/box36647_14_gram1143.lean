module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1093_right.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
private def box36647_14_gram1143_run0 : Option (Grid 11) := box36647_14_gram1143_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1143_run0_eq : (box36647_14_gram1093_right.bind (run row36647Orientation.signs 1 0xa451)) = box36647_14_gram1143_run0 := by decide +kernel

private theorem box36647_14_gram1143_run : box36647_14_gram1093_right.bind (run row36647Orientation.signs 1 0xa451) = box36647_14_gram1143_run0 :=
  box36647_14_gram1143_run0_eq

private def box36647_14_gram1143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1143_run0 0 0 4 6 (-151352488492470) false).map Grid.toRows)
private def box36647_14_gram1143_left : Option (Grid 11) := box36647_14_gram1143_leftRows.map Grid.ofRows
private theorem box36647_14_gram1143_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1143_run0 0 0 4 6 (-151352488492470) false = box36647_14_gram1143_left := by decide +kernel

private def box36647_14_gram1143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1143_run0 0 0 4 6 (-151352488492470) true).map Grid.toRows)
private def box36647_14_gram1143_right : Option (Grid 11) := box36647_14_gram1143_rightRows.map Grid.ofRows
private theorem box36647_14_gram1143_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1143_run0 0 0 4 6 (-151352488492470) true = box36647_14_gram1143_right := by decide +kernel

private def box36647_14_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1143_left.bind (run row36647Orientation.signs 8 0x91a49154a98698a6a4967465986495648654))).map Grid.toRows)
private def box36647_14_gram1144_run0 : Option (Grid 11) := box36647_14_gram1144_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1144_run0_eq : (box36647_14_gram1143_left.bind (run row36647Orientation.signs 8 0x91a49154a98698a6a4967465986495648654)) = box36647_14_gram1144_run0 := by decide +kernel

private def box36647_14_gram1144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1144_run0.bind (run row36647Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box36647_14_gram1144_run8 : Option (Grid 11) := box36647_14_gram1144_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1144_run8_eq : (box36647_14_gram1144_run0.bind (run row36647Orientation.signs 1 0x91a4)) = box36647_14_gram1144_run8 := by decide +kernel

private theorem box36647_14_gram1144_run : box36647_14_gram1143_left.bind (run row36647Orientation.signs 9 0x91a49154a98698a6a4967465986495648654) = box36647_14_gram1144_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x91a49154a98698a6a4967465986495648654 box36647_14_gram1144_run0_eq (box36647_14_gram1144_run8_eq)

private def box36647_14_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1144_run8 0 0 5 6 (138468922321768) false).map Grid.toRows)
private def box36647_14_gram1144_left : Option (Grid 11) := box36647_14_gram1144_leftRows.map Grid.ofRows
private theorem box36647_14_gram1144_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1144_run8 0 0 5 6 (138468922321768) false = box36647_14_gram1144_left := by decide +kernel

private def box36647_14_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1144_run8 0 0 5 6 (138468922321768) true).map Grid.toRows)
private def box36647_14_gram1144_right : Option (Grid 11) := box36647_14_gram1144_rightRows.map Grid.ofRows
private theorem box36647_14_gram1144_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1144_run8 0 0 5 6 (138468922321768) true = box36647_14_gram1144_right := by decide +kernel

private def box36647_14_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1144_left.bind (run row36647Orientation.signs 5 0x615221a985a682a6a265))).map Grid.toRows)
private def box36647_14_gram1145_run0 : Option (Grid 11) := box36647_14_gram1145_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1145_run0_eq : (box36647_14_gram1144_left.bind (run row36647Orientation.signs 5 0x615221a985a682a6a265)) = box36647_14_gram1145_run0 := by decide +kernel

private theorem box36647_14_gram1145_run : box36647_14_gram1144_left.bind (run row36647Orientation.signs 5 0x615221a985a682a6a265) = box36647_14_gram1145_run0 :=
  box36647_14_gram1145_run0_eq

private def box36647_14_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1145_run0 0 0 4 5 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram1145_left : Option (Grid 11) := box36647_14_gram1145_leftRows.map Grid.ofRows
private theorem box36647_14_gram1145_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1145_run0 0 0 4 5 (176009099206376) false = box36647_14_gram1145_left := by decide +kernel

private def box36647_14_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1145_run0 0 0 4 5 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram1145_right : Option (Grid 11) := box36647_14_gram1145_rightRows.map Grid.ofRows
private theorem box36647_14_gram1145_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1145_run0 0 0 4 5 (176009099206376) true = box36647_14_gram1145_right := by decide +kernel

private def box36647_14_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1145_left.bind (run row36647Orientation.signs 8 0x4372a961425181a921a991a4a961428561757154))).map Grid.toRows)
private def box36647_14_gram1146_run0 : Option (Grid 11) := box36647_14_gram1146_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1146_run0_eq : (box36647_14_gram1145_left.bind (run row36647Orientation.signs 8 0x4372a961425181a921a991a4a961428561757154)) = box36647_14_gram1146_run0 := by decide +kernel

private def box36647_14_gram1146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1146_run0.bind (run row36647Orientation.signs 2 0x4372a961))).map Grid.toRows)
private def box36647_14_gram1146_run8 : Option (Grid 11) := box36647_14_gram1146_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1146_run8_eq : (box36647_14_gram1146_run0.bind (run row36647Orientation.signs 2 0x4372a961)) = box36647_14_gram1146_run8 := by decide +kernel

private theorem box36647_14_gram1146_run : box36647_14_gram1145_left.bind (run row36647Orientation.signs 10 0x4372a961425181a921a991a4a961428561757154) = box36647_14_gram1146_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x4372a961425181a921a991a4a961428561757154 box36647_14_gram1146_run0_eq (box36647_14_gram1146_run8_eq)

private def box36647_14_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1146_run8 0 0 4 6 (-176009099206376) false).map Grid.toRows)
private def box36647_14_gram1146_left : Option (Grid 11) := box36647_14_gram1146_leftRows.map Grid.ofRows
private theorem box36647_14_gram1146_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1146_run8 0 0 4 6 (-176009099206376) false = box36647_14_gram1146_left := by decide +kernel

private def box36647_14_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1146_run8 0 0 4 6 (-176009099206376) true).map Grid.toRows)
private def box36647_14_gram1146_right : Option (Grid 11) := box36647_14_gram1146_rightRows.map Grid.ofRows
private theorem box36647_14_gram1146_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1146_run8 0 0 4 6 (-176009099206376) true = box36647_14_gram1146_right := by decide +kernel

private def box36647_14_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1146_left.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_14_gram1147_run0 : Option (Grid 11) := box36647_14_gram1147_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1147_run0_eq : (box36647_14_gram1146_left.bind (run row36647Orientation.signs 1 0x6054)) = box36647_14_gram1147_run0 := by decide +kernel

private theorem box36647_14_gram1147_run : box36647_14_gram1146_left.bind (run row36647Orientation.signs 1 0x6054) = box36647_14_gram1147_run0 :=
  box36647_14_gram1147_run0_eq

def box36647_14_gram1147 : Tree 11 := .close 1 0x6054
private theorem box36647_14_gram1147_checked : box36647_14_gram1147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1146_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1147_run (by decide +kernel)

private def box36647_14_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1146_right.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496927631766385a475769461847154a342a961a7614251312081a921a963a8749691a47694618471544372a3425342a961425181a921a974969276769461849864))).map Grid.toRows)
private def box36647_14_gram1148_run0 : Option (Grid 11) := box36647_14_gram1148_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1148_run0_eq : (box36647_14_gram1146_right.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496927631766385a475769461847154a342a961a7614251312081a921a963a8749691a47694618471544372a3425342a961425181a921a974969276769461849864)) = box36647_14_gram1148_run0 := by decide +kernel

private def box36647_14_gram1148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1148_run0.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496927631766385a475769461847154a342a961a7614251312081a921a963a8749691a47694618471544372a3425342a961))).map Grid.toRows)
private def box36647_14_gram1148_run8 : Option (Grid 11) := box36647_14_gram1148_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1148_run8_eq : (box36647_14_gram1148_run0.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496927631766385a475769461847154a342a961a7614251312081a921a963a8749691a47694618471544372a3425342a961)) = box36647_14_gram1148_run8 := by decide +kernel

private def box36647_14_gram1148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1148_run8.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496927631766385a475769461847154a342a961a7614251312081a921a963a87496))).map Grid.toRows)
private def box36647_14_gram1148_run16 : Option (Grid 11) := box36647_14_gram1148_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1148_run16_eq : (box36647_14_gram1148_run8.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496927631766385a475769461847154a342a961a7614251312081a921a963a87496)) = box36647_14_gram1148_run16 := by decide +kernel

private def box36647_14_gram1148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1148_run16.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496927631766385a475769461847154a342))).map Grid.toRows)
private def box36647_14_gram1148_run24 : Option (Grid 11) := box36647_14_gram1148_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1148_run24_eq : (box36647_14_gram1148_run16.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496927631766385a475769461847154a342)) = box36647_14_gram1148_run24 := by decide +kernel

private def box36647_14_gram1148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1148_run24.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496))).map Grid.toRows)
private def box36647_14_gram1148_run32 : Option (Grid 11) := box36647_14_gram1148_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1148_run32_eq : (box36647_14_gram1148_run24.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496)) = box36647_14_gram1148_run32 := by decide +kernel

private def box36647_14_gram1148_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1148_run32.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372))).map Grid.toRows)
private def box36647_14_gram1148_run40 : Option (Grid 11) := box36647_14_gram1148_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1148_run40_eq : (box36647_14_gram1148_run32.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372)) = box36647_14_gram1148_run40 := by decide +kernel

private def box36647_14_gram1148_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1148_run40.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a8749692763176))).map Grid.toRows)
private def box36647_14_gram1148_run48 : Option (Grid 11) := box36647_14_gram1148_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1148_run48_eq : (box36647_14_gram1148_run40.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a8749692763176)) = box36647_14_gram1148_run48 := by decide +kernel

private def box36647_14_gram1148_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1148_run48.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a761))).map Grid.toRows)
private def box36647_14_gram1148_run56 : Option (Grid 11) := box36647_14_gram1148_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1148_run56_eq : (box36647_14_gram1148_run48.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a761)) = box36647_14_gram1148_run56 := by decide +kernel

private def box36647_14_gram1148_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1148_run56.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154))).map Grid.toRows)
private def box36647_14_gram1148_run64 : Option (Grid 11) := box36647_14_gram1148_run64Rows.map Grid.ofRows
private theorem box36647_14_gram1148_run64_eq : (box36647_14_gram1148_run56.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154)) = box36647_14_gram1148_run64 := by decide +kernel

private def box36647_14_gram1148_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1148_run64.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376))).map Grid.toRows)
private def box36647_14_gram1148_run72 : Option (Grid 11) := box36647_14_gram1148_run72Rows.map Grid.ofRows
private theorem box36647_14_gram1148_run72_eq : (box36647_14_gram1148_run64.bind (run row36647Orientation.signs 8 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376)) = box36647_14_gram1148_run72 := by decide +kernel

private def box36647_14_gram1148_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1148_run72.bind (run row36647Orientation.signs 8 0x73a5a785a375a76576946493857365437482438293726372437253628742))).map Grid.toRows)
private def box36647_14_gram1148_run80 : Option (Grid 11) := box36647_14_gram1148_run80Rows.map Grid.ofRows
private theorem box36647_14_gram1148_run80_eq : (box36647_14_gram1148_run72.bind (run row36647Orientation.signs 8 0x73a5a785a375a76576946493857365437482438293726372437253628742)) = box36647_14_gram1148_run80 := by decide +kernel

private def box36647_14_gram1148_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1148_run80.bind (run row36647Orientation.signs 7 0x73a5a785a375a765769464938573))).map Grid.toRows)
private def box36647_14_gram1148_run88 : Option (Grid 11) := box36647_14_gram1148_run88Rows.map Grid.ofRows
private theorem box36647_14_gram1148_run88_eq : (box36647_14_gram1148_run80.bind (run row36647Orientation.signs 7 0x73a5a785a375a765769464938573)) = box36647_14_gram1148_run88 := by decide +kernel

private theorem box36647_14_gram1148_run : box36647_14_gram1146_right.bind (run row36647Orientation.signs 95 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496927631766385a475769461847154a342a961a7614251312081a921a963a8749691a47694618471544372a3425342a961425181a921a974969276769461849864) = box36647_14_gram1148_run88 :=
  run_from_eq row36647Orientation.signs 8 87 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496927631766385a475769461847154a342a961a7614251312081a921a963a8749691a47694618471544372a3425342a961425181a921a974969276769461849864 box36647_14_gram1148_run0_eq (run_from_eq row36647Orientation.signs 8 79 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496927631766385a475769461847154a342a961a7614251312081a921a963a8749691a47694618471544372a3425342a961 box36647_14_gram1148_run8_eq (run_from_eq row36647Orientation.signs 8 71 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496927631766385a475769461847154a342a961a7614251312081a921a963a87496 box36647_14_gram1148_run16_eq (run_from_eq row36647Orientation.signs 8 63 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496927631766385a475769461847154a342 box36647_14_gram1148_run24_eq (run_from_eq row36647Orientation.signs 8 55 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496 box36647_14_gram1148_run32_eq (run_from_eq row36647Orientation.signs 8 47 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372 box36647_14_gram1148_run40_eq (run_from_eq row36647Orientation.signs 8 39 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a8749692763176 box36647_14_gram1148_run48_eq (run_from_eq row36647Orientation.signs 8 31 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a761 box36647_14_gram1148_run56_eq (run_from_eq row36647Orientation.signs 8 23 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154 box36647_14_gram1148_run64_eq (run_from_eq row36647Orientation.signs 8 15 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376 box36647_14_gram1148_run72_eq (run_from_eq row36647Orientation.signs 8 7 0x73a5a785a375a76576946493857365437482438293726372437253628742 box36647_14_gram1148_run80_eq (box36647_14_gram1148_run88_eq)))))))))))

def box36647_14_gram1148 : Tree 11 := .close 95 0x73a5a785a375a7657694649385736543748243829372637243725362874287324251321021a982a6749642965376317672a5a78592a491a4769482547154a24343826372a34253428732a961a76142513120321021a963a874969276317672a5a47591a476948254715443826372a342a961a7613120321021a963a87496927631766385a475769461847154a342a961a7614251312081a921a963a8749691a47694618471544372a3425342a961425181a921a974969276769461849864
private theorem box36647_14_gram1148_checked : box36647_14_gram1148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1146_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1148_run (by decide +kernel)

def box36647_14_gram1146 : Tree 11 := .split 10 0x4372a961425181a921a991a4a961428561757154 4 6 (-176009099206376) box36647_14_gram1147 box36647_14_gram1148
private theorem box36647_14_gram1146_checked : box36647_14_gram1146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1145_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1146_run box36647_14_gram1146_left_eq box36647_14_gram1146_right_eq box36647_14_gram1147_checked box36647_14_gram1148_checked

private def box36647_14_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1145_right.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_14_gram1149_run0 : Option (Grid 11) := box36647_14_gram1149_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1149_run0_eq : (box36647_14_gram1145_right.bind (run row36647Orientation.signs 1 0x6054)) = box36647_14_gram1149_run0 := by decide +kernel

private theorem box36647_14_gram1149_run : box36647_14_gram1145_right.bind (run row36647Orientation.signs 1 0x6054) = box36647_14_gram1149_run0 :=
  box36647_14_gram1149_run0_eq

def box36647_14_gram1149 : Tree 11 := .close 1 0x6054
private theorem box36647_14_gram1149_checked : box36647_14_gram1149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1145_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1149_run (by decide +kernel)

def box36647_14_gram1145 : Tree 11 := .split 5 0x615221a985a682a6a265 4 5 (176009099206376) box36647_14_gram1146 box36647_14_gram1149
private theorem box36647_14_gram1145_checked : box36647_14_gram1145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1144_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1145_run box36647_14_gram1145_left_eq box36647_14_gram1145_right_eq box36647_14_gram1146_checked box36647_14_gram1149_checked

private def box36647_14_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1144_right.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_14_gram1150_run0 : Option (Grid 11) := box36647_14_gram1150_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1150_run0_eq : (box36647_14_gram1144_right.bind (run row36647Orientation.signs 1 0x6054)) = box36647_14_gram1150_run0 := by decide +kernel

private theorem box36647_14_gram1150_run : box36647_14_gram1144_right.bind (run row36647Orientation.signs 1 0x6054) = box36647_14_gram1150_run0 :=
  box36647_14_gram1150_run0_eq

def box36647_14_gram1150 : Tree 11 := .close 1 0x6054
private theorem box36647_14_gram1150_checked : box36647_14_gram1150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1144_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1150_run (by decide +kernel)

def box36647_14_gram1144 : Tree 11 := .split 9 0x91a49154a98698a6a4967465986495648654 5 6 (138468922321768) box36647_14_gram1145 box36647_14_gram1150
private theorem box36647_14_gram1144_checked : box36647_14_gram1144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1143_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1144_run box36647_14_gram1144_left_eq box36647_14_gram1144_right_eq box36647_14_gram1145_checked box36647_14_gram1150_checked

private def box36647_14_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1143_right.bind (run row36647Orientation.signs 2 0x9541a964))).map Grid.toRows)
private def box36647_14_gram1151_run0 : Option (Grid 11) := box36647_14_gram1151_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1151_run0_eq : (box36647_14_gram1143_right.bind (run row36647Orientation.signs 2 0x9541a964)) = box36647_14_gram1151_run0 := by decide +kernel

private theorem box36647_14_gram1151_run : box36647_14_gram1143_right.bind (run row36647Orientation.signs 2 0x9541a964) = box36647_14_gram1151_run0 :=
  box36647_14_gram1151_run0_eq

private def box36647_14_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1151_run0 0 0 5 6 (151352488492470) false).map Grid.toRows)
private def box36647_14_gram1151_left : Option (Grid 11) := box36647_14_gram1151_leftRows.map Grid.ofRows
private theorem box36647_14_gram1151_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1151_run0 0 0 5 6 (151352488492470) false = box36647_14_gram1151_left := by decide +kernel

private def box36647_14_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1151_run0 0 0 5 6 (151352488492470) true).map Grid.toRows)
private def box36647_14_gram1151_right : Option (Grid 11) := box36647_14_gram1151_rightRows.map Grid.ofRows
private theorem box36647_14_gram1151_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1151_run0 0 0 5 6 (151352488492470) true = box36647_14_gram1151_right := by decide +kernel

private def box36647_14_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1151_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_14_gram1152_run0 : Option (Grid 11) := box36647_14_gram1152_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1152_run0_eq : (box36647_14_gram1151_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram1152_run0 := by decide +kernel

private theorem box36647_14_gram1152_run : box36647_14_gram1151_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram1152_run0 :=
  box36647_14_gram1152_run0_eq

private def box36647_14_gram1152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1152_run0 0 0 4 5 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram1152_left : Option (Grid 11) := box36647_14_gram1152_leftRows.map Grid.ofRows
private theorem box36647_14_gram1152_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1152_run0 0 0 4 5 (176009099206376) false = box36647_14_gram1152_left := by decide +kernel

private def box36647_14_gram1152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1152_run0 0 0 4 5 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram1152_right : Option (Grid 11) := box36647_14_gram1152_rightRows.map Grid.ofRows
private theorem box36647_14_gram1152_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1152_run0 0 0 4 5 (176009099206376) true = box36647_14_gram1152_right := by decide +kernel

private def box36647_14_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1152_left.bind (run row36647Orientation.signs 8 0x615221a991a4a9616194615221a991a49154))).map Grid.toRows)
private def box36647_14_gram1153_run0 : Option (Grid 11) := box36647_14_gram1153_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1153_run0_eq : (box36647_14_gram1152_left.bind (run row36647Orientation.signs 8 0x615221a991a4a9616194615221a991a49154)) = box36647_14_gram1153_run0 := by decide +kernel

private def box36647_14_gram1153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1153_run0.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_14_gram1153_run8 : Option (Grid 11) := box36647_14_gram1153_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1153_run8_eq : (box36647_14_gram1153_run0.bind (run row36647Orientation.signs 1 0x6152)) = box36647_14_gram1153_run8 := by decide +kernel

private theorem box36647_14_gram1153_run : box36647_14_gram1152_left.bind (run row36647Orientation.signs 9 0x615221a991a4a9616194615221a991a49154) = box36647_14_gram1153_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x615221a991a4a9616194615221a991a49154 box36647_14_gram1153_run0_eq (box36647_14_gram1153_run8_eq)

private def box36647_14_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1153_run8 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram1153_left : Option (Grid 11) := box36647_14_gram1153_leftRows.map Grid.ofRows
private theorem box36647_14_gram1153_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1153_run8 0 0 4 6 (-126695877778564) false = box36647_14_gram1153_left := by decide +kernel

private def box36647_14_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1153_run8 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram1153_right : Option (Grid 11) := box36647_14_gram1153_rightRows.map Grid.ofRows
private theorem box36647_14_gram1153_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1153_run8 0 0 4 6 (-126695877778564) true = box36647_14_gram1153_right := by decide +kernel

private def box36647_14_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1153_left.bind (run row36647Orientation.signs 8 0xa96192769164825493726184615292a17691425181a921a992769164a96191a47694618471546152a96181a921a9746591a4619498648654a961))).map Grid.toRows)
private def box36647_14_gram1154_run0 : Option (Grid 11) := box36647_14_gram1154_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1154_run0_eq : (box36647_14_gram1153_left.bind (run row36647Orientation.signs 8 0xa96192769164825493726184615292a17691425181a921a992769164a96191a47694618471546152a96181a921a9746591a4619498648654a961)) = box36647_14_gram1154_run0 := by decide +kernel

private def box36647_14_gram1154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1154_run0.bind (run row36647Orientation.signs 8 0xa96192769164825493726184615292a17691425181a921a992769164a96191a47694618471546152a961))).map Grid.toRows)
private def box36647_14_gram1154_run8 : Option (Grid 11) := box36647_14_gram1154_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1154_run8_eq : (box36647_14_gram1154_run0.bind (run row36647Orientation.signs 8 0xa96192769164825493726184615292a17691425181a921a992769164a96191a47694618471546152a961)) = box36647_14_gram1154_run8 := by decide +kernel

private def box36647_14_gram1154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1154_run8.bind (run row36647Orientation.signs 8 0xa96192769164825493726184615292a17691425181a921a99276))).map Grid.toRows)
private def box36647_14_gram1154_run16 : Option (Grid 11) := box36647_14_gram1154_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1154_run16_eq : (box36647_14_gram1154_run8.bind (run row36647Orientation.signs 8 0xa96192769164825493726184615292a17691425181a921a99276)) = box36647_14_gram1154_run16 := by decide +kernel

private def box36647_14_gram1154_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1154_run16.bind (run row36647Orientation.signs 5 0xa9619276916482549372))).map Grid.toRows)
private def box36647_14_gram1154_run24 : Option (Grid 11) := box36647_14_gram1154_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1154_run24_eq : (box36647_14_gram1154_run16.bind (run row36647Orientation.signs 5 0xa9619276916482549372)) = box36647_14_gram1154_run24 := by decide +kernel

private theorem box36647_14_gram1154_run : box36647_14_gram1153_left.bind (run row36647Orientation.signs 29 0xa96192769164825493726184615292a17691425181a921a992769164a96191a47694618471546152a96181a921a9746591a4619498648654a961) = box36647_14_gram1154_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0xa96192769164825493726184615292a17691425181a921a992769164a96191a47694618471546152a96181a921a9746591a4619498648654a961 box36647_14_gram1154_run0_eq (run_from_eq row36647Orientation.signs 8 13 0xa96192769164825493726184615292a17691425181a921a992769164a96191a47694618471546152a961 box36647_14_gram1154_run8_eq (run_from_eq row36647Orientation.signs 8 5 0xa96192769164825493726184615292a17691425181a921a99276 box36647_14_gram1154_run16_eq (box36647_14_gram1154_run24_eq)))

private def box36647_14_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1154_run24 0 0 5 6 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram1154_left : Option (Grid 11) := box36647_14_gram1154_leftRows.map Grid.ofRows
private theorem box36647_14_gram1154_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1154_run24 0 0 5 6 (126695877778564) false = box36647_14_gram1154_left := by decide +kernel

private def box36647_14_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1154_run24 0 0 5 6 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram1154_right : Option (Grid 11) := box36647_14_gram1154_rightRows.map Grid.ofRows
private theorem box36647_14_gram1154_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1154_run24 0 0 5 6 (126695877778564) true = box36647_14_gram1154_right := by decide +kernel

private def box36647_14_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1154_left.bind (run row36647Orientation.signs 8 0x321031a921a932a491a4a24343829372a342a142a291a961a46142513120321021a94296927672a592a491a461a431a4a7947694a164825443824372a961a46174514251312021a982a6a265716591646152))).map Grid.toRows)
private def box36647_14_gram1155_run0 : Option (Grid 11) := box36647_14_gram1155_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1155_run0_eq : (box36647_14_gram1154_left.bind (run row36647Orientation.signs 8 0x321031a921a932a491a4a24343829372a342a142a291a961a46142513120321021a94296927672a592a491a461a431a4a7947694a164825443824372a961a46174514251312021a982a6a265716591646152)) = box36647_14_gram1155_run0 := by decide +kernel

private def box36647_14_gram1155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1155_run0.bind (run row36647Orientation.signs 8 0x321031a921a932a491a4a24343829372a342a142a291a961a46142513120321021a94296927672a592a491a461a431a4a7947694a164825443824372a961a4617451))).map Grid.toRows)
private def box36647_14_gram1155_run8 : Option (Grid 11) := box36647_14_gram1155_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1155_run8_eq : (box36647_14_gram1155_run0.bind (run row36647Orientation.signs 8 0x321031a921a932a491a4a24343829372a342a142a291a961a46142513120321021a94296927672a592a491a461a431a4a7947694a164825443824372a961a4617451)) = box36647_14_gram1155_run8 := by decide +kernel

private def box36647_14_gram1155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1155_run8.bind (run row36647Orientation.signs 8 0x321031a921a932a491a4a24343829372a342a142a291a961a46142513120321021a94296927672a592a491a461a431a4a794))).map Grid.toRows)
private def box36647_14_gram1155_run16 : Option (Grid 11) := box36647_14_gram1155_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1155_run16_eq : (box36647_14_gram1155_run8.bind (run row36647Orientation.signs 8 0x321031a921a932a491a4a24343829372a342a142a291a961a46142513120321021a94296927672a592a491a461a431a4a794)) = box36647_14_gram1155_run16 := by decide +kernel

private def box36647_14_gram1155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1155_run16.bind (run row36647Orientation.signs 8 0x321031a921a932a491a4a24343829372a342a142a291a961a46142513120321021a9))).map Grid.toRows)
private def box36647_14_gram1155_run24 : Option (Grid 11) := box36647_14_gram1155_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1155_run24_eq : (box36647_14_gram1155_run16.bind (run row36647Orientation.signs 8 0x321031a921a932a491a4a24343829372a342a142a291a961a46142513120321021a9)) = box36647_14_gram1155_run24 := by decide +kernel

private def box36647_14_gram1155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1155_run24.bind (run row36647Orientation.signs 8 0x321031a921a932a491a4a24343829372a342))).map Grid.toRows)
private def box36647_14_gram1155_run32 : Option (Grid 11) := box36647_14_gram1155_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1155_run32_eq : (box36647_14_gram1155_run24.bind (run row36647Orientation.signs 8 0x321031a921a932a491a4a24343829372a342)) = box36647_14_gram1155_run32 := by decide +kernel

private def box36647_14_gram1155_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1155_run32.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_14_gram1155_run40 : Option (Grid 11) := box36647_14_gram1155_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1155_run40_eq : (box36647_14_gram1155_run32.bind (run row36647Orientation.signs 1 0x3210)) = box36647_14_gram1155_run40 := by decide +kernel

private theorem box36647_14_gram1155_run : box36647_14_gram1154_left.bind (run row36647Orientation.signs 41 0x321031a921a932a491a4a24343829372a342a142a291a961a46142513120321021a94296927672a592a491a461a431a4a7947694a164825443824372a961a46174514251312021a982a6a265716591646152) = box36647_14_gram1155_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x321031a921a932a491a4a24343829372a342a142a291a961a46142513120321021a94296927672a592a491a461a431a4a7947694a164825443824372a961a46174514251312021a982a6a265716591646152 box36647_14_gram1155_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x321031a921a932a491a4a24343829372a342a142a291a961a46142513120321021a94296927672a592a491a461a431a4a7947694a164825443824372a961a4617451 box36647_14_gram1155_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x321031a921a932a491a4a24343829372a342a142a291a961a46142513120321021a94296927672a592a491a461a431a4a794 box36647_14_gram1155_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x321031a921a932a491a4a24343829372a342a142a291a961a46142513120321021a9 box36647_14_gram1155_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x321031a921a932a491a4a24343829372a342 box36647_14_gram1155_run32_eq (box36647_14_gram1155_run40_eq)))))

def box36647_14_gram1155 : Tree 11 := .close 41 0x321031a921a932a491a4a24343829372a342a142a291a961a46142513120321021a94296927672a592a491a461a431a4a7947694a164825443824372a961a46174514251312021a982a6a265716591646152
private theorem box36647_14_gram1155_checked : box36647_14_gram1155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1154_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1155_run (by decide +kernel)

private def box36647_14_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1154_right.bind (run row36647Orientation.signs 8 0x432032a882a64296927686a592a4769482544382a4528542a342a961a4617451425140515021327021a9439792a682a686a542a5a4657465a26571658594618491648164865470626152605295615061))).map Grid.toRows)
private def box36647_14_gram1156_run0 : Option (Grid 11) := box36647_14_gram1156_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1156_run0_eq : (box36647_14_gram1154_right.bind (run row36647Orientation.signs 8 0x432032a882a64296927686a592a4769482544382a4528542a342a961a4617451425140515021327021a9439792a682a686a542a5a4657465a26571658594618491648164865470626152605295615061)) = box36647_14_gram1156_run0 := by decide +kernel

private def box36647_14_gram1156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1156_run0.bind (run row36647Orientation.signs 8 0x432032a882a64296927686a592a4769482544382a4528542a342a961a4617451425140515021327021a9439792a682a686a542a5a4657465a265716585946184))).map Grid.toRows)
private def box36647_14_gram1156_run8 : Option (Grid 11) := box36647_14_gram1156_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1156_run8_eq : (box36647_14_gram1156_run0.bind (run row36647Orientation.signs 8 0x432032a882a64296927686a592a4769482544382a4528542a342a961a4617451425140515021327021a9439792a682a686a542a5a4657465a265716585946184)) = box36647_14_gram1156_run8 := by decide +kernel

private def box36647_14_gram1156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1156_run8.bind (run row36647Orientation.signs 8 0x432032a882a64296927686a592a4769482544382a4528542a342a961a4617451425140515021327021a9439792a682a6))).map Grid.toRows)
private def box36647_14_gram1156_run16 : Option (Grid 11) := box36647_14_gram1156_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1156_run16_eq : (box36647_14_gram1156_run8.bind (run row36647Orientation.signs 8 0x432032a882a64296927686a592a4769482544382a4528542a342a961a4617451425140515021327021a9439792a682a6)) = box36647_14_gram1156_run16 := by decide +kernel

private def box36647_14_gram1156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1156_run16.bind (run row36647Orientation.signs 8 0x432032a882a64296927686a592a4769482544382a4528542a342a961a4617451))).map Grid.toRows)
private def box36647_14_gram1156_run24 : Option (Grid 11) := box36647_14_gram1156_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1156_run24_eq : (box36647_14_gram1156_run16.bind (run row36647Orientation.signs 8 0x432032a882a64296927686a592a4769482544382a4528542a342a961a4617451)) = box36647_14_gram1156_run24 := by decide +kernel

private def box36647_14_gram1156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1156_run24.bind (run row36647Orientation.signs 8 0x432032a882a64296927686a592a47694))).map Grid.toRows)
private def box36647_14_gram1156_run32 : Option (Grid 11) := box36647_14_gram1156_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1156_run32_eq : (box36647_14_gram1156_run24.bind (run row36647Orientation.signs 8 0x432032a882a64296927686a592a47694)) = box36647_14_gram1156_run32 := by decide +kernel

private theorem box36647_14_gram1156_run : box36647_14_gram1154_right.bind (run row36647Orientation.signs 40 0x432032a882a64296927686a592a4769482544382a4528542a342a961a4617451425140515021327021a9439792a682a686a542a5a4657465a26571658594618491648164865470626152605295615061) = box36647_14_gram1156_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x432032a882a64296927686a592a4769482544382a4528542a342a961a4617451425140515021327021a9439792a682a686a542a5a4657465a26571658594618491648164865470626152605295615061 box36647_14_gram1156_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x432032a882a64296927686a592a4769482544382a4528542a342a961a4617451425140515021327021a9439792a682a686a542a5a4657465a265716585946184 box36647_14_gram1156_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x432032a882a64296927686a592a4769482544382a4528542a342a961a4617451425140515021327021a9439792a682a6 box36647_14_gram1156_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x432032a882a64296927686a592a4769482544382a4528542a342a961a4617451 box36647_14_gram1156_run24_eq (box36647_14_gram1156_run32_eq))))

def box36647_14_gram1156 : Tree 11 := .close 40 0x432032a882a64296927686a592a4769482544382a4528542a342a961a4617451425140515021327021a9439792a682a686a542a5a4657465a26571658594618491648164865470626152605295615061
private theorem box36647_14_gram1156_checked : box36647_14_gram1156.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1154_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1156_run (by decide +kernel)

def box36647_14_gram1154 : Tree 11 := .split 29 0xa96192769164825493726184615292a17691425181a921a992769164a96191a47694618471546152a96181a921a9746591a4619498648654a961 5 6 (126695877778564) box36647_14_gram1155 box36647_14_gram1156
private theorem box36647_14_gram1154_checked : box36647_14_gram1154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1153_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1154_run box36647_14_gram1154_left_eq box36647_14_gram1154_right_eq box36647_14_gram1155_checked box36647_14_gram1156_checked

private def box36647_14_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1153_right.bind (run row36647Orientation.signs 8 0x219692a491a461a4a264a164a961a4614251216561a46194))).map Grid.toRows)
private def box36647_14_gram1157_run0 : Option (Grid 11) := box36647_14_gram1157_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1157_run0_eq : (box36647_14_gram1153_right.bind (run row36647Orientation.signs 8 0x219692a491a461a4a264a164a961a4614251216561a46194)) = box36647_14_gram1157_run0 := by decide +kernel

private def box36647_14_gram1157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1157_run0.bind (run row36647Orientation.signs 4 0x219692a491a461a4))).map Grid.toRows)
private def box36647_14_gram1157_run8 : Option (Grid 11) := box36647_14_gram1157_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1157_run8_eq : (box36647_14_gram1157_run0.bind (run row36647Orientation.signs 4 0x219692a491a461a4)) = box36647_14_gram1157_run8 := by decide +kernel

private theorem box36647_14_gram1157_run : box36647_14_gram1153_right.bind (run row36647Orientation.signs 12 0x219692a491a461a4a264a164a961a4614251216561a46194) = box36647_14_gram1157_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x219692a491a461a4a264a164a961a4614251216561a46194 box36647_14_gram1157_run0_eq (box36647_14_gram1157_run8_eq)

def box36647_14_gram1157 : Tree 11 := .close 12 0x219692a491a461a4a264a164a961a4614251216561a46194
private theorem box36647_14_gram1157_checked : box36647_14_gram1157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1153_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1157_run (by decide +kernel)

def box36647_14_gram1153 : Tree 11 := .split 9 0x615221a991a4a9616194615221a991a49154 4 6 (-126695877778564) box36647_14_gram1154 box36647_14_gram1157
private theorem box36647_14_gram1153_checked : box36647_14_gram1153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1152_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1153_run box36647_14_gram1153_left_eq box36647_14_gram1153_right_eq box36647_14_gram1154_checked box36647_14_gram1157_checked

private def box36647_14_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1152_right.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342a96195614251954121a981a69276a47591a461846152a7917691a96181a661a421a476946194a25471546152425121a942a5746591a4a964986486548154a451))).map Grid.toRows)
private def box36647_14_gram1158_run0 : Option (Grid 11) := box36647_14_gram1158_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run0_eq : (box36647_14_gram1152_right.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342a96195614251954121a981a69276a47591a461846152a7917691a96181a661a421a476946194a25471546152425121a942a5746591a4a964986486548154a451)) = box36647_14_gram1158_run0 := by decide +kernel

private def box36647_14_gram1158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1158_run0.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342a96195614251954121a981a69276a47591a461846152a7917691a96181a661a421a476946194a25471546152425121a9))).map Grid.toRows)
private def box36647_14_gram1158_run8 : Option (Grid 11) := box36647_14_gram1158_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run8_eq : (box36647_14_gram1158_run0.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342a96195614251954121a981a69276a47591a461846152a7917691a96181a661a421a476946194a25471546152425121a9)) = box36647_14_gram1158_run8 := by decide +kernel

private def box36647_14_gram1158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1158_run8.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342a96195614251954121a981a69276a47591a461846152a7917691a96181a661a4))).map Grid.toRows)
private def box36647_14_gram1158_run16 : Option (Grid 11) := box36647_14_gram1158_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run16_eq : (box36647_14_gram1158_run8.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342a96195614251954121a981a69276a47591a461846152a7917691a96181a661a4)) = box36647_14_gram1158_run16 := by decide +kernel

private def box36647_14_gram1158_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1158_run16.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342a96195614251954121a981a69276a475))).map Grid.toRows)
private def box36647_14_gram1158_run24 : Option (Grid 11) := box36647_14_gram1158_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run24_eq : (box36647_14_gram1158_run16.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342a96195614251954121a981a69276a475)) = box36647_14_gram1158_run24 := by decide +kernel

private def box36647_14_gram1158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1158_run24.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342))).map Grid.toRows)
private def box36647_14_gram1158_run32 : Option (Grid 11) := box36647_14_gram1158_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run32_eq : (box36647_14_gram1158_run24.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342)) = box36647_14_gram1158_run32 := by decide +kernel

private def box36647_14_gram1158_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1158_run32.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a4))).map Grid.toRows)
private def box36647_14_gram1158_run40 : Option (Grid 11) := box36647_14_gram1158_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run40_eq : (box36647_14_gram1158_run32.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a4)) = box36647_14_gram1158_run40 := by decide +kernel

private def box36647_14_gram1158_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1158_run40.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a96195614251954185413120))).map Grid.toRows)
private def box36647_14_gram1158_run48 : Option (Grid 11) := box36647_14_gram1158_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run48_eq : (box36647_14_gram1158_run40.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a96195614251954185413120)) = box36647_14_gram1158_run48 := by decide +kernel

private def box36647_14_gram1158_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1158_run48.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591))).map Grid.toRows)
private def box36647_14_gram1158_run56 : Option (Grid 11) := box36647_14_gram1158_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run56_eq : (box36647_14_gram1158_run48.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591)) = box36647_14_gram1158_run56 := by decide +kernel

private def box36647_14_gram1158_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1158_run56.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254))).map Grid.toRows)
private def box36647_14_gram1158_run64 : Option (Grid 11) := box36647_14_gram1158_run64Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run64_eq : (box36647_14_gram1158_run56.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254)) = box36647_14_gram1158_run64 := by decide +kernel

private def box36647_14_gram1158_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1158_run64.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285))).map Grid.toRows)
private def box36647_14_gram1158_run72 : Option (Grid 11) := box36647_14_gram1158_run72Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run72_eq : (box36647_14_gram1158_run64.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285)) = box36647_14_gram1158_run72 := by decide +kernel

private def box36647_14_gram1158_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1158_run72.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6))).map Grid.toRows)
private def box36647_14_gram1158_run80 : Option (Grid 11) := box36647_14_gram1158_run80Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run80_eq : (box36647_14_gram1158_run72.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6)) = box36647_14_gram1158_run80 := by decide +kernel

private def box36647_14_gram1158_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1158_run80.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a961))).map Grid.toRows)
private def box36647_14_gram1158_run88 : Option (Grid 11) := box36647_14_gram1158_run88Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run88_eq : (box36647_14_gram1158_run80.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a961)) = box36647_14_gram1158_run88 := by decide +kernel

private def box36647_14_gram1158_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1158_run88.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184))).map Grid.toRows)
private def box36647_14_gram1158_run96 : Option (Grid 11) := box36647_14_gram1158_run96Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run96_eq : (box36647_14_gram1158_run88.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184)) = box36647_14_gram1158_run96 := by decide +kernel

private def box36647_14_gram1158_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1158_run96.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a5))).map Grid.toRows)
private def box36647_14_gram1158_run104 : Option (Grid 11) := box36647_14_gram1158_run104Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run104_eq : (box36647_14_gram1158_run96.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a5)) = box36647_14_gram1158_run104 := by decide +kernel

private def box36647_14_gram1158_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1158_run104.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361))).map Grid.toRows)
private def box36647_14_gram1158_run112 : Option (Grid 11) := box36647_14_gram1158_run112Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run112_eq : (box36647_14_gram1158_run104.bind (run row36647Orientation.signs 8 0xa26565a36573a273a75363725362a342a79176914361)) = box36647_14_gram1158_run112 := by decide +kernel

private def box36647_14_gram1158_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1158_run112.bind (run row36647Orientation.signs 3 0xa26565a36573))).map Grid.toRows)
private def box36647_14_gram1158_run120 : Option (Grid 11) := box36647_14_gram1158_run120Rows.map Grid.ofRows
private theorem box36647_14_gram1158_run120_eq : (box36647_14_gram1158_run112.bind (run row36647Orientation.signs 3 0xa26565a36573)) = box36647_14_gram1158_run120 := by decide +kernel

private theorem box36647_14_gram1158_run : box36647_14_gram1152_right.bind (run row36647Orientation.signs 123 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342a96195614251954121a981a69276a47591a461846152a7917691a96181a661a421a476946194a25471546152425121a942a5746591a4a964986486548154a451) = box36647_14_gram1158_run120 :=
  run_from_eq row36647Orientation.signs 8 115 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342a96195614251954121a981a69276a47591a461846152a7917691a96181a661a421a476946194a25471546152425121a942a5746591a4a964986486548154a451 box36647_14_gram1158_run0_eq (run_from_eq row36647Orientation.signs 8 107 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342a96195614251954121a981a69276a47591a461846152a7917691a96181a661a421a476946194a25471546152425121a9 box36647_14_gram1158_run8_eq (run_from_eq row36647Orientation.signs 8 99 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342a96195614251954121a981a69276a47591a461846152a7917691a96181a661a4 box36647_14_gram1158_run16_eq (run_from_eq row36647Orientation.signs 8 91 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342a96195614251954121a981a69276a475 box36647_14_gram1158_run24_eq (run_from_eq row36647Orientation.signs 8 83 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342 box36647_14_gram1158_run32_eq (run_from_eq row36647Orientation.signs 8 75 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a4 box36647_14_gram1158_run40_eq (run_from_eq row36647Orientation.signs 8 67 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a96195614251954185413120 box36647_14_gram1158_run48_eq (run_from_eq row36647Orientation.signs 8 59 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591 box36647_14_gram1158_run56_eq (run_from_eq row36647Orientation.signs 8 51 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254 box36647_14_gram1158_run64_eq (run_from_eq row36647Orientation.signs 8 43 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285 box36647_14_gram1158_run72_eq (run_from_eq row36647Orientation.signs 8 35 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6 box36647_14_gram1158_run80_eq (run_from_eq row36647Orientation.signs 8 27 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a961 box36647_14_gram1158_run88_eq (run_from_eq row36647Orientation.signs 8 19 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184 box36647_14_gram1158_run96_eq (run_from_eq row36647Orientation.signs 8 11 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a5 box36647_14_gram1158_run104_eq (run_from_eq row36647Orientation.signs 8 3 0xa26565a36573a273a75363725362a342a79176914361 box36647_14_gram1158_run112_eq (box36647_14_gram1158_run120_eq)))))))))))))))

def box36647_14_gram1158 : Tree 11 := .close 123 0xa26565a36573a273a75363725362a342a79176914361425143213120321063a85397317672a571954285a475a26595a491a461842184438286526152a34276916591a291a96195619361425185413120321063a882a6819692763176217672a5749571954285a4757465a26585946184816498548254438243728652615292a1a79176916591a391a291a9619561425195418541312021a993a863a882a681967195a38598a491a4859461849854a254825461525342a96195614251954121a981a69276a47591a461846152a7917691a96181a661a421a476946194a25471546152425121a942a5746591a4a964986486548154a451
private theorem box36647_14_gram1158_checked : box36647_14_gram1158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1152_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1158_run (by decide +kernel)

def box36647_14_gram1152 : Tree 11 := .split 1 0xa265 4 5 (176009099206376) box36647_14_gram1153 box36647_14_gram1158
private theorem box36647_14_gram1152_checked : box36647_14_gram1152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1151_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1152_run box36647_14_gram1152_left_eq box36647_14_gram1152_right_eq box36647_14_gram1153_checked box36647_14_gram1158_checked

private def box36647_14_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1151_right.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a2658594986443726172506261526052425140515041324065a843979276217686a561757694859471949864956471546152425140519541504121a954a686a542a57465a26591a485949864865491549562))).map Grid.toRows)
private def box36647_14_gram1159_run0 : Option (Grid 11) := box36647_14_gram1159_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1159_run0_eq : (box36647_14_gram1151_right.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a2658594986443726172506261526052425140515041324065a843979276217686a561757694859471949864956471546152425140519541504121a954a686a542a57465a26591a485949864865491549562)) = box36647_14_gram1159_run0 := by decide +kernel

private def box36647_14_gram1159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1159_run0.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a2658594986443726172506261526052425140515041324065a843979276217686a561757694859471949864956471546152425140519541504121a954a686a542a5))).map Grid.toRows)
private def box36647_14_gram1159_run8 : Option (Grid 11) := box36647_14_gram1159_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1159_run8_eq : (box36647_14_gram1159_run0.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a2658594986443726172506261526052425140515041324065a843979276217686a561757694859471949864956471546152425140519541504121a954a686a542a5)) = box36647_14_gram1159_run8 := by decide +kernel

private def box36647_14_gram1159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1159_run8.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a2658594986443726172506261526052425140515041324065a843979276217686a561757694859471949864956471546152))).map Grid.toRows)
private def box36647_14_gram1159_run16 : Option (Grid 11) := box36647_14_gram1159_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1159_run16_eq : (box36647_14_gram1159_run8.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a2658594986443726172506261526052425140515041324065a843979276217686a561757694859471949864956471546152)) = box36647_14_gram1159_run16 := by decide +kernel

private def box36647_14_gram1159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1159_run16.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a2658594986443726172506261526052425140515041324065a843979276217686a5))).map Grid.toRows)
private def box36647_14_gram1159_run24 : Option (Grid 11) := box36647_14_gram1159_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1159_run24_eq : (box36647_14_gram1159_run16.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a2658594986443726172506261526052425140515041324065a843979276217686a5)) = box36647_14_gram1159_run24 := by decide +kernel

private def box36647_14_gram1159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1159_run24.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a26585949864437261725062615260524251))).map Grid.toRows)
private def box36647_14_gram1159_run32 : Option (Grid 11) := box36647_14_gram1159_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1159_run32_eq : (box36647_14_gram1159_run24.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a26585949864437261725062615260524251)) = box36647_14_gram1159_run32 := by decide +kernel

private def box36647_14_gram1159_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1159_run32.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a265))).map Grid.toRows)
private def box36647_14_gram1159_run40 : Option (Grid 11) := box36647_14_gram1159_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1159_run40_eq : (box36647_14_gram1159_run32.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a265)) = box36647_14_gram1159_run40 := by decide +kernel

private def box36647_14_gram1159_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1159_run40.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a961))).map Grid.toRows)
private def box36647_14_gram1159_run48 : Option (Grid 11) := box36647_14_gram1159_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1159_run48_eq : (box36647_14_gram1159_run40.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a961)) = box36647_14_gram1159_run48 := by decide +kernel

private def box36647_14_gram1159_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1159_run48.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864))).map Grid.toRows)
private def box36647_14_gram1159_run56 : Option (Grid 11) := box36647_14_gram1159_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1159_run56_eq : (box36647_14_gram1159_run48.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864)) = box36647_14_gram1159_run56 := by decide +kernel

private def box36647_14_gram1159_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1159_run56.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051))).map Grid.toRows)
private def box36647_14_gram1159_run64 : Option (Grid 11) := box36647_14_gram1159_run64Rows.map Grid.ofRows
private theorem box36647_14_gram1159_run64_eq : (box36647_14_gram1159_run56.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051)) = box36647_14_gram1159_run64 := by decide +kernel

private def box36647_14_gram1159_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1159_run64.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a2434372))).map Grid.toRows)
private def box36647_14_gram1159_run72 : Option (Grid 11) := box36647_14_gram1159_run72Rows.map Grid.ofRows
private theorem box36647_14_gram1159_run72_eq : (box36647_14_gram1159_run64.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a2434372)) = box36647_14_gram1159_run72 := by decide +kernel

private def box36647_14_gram1159_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1159_run72.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a5))).map Grid.toRows)
private def box36647_14_gram1159_run80 : Option (Grid 11) := box36647_14_gram1159_run80Rows.map Grid.ofRows
private theorem box36647_14_gram1159_run80_eq : (box36647_14_gram1159_run72.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a5)) = box36647_14_gram1159_run80 := by decide +kernel

private def box36647_14_gram1159_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1159_run80.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a342))).map Grid.toRows)
private def box36647_14_gram1159_run88 : Option (Grid 11) := box36647_14_gram1159_run88Rows.map Grid.ofRows
private theorem box36647_14_gram1159_run88_eq : (box36647_14_gram1159_run80.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a342)) = box36647_14_gram1159_run88 := by decide +kernel

private def box36647_14_gram1159_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1159_run88.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a265))).map Grid.toRows)
private def box36647_14_gram1159_run96 : Option (Grid 11) := box36647_14_gram1159_run96Rows.map Grid.ofRows
private theorem box36647_14_gram1159_run96_eq : (box36647_14_gram1159_run88.bind (run row36647Orientation.signs 8 0xa654a43164313120321021a963a86175a265)) = box36647_14_gram1159_run96 := by decide +kernel

private def box36647_14_gram1159_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1159_run96.bind (run row36647Orientation.signs 1 0xa654))).map Grid.toRows)
private def box36647_14_gram1159_run104 : Option (Grid 11) := box36647_14_gram1159_run104Rows.map Grid.ofRows
private theorem box36647_14_gram1159_run104_eq : (box36647_14_gram1159_run96.bind (run row36647Orientation.signs 1 0xa654)) = box36647_14_gram1159_run104 := by decide +kernel

private theorem box36647_14_gram1159_run : box36647_14_gram1151_right.bind (run row36647Orientation.signs 105 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a2658594986443726172506261526052425140515041324065a843979276217686a561757694859471949864956471546152425140519541504121a954a686a542a57465a26591a485949864865491549562) = box36647_14_gram1159_run104 :=
  run_from_eq row36647Orientation.signs 8 97 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a2658594986443726172506261526052425140515041324065a843979276217686a561757694859471949864956471546152425140519541504121a954a686a542a57465a26591a485949864865491549562 box36647_14_gram1159_run0_eq (run_from_eq row36647Orientation.signs 8 89 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a2658594986443726172506261526052425140515041324065a843979276217686a561757694859471949864956471546152425140519541504121a954a686a542a5 box36647_14_gram1159_run8_eq (run_from_eq row36647Orientation.signs 8 81 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a2658594986443726172506261526052425140515041324065a843979276217686a561757694859471949864956471546152 box36647_14_gram1159_run16_eq (run_from_eq row36647Orientation.signs 8 73 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a2658594986443726172506261526052425140515041324065a843979276217686a5 box36647_14_gram1159_run24_eq (run_from_eq row36647Orientation.signs 8 65 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a26585949864437261725062615260524251 box36647_14_gram1159_run32_eq (run_from_eq row36647Orientation.signs 8 57 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a265 box36647_14_gram1159_run40_eq (run_from_eq row36647Orientation.signs 8 49 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a961 box36647_14_gram1159_run48_eq (run_from_eq row36647Orientation.signs 8 41 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864 box36647_14_gram1159_run56_eq (run_from_eq row36647Orientation.signs 8 33 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051 box36647_14_gram1159_run64_eq (run_from_eq row36647Orientation.signs 8 25 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a2434372 box36647_14_gram1159_run72_eq (run_from_eq row36647Orientation.signs 8 17 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a5 box36647_14_gram1159_run80_eq (run_from_eq row36647Orientation.signs 8 9 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a342 box36647_14_gram1159_run88_eq (run_from_eq row36647Orientation.signs 8 1 0xa654a43164313120321021a963a86175a265 box36647_14_gram1159_run96_eq (box36647_14_gram1159_run104_eq)))))))))))))

def box36647_14_gram1159 : Tree 11 := .close 105 0xa654a43164313120321021a963a86175a26532a491a431a4a2434372a4526152a34292a142a1a9613240312021a965a842a56175a26532a491a485949864a24343729562a4526152a34292a142a1a9614051324065a886a542a5a26591a485949864a2434372956250626052a34292a1a96142514051324065a8217686a542a5a2658594986443726172506261526052425140515041324065a843979276217686a561757694859471949864956471546152425140519541504121a954a686a542a57465a26591a485949864865491549562
private theorem box36647_14_gram1159_checked : box36647_14_gram1159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1151_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1159_run (by decide +kernel)

def box36647_14_gram1151 : Tree 11 := .split 2 0x9541a964 5 6 (151352488492470) box36647_14_gram1152 box36647_14_gram1159
private theorem box36647_14_gram1151_checked : box36647_14_gram1151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1143_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1151_run box36647_14_gram1151_left_eq box36647_14_gram1151_right_eq box36647_14_gram1152_checked box36647_14_gram1159_checked

def box36647_14_gram1143 : Tree 11 := .split 1 0xa451 4 6 (-151352488492470) box36647_14_gram1144 box36647_14_gram1151
theorem box36647_14_gram1143_checked : box36647_14_gram1143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1093_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1143_run box36647_14_gram1143_left_eq box36647_14_gram1143_right_eq box36647_14_gram1144_checked box36647_14_gram1151_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
