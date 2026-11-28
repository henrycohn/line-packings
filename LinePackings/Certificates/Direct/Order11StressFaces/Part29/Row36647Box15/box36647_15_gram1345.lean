module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1293_right.bind (run row36647Orientation.signs 8 0x405150414051504140515041a4514051))).map Grid.toRows)
private def box36647_15_gram1345_run0 : Option (Grid 11) := box36647_15_gram1345_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1345_run0_eq : (box36647_15_gram1293_right.bind (run row36647Orientation.signs 8 0x405150414051504140515041a4514051)) = box36647_15_gram1345_run0 := by decide +kernel

private theorem box36647_15_gram1345_run : box36647_15_gram1293_right.bind (run row36647Orientation.signs 8 0x405150414051504140515041a4514051) = box36647_15_gram1345_run0 :=
  box36647_15_gram1345_run0_eq

private def box36647_15_gram1345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1345_run0 0 0 4 6 (-151981013213558) false).map Grid.toRows)
private def box36647_15_gram1345_left : Option (Grid 11) := box36647_15_gram1345_leftRows.map Grid.ofRows
private theorem box36647_15_gram1345_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1345_run0 0 0 4 6 (-151981013213558) false = box36647_15_gram1345_left := by decide +kernel

private def box36647_15_gram1345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1345_run0 0 0 4 6 (-151981013213558) true).map Grid.toRows)
private def box36647_15_gram1345_right : Option (Grid 11) := box36647_15_gram1345_rightRows.map Grid.ofRows
private theorem box36647_15_gram1345_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1345_run0 0 0 4 6 (-151981013213558) true = box36647_15_gram1345_right := by decide +kernel

private def box36647_15_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1345_left.bind (run row36647Orientation.signs 8 0x91a49154a98698a6a4967465986495648654))).map Grid.toRows)
private def box36647_15_gram1346_run0 : Option (Grid 11) := box36647_15_gram1346_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1346_run0_eq : (box36647_15_gram1345_left.bind (run row36647Orientation.signs 8 0x91a49154a98698a6a4967465986495648654)) = box36647_15_gram1346_run0 := by decide +kernel

private def box36647_15_gram1346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1346_run0.bind (run row36647Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box36647_15_gram1346_run8 : Option (Grid 11) := box36647_15_gram1346_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1346_run8_eq : (box36647_15_gram1346_run0.bind (run row36647Orientation.signs 1 0x91a4)) = box36647_15_gram1346_run8 := by decide +kernel

private theorem box36647_15_gram1346_run : box36647_15_gram1345_left.bind (run row36647Orientation.signs 9 0x91a49154a98698a6a4967465986495648654) = box36647_15_gram1346_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x91a49154a98698a6a4967465986495648654 box36647_15_gram1346_run0_eq (box36647_15_gram1346_run8_eq)

private def box36647_15_gram1346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1346_run8 0 0 5 6 (138126978018794) false).map Grid.toRows)
private def box36647_15_gram1346_left : Option (Grid 11) := box36647_15_gram1346_leftRows.map Grid.ofRows
private theorem box36647_15_gram1346_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1346_run8 0 0 5 6 (138126978018794) false = box36647_15_gram1346_left := by decide +kernel

private def box36647_15_gram1346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1346_run8 0 0 5 6 (138126978018794) true).map Grid.toRows)
private def box36647_15_gram1346_right : Option (Grid 11) := box36647_15_gram1346_rightRows.map Grid.ofRows
private theorem box36647_15_gram1346_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1346_run8 0 0 5 6 (138126978018794) true = box36647_15_gram1346_right := by decide +kernel

private def box36647_15_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1346_left.bind (run row36647Orientation.signs 5 0x615221a985a682a6a265))).map Grid.toRows)
private def box36647_15_gram1347_run0 : Option (Grid 11) := box36647_15_gram1347_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1347_run0_eq : (box36647_15_gram1346_left.bind (run row36647Orientation.signs 5 0x615221a985a682a6a265)) = box36647_15_gram1347_run0 := by decide +kernel

private theorem box36647_15_gram1347_run : box36647_15_gram1346_left.bind (run row36647Orientation.signs 5 0x615221a985a682a6a265) = box36647_15_gram1347_run0 :=
  box36647_15_gram1347_run0_eq

private def box36647_15_gram1347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1347_run0 0 0 4 5 (176538294099918) false).map Grid.toRows)
private def box36647_15_gram1347_left : Option (Grid 11) := box36647_15_gram1347_leftRows.map Grid.ofRows
private theorem box36647_15_gram1347_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1347_run0 0 0 4 5 (176538294099918) false = box36647_15_gram1347_left := by decide +kernel

private def box36647_15_gram1347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1347_run0 0 0 4 5 (176538294099918) true).map Grid.toRows)
private def box36647_15_gram1347_right : Option (Grid 11) := box36647_15_gram1347_rightRows.map Grid.ofRows
private theorem box36647_15_gram1347_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1347_run0 0 0 4 5 (176538294099918) true = box36647_15_gram1347_right := by decide +kernel

private def box36647_15_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1347_left.bind (run row36647Orientation.signs 8 0x81a94382a9614251324021a991a443823240825443724251405121a9a96150414285617581547154))).map Grid.toRows)
private def box36647_15_gram1348_run0 : Option (Grid 11) := box36647_15_gram1348_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1348_run0_eq : (box36647_15_gram1347_left.bind (run row36647Orientation.signs 8 0x81a94382a9614251324021a991a443823240825443724251405121a9a96150414285617581547154)) = box36647_15_gram1348_run0 := by decide +kernel

private def box36647_15_gram1348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1348_run0.bind (run row36647Orientation.signs 8 0x81a94382a9614251324021a991a443823240825443724251))).map Grid.toRows)
private def box36647_15_gram1348_run8 : Option (Grid 11) := box36647_15_gram1348_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1348_run8_eq : (box36647_15_gram1348_run0.bind (run row36647Orientation.signs 8 0x81a94382a9614251324021a991a443823240825443724251)) = box36647_15_gram1348_run8 := by decide +kernel

private def box36647_15_gram1348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1348_run8.bind (run row36647Orientation.signs 4 0x81a94382a9614251))).map Grid.toRows)
private def box36647_15_gram1348_run16 : Option (Grid 11) := box36647_15_gram1348_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1348_run16_eq : (box36647_15_gram1348_run8.bind (run row36647Orientation.signs 4 0x81a94382a9614251)) = box36647_15_gram1348_run16 := by decide +kernel

private theorem box36647_15_gram1348_run : box36647_15_gram1347_left.bind (run row36647Orientation.signs 20 0x81a94382a9614251324021a991a443823240825443724251405121a9a96150414285617581547154) = box36647_15_gram1348_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x81a94382a9614251324021a991a443823240825443724251405121a9a96150414285617581547154 box36647_15_gram1348_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x81a94382a9614251324021a991a443823240825443724251 box36647_15_gram1348_run8_eq (box36647_15_gram1348_run16_eq))

private def box36647_15_gram1348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1348_run16 0 0 4 6 (-176538294099918) false).map Grid.toRows)
private def box36647_15_gram1348_left : Option (Grid 11) := box36647_15_gram1348_leftRows.map Grid.ofRows
private theorem box36647_15_gram1348_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1348_run16 0 0 4 6 (-176538294099918) false = box36647_15_gram1348_left := by decide +kernel

private def box36647_15_gram1348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1348_run16 0 0 4 6 (-176538294099918) true).map Grid.toRows)
private def box36647_15_gram1348_right : Option (Grid 11) := box36647_15_gram1348_rightRows.map Grid.ofRows
private theorem box36647_15_gram1348_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1348_run16 0 0 4 6 (-176538294099918) true = box36647_15_gram1348_right := by decide +kernel

private def box36647_15_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1348_left.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_15_gram1349_run0 : Option (Grid 11) := box36647_15_gram1349_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1349_run0_eq : (box36647_15_gram1348_left.bind (run row36647Orientation.signs 1 0x6054)) = box36647_15_gram1349_run0 := by decide +kernel

private theorem box36647_15_gram1349_run : box36647_15_gram1348_left.bind (run row36647Orientation.signs 1 0x6054) = box36647_15_gram1349_run0 :=
  box36647_15_gram1349_run0_eq

def box36647_15_gram1349 : Tree 11 := .close 1 0x6054
private theorem box36647_15_gram1349_checked : box36647_15_gram1349.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1348_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1349_run (by decide +kernel)

private def box36647_15_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1348_right.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a76142513120321081a921a963a874969276317691a47694618471544382a452a342a96142513240312081a921a963a87496927691a47694618498644382a3423240))).map Grid.toRows)
private def box36647_15_gram1350_run0 : Option (Grid 11) := box36647_15_gram1350_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1350_run0_eq : (box36647_15_gram1348_right.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a76142513120321081a921a963a874969276317691a47694618471544382a452a342a96142513240312081a921a963a87496927691a47694618498644382a3423240)) = box36647_15_gram1350_run0 := by decide +kernel

private def box36647_15_gram1350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1350_run0.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a76142513120321081a921a963a874969276317691a47694618471544382a452a342a96142513240312081a921a963a87496))).map Grid.toRows)
private def box36647_15_gram1350_run8 : Option (Grid 11) := box36647_15_gram1350_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1350_run8_eq : (box36647_15_gram1350_run0.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a76142513120321081a921a963a874969276317691a47694618471544382a452a342a96142513240312081a921a963a87496)) = box36647_15_gram1350_run8 := by decide +kernel

private def box36647_15_gram1350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1350_run8.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a76142513120321081a921a963a874969276317691a47694618471544382a452a342))).map Grid.toRows)
private def box36647_15_gram1350_run16 : Option (Grid 11) := box36647_15_gram1350_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1350_run16_eq : (box36647_15_gram1350_run8.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a76142513120321081a921a963a874969276317691a47694618471544382a452a342)) = box36647_15_gram1350_run16 := by decide +kernel

private def box36647_15_gram1350_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1350_run16.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a76142513120321081a921a963a874969276))).map Grid.toRows)
private def box36647_15_gram1350_run24 : Option (Grid 11) := box36647_15_gram1350_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1350_run24_eq : (box36647_15_gram1350_run16.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a76142513120321081a921a963a874969276)) = box36647_15_gram1350_run24 := by decide +kernel

private def box36647_15_gram1350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1350_run24.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a761))).map Grid.toRows)
private def box36647_15_gram1350_run32 : Option (Grid 11) := box36647_15_gram1350_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1350_run32_eq : (box36647_15_gram1350_run24.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a761)) = box36647_15_gram1350_run32 := by decide +kernel

private def box36647_15_gram1350_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1350_run32.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a4))).map Grid.toRows)
private def box36647_15_gram1350_run40 : Option (Grid 11) := box36647_15_gram1350_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1350_run40_eq : (box36647_15_gram1350_run32.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a4)) = box36647_15_gram1350_run40 := by decide +kernel

private def box36647_15_gram1350_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1350_run40.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a761425131203210))).map Grid.toRows)
private def box36647_15_gram1350_run48 : Option (Grid 11) := box36647_15_gram1350_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1350_run48_eq : (box36647_15_gram1350_run40.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a761425131203210)) = box36647_15_gram1350_run48 := by decide +kernel

private def box36647_15_gram1350_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1350_run48.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a2434382))).map Grid.toRows)
private def box36647_15_gram1350_run56 : Option (Grid 11) := box36647_15_gram1350_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1350_run56_eq : (box36647_15_gram1350_run48.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a2434382)) = box36647_15_gram1350_run56 := by decide +kernel

private def box36647_15_gram1350_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1350_run56.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a674963176))).map Grid.toRows)
private def box36647_15_gram1350_run64 : Option (Grid 11) := box36647_15_gram1350_run64Rows.map Grid.ofRows
private theorem box36647_15_gram1350_run64_eq : (box36647_15_gram1350_run56.bind (run row36647Orientation.signs 8 0x749676947482873276324251321021a963a882a674963176)) = box36647_15_gram1350_run64 := by decide +kernel

private def box36647_15_gram1350_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1350_run64.bind (run row36647Orientation.signs 4 0x7496769474828732))).map Grid.toRows)
private def box36647_15_gram1350_run72 : Option (Grid 11) := box36647_15_gram1350_run72Rows.map Grid.ofRows
private theorem box36647_15_gram1350_run72_eq : (box36647_15_gram1350_run64.bind (run row36647Orientation.signs 4 0x7496769474828732)) = box36647_15_gram1350_run72 := by decide +kernel

private theorem box36647_15_gram1350_run : box36647_15_gram1348_right.bind (run row36647Orientation.signs 76 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a76142513120321081a921a963a874969276317691a47694618471544382a452a342a96142513240312081a921a963a87496927691a47694618498644382a3423240) = box36647_15_gram1350_run72 :=
  run_from_eq row36647Orientation.signs 8 68 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a76142513120321081a921a963a874969276317691a47694618471544382a452a342a96142513240312081a921a963a87496927691a47694618498644382a3423240 box36647_15_gram1350_run0_eq (run_from_eq row36647Orientation.signs 8 60 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a76142513120321081a921a963a874969276317691a47694618471544382a452a342a96142513240312081a921a963a87496 box36647_15_gram1350_run8_eq (run_from_eq row36647Orientation.signs 8 52 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a76142513120321081a921a963a874969276317691a47694618471544382a452a342 box36647_15_gram1350_run16_eq (run_from_eq row36647Orientation.signs 8 44 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a76142513120321081a921a963a874969276 box36647_15_gram1350_run24_eq (run_from_eq row36647Orientation.signs 8 36 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a761 box36647_15_gram1350_run32_eq (run_from_eq row36647Orientation.signs 8 28 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a4 box36647_15_gram1350_run40_eq (run_from_eq row36647Orientation.signs 8 20 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a761425131203210 box36647_15_gram1350_run48_eq (run_from_eq row36647Orientation.signs 8 12 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a2434382 box36647_15_gram1350_run56_eq (run_from_eq row36647Orientation.signs 8 4 0x749676947482873276324251321021a963a882a674963176 box36647_15_gram1350_run64_eq (box36647_15_gram1350_run72_eq)))))))))

def box36647_15_gram1350 : Tree 11 := .close 76 0x749676947482873276324251321021a963a882a67496317672a5a78591a4769482547154a24343826372a3428732a961a76142513120321021a963a8749692763176a475a76591a47694618471544382a452a342a961a76142513120321081a921a963a874969276317691a47694618471544382a452a342a96142513240312081a921a963a87496927691a47694618498644382a3423240
private theorem box36647_15_gram1350_checked : box36647_15_gram1350.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1348_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1350_run (by decide +kernel)

def box36647_15_gram1348 : Tree 11 := .split 20 0x81a94382a9614251324021a991a443823240825443724251405121a9a96150414285617581547154 4 6 (-176538294099918) box36647_15_gram1349 box36647_15_gram1350
private theorem box36647_15_gram1348_checked : box36647_15_gram1348.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1347_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1348_run box36647_15_gram1348_left_eq box36647_15_gram1348_right_eq box36647_15_gram1349_checked box36647_15_gram1350_checked

private def box36647_15_gram1351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1347_right.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_15_gram1351_run0 : Option (Grid 11) := box36647_15_gram1351_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1351_run0_eq : (box36647_15_gram1347_right.bind (run row36647Orientation.signs 1 0x6054)) = box36647_15_gram1351_run0 := by decide +kernel

private theorem box36647_15_gram1351_run : box36647_15_gram1347_right.bind (run row36647Orientation.signs 1 0x6054) = box36647_15_gram1351_run0 :=
  box36647_15_gram1351_run0_eq

def box36647_15_gram1351 : Tree 11 := .close 1 0x6054
private theorem box36647_15_gram1351_checked : box36647_15_gram1351.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1347_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1351_run (by decide +kernel)

def box36647_15_gram1347 : Tree 11 := .split 5 0x615221a985a682a6a265 4 5 (176538294099918) box36647_15_gram1348 box36647_15_gram1351
private theorem box36647_15_gram1347_checked : box36647_15_gram1347.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1346_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1347_run box36647_15_gram1347_left_eq box36647_15_gram1347_right_eq box36647_15_gram1348_checked box36647_15_gram1351_checked

private def box36647_15_gram1352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1346_right.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_15_gram1352_run0 : Option (Grid 11) := box36647_15_gram1352_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1352_run0_eq : (box36647_15_gram1346_right.bind (run row36647Orientation.signs 1 0x6054)) = box36647_15_gram1352_run0 := by decide +kernel

private theorem box36647_15_gram1352_run : box36647_15_gram1346_right.bind (run row36647Orientation.signs 1 0x6054) = box36647_15_gram1352_run0 :=
  box36647_15_gram1352_run0_eq

def box36647_15_gram1352 : Tree 11 := .close 1 0x6054
private theorem box36647_15_gram1352_checked : box36647_15_gram1352.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1346_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1352_run (by decide +kernel)

def box36647_15_gram1346 : Tree 11 := .split 9 0x91a49154a98698a6a4967465986495648654 5 6 (138126978018794) box36647_15_gram1347 box36647_15_gram1352
private theorem box36647_15_gram1346_checked : box36647_15_gram1346.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1345_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1346_run box36647_15_gram1346_left_eq box36647_15_gram1346_right_eq box36647_15_gram1347_checked box36647_15_gram1352_checked

private def box36647_15_gram1353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1345_right.bind (run row36647Orientation.signs 7 0x95419154954191549541a9649564))).map Grid.toRows)
private def box36647_15_gram1353_run0 : Option (Grid 11) := box36647_15_gram1353_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1353_run0_eq : (box36647_15_gram1345_right.bind (run row36647Orientation.signs 7 0x95419154954191549541a9649564)) = box36647_15_gram1353_run0 := by decide +kernel

private theorem box36647_15_gram1353_run : box36647_15_gram1345_right.bind (run row36647Orientation.signs 7 0x95419154954191549541a9649564) = box36647_15_gram1353_run0 :=
  box36647_15_gram1353_run0_eq

private def box36647_15_gram1353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1353_run0 0 0 5 6 (151981013213558) false).map Grid.toRows)
private def box36647_15_gram1353_left : Option (Grid 11) := box36647_15_gram1353_leftRows.map Grid.ofRows
private theorem box36647_15_gram1353_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1353_run0 0 0 5 6 (151981013213558) false = box36647_15_gram1353_left := by decide +kernel

private def box36647_15_gram1353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1353_run0 0 0 5 6 (151981013213558) true).map Grid.toRows)
private def box36647_15_gram1353_right : Option (Grid 11) := box36647_15_gram1353_rightRows.map Grid.ofRows
private theorem box36647_15_gram1353_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1353_run0 0 0 5 6 (151981013213558) true = box36647_15_gram1353_right := by decide +kernel

private def box36647_15_gram1354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1353_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_15_gram1354_run0 : Option (Grid 11) := box36647_15_gram1354_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1354_run0_eq : (box36647_15_gram1353_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram1354_run0 := by decide +kernel

private theorem box36647_15_gram1354_run : box36647_15_gram1353_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram1354_run0 :=
  box36647_15_gram1354_run0_eq

private def box36647_15_gram1354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1354_run0 0 0 4 5 (176538294099918) false).map Grid.toRows)
private def box36647_15_gram1354_left : Option (Grid 11) := box36647_15_gram1354_leftRows.map Grid.ofRows
private theorem box36647_15_gram1354_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1354_run0 0 0 4 5 (176538294099918) false = box36647_15_gram1354_left := by decide +kernel

private def box36647_15_gram1354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1354_run0 0 0 4 5 (176538294099918) true).map Grid.toRows)
private def box36647_15_gram1354_right : Option (Grid 11) := box36647_15_gram1354_rightRows.map Grid.ofRows
private theorem box36647_15_gram1354_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1354_run0 0 0 4 5 (176538294099918) true = box36647_15_gram1354_right := by decide +kernel

private def box36647_15_gram1355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1354_left.bind (run row36647Orientation.signs 8 0x21a9a9616194615221a991a4a9616194615221a991a49154))).map Grid.toRows)
private def box36647_15_gram1355_run0 : Option (Grid 11) := box36647_15_gram1355_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1355_run0_eq : (box36647_15_gram1354_left.bind (run row36647Orientation.signs 8 0x21a9a9616194615221a991a4a9616194615221a991a49154)) = box36647_15_gram1355_run0 := by decide +kernel

private def box36647_15_gram1355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1355_run0.bind (run row36647Orientation.signs 4 0x21a9a96161946152))).map Grid.toRows)
private def box36647_15_gram1355_run8 : Option (Grid 11) := box36647_15_gram1355_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1355_run8_eq : (box36647_15_gram1355_run0.bind (run row36647Orientation.signs 4 0x21a9a96161946152)) = box36647_15_gram1355_run8 := by decide +kernel

private theorem box36647_15_gram1355_run : box36647_15_gram1354_left.bind (run row36647Orientation.signs 12 0x21a9a9616194615221a991a4a9616194615221a991a49154) = box36647_15_gram1355_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x21a9a9616194615221a991a4a9616194615221a991a49154 box36647_15_gram1355_run0_eq (box36647_15_gram1355_run8_eq)

private def box36647_15_gram1355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1355_run8 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram1355_left : Option (Grid 11) := box36647_15_gram1355_leftRows.map Grid.ofRows
private theorem box36647_15_gram1355_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1355_run8 0 0 4 6 (-127423732327198) false = box36647_15_gram1355_left := by decide +kernel

private def box36647_15_gram1355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1355_run8 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram1355_right : Option (Grid 11) := box36647_15_gram1355_rightRows.map Grid.ofRows
private theorem box36647_15_gram1355_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1355_run8 0 0 4 6 (-127423732327198) true = box36647_15_gram1355_right := by decide +kernel

private def box36647_15_gram1356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1355_left.bind (run row36647Orientation.signs 8 0x81a991646152a961618481a921a99164a96191a461a4618481a9986486546152))).map Grid.toRows)
private def box36647_15_gram1356_run0 : Option (Grid 11) := box36647_15_gram1356_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1356_run0_eq : (box36647_15_gram1355_left.bind (run row36647Orientation.signs 8 0x81a991646152a961618481a921a99164a96191a461a4618481a9986486546152)) = box36647_15_gram1356_run0 := by decide +kernel

private def box36647_15_gram1356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1356_run0.bind (run row36647Orientation.signs 8 0x81a991646152a961618481a921a99164))).map Grid.toRows)
private def box36647_15_gram1356_run8 : Option (Grid 11) := box36647_15_gram1356_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1356_run8_eq : (box36647_15_gram1356_run0.bind (run row36647Orientation.signs 8 0x81a991646152a961618481a921a99164)) = box36647_15_gram1356_run8 := by decide +kernel

private theorem box36647_15_gram1356_run : box36647_15_gram1355_left.bind (run row36647Orientation.signs 16 0x81a991646152a961618481a921a99164a96191a461a4618481a9986486546152) = box36647_15_gram1356_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x81a991646152a961618481a921a99164a96191a461a4618481a9986486546152 box36647_15_gram1356_run0_eq (box36647_15_gram1356_run8_eq)

private def box36647_15_gram1356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1356_run8 0 0 5 6 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1356_left : Option (Grid 11) := box36647_15_gram1356_leftRows.map Grid.ofRows
private theorem box36647_15_gram1356_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1356_run8 0 0 5 6 (127423732327198) false = box36647_15_gram1356_left := by decide +kernel

private def box36647_15_gram1356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1356_run8 0 0 5 6 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1356_right : Option (Grid 11) := box36647_15_gram1356_rightRows.map Grid.ofRows
private theorem box36647_15_gram1356_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1356_run8 0 0 5 6 (127423732327198) true = box36647_15_gram1356_right := by decide +kernel

private def box36647_15_gram1357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1356_left.bind (run row36647Orientation.signs 8 0x213021a9927632a491a431a44382a342a961a4614251321021a9429692a491a461a431a4769443824372a961a461425182a642a67465a265216561848254615242513120))).map Grid.toRows)
private def box36647_15_gram1357_run0 : Option (Grid 11) := box36647_15_gram1357_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1357_run0_eq : (box36647_15_gram1356_left.bind (run row36647Orientation.signs 8 0x213021a9927632a491a431a44382a342a961a4614251321021a9429692a491a461a431a4769443824372a961a461425182a642a67465a265216561848254615242513120)) = box36647_15_gram1357_run0 := by decide +kernel

private def box36647_15_gram1357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1357_run0.bind (run row36647Orientation.signs 8 0x213021a9927632a491a431a44382a342a961a4614251321021a9429692a491a461a431a4769443824372a961a461425182a642a6))).map Grid.toRows)
private def box36647_15_gram1357_run8 : Option (Grid 11) := box36647_15_gram1357_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1357_run8_eq : (box36647_15_gram1357_run0.bind (run row36647Orientation.signs 8 0x213021a9927632a491a431a44382a342a961a4614251321021a9429692a491a461a431a4769443824372a961a461425182a642a6)) = box36647_15_gram1357_run8 := by decide +kernel

private def box36647_15_gram1357_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1357_run8.bind (run row36647Orientation.signs 8 0x213021a9927632a491a431a44382a342a961a4614251321021a9429692a491a461a431a4))).map Grid.toRows)
private def box36647_15_gram1357_run16 : Option (Grid 11) := box36647_15_gram1357_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1357_run16_eq : (box36647_15_gram1357_run8.bind (run row36647Orientation.signs 8 0x213021a9927632a491a431a44382a342a961a4614251321021a9429692a491a461a431a4)) = box36647_15_gram1357_run16 := by decide +kernel

private def box36647_15_gram1357_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1357_run16.bind (run row36647Orientation.signs 8 0x213021a9927632a491a431a44382a342a961a461))).map Grid.toRows)
private def box36647_15_gram1357_run24 : Option (Grid 11) := box36647_15_gram1357_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1357_run24_eq : (box36647_15_gram1357_run16.bind (run row36647Orientation.signs 8 0x213021a9927632a491a431a44382a342a961a461)) = box36647_15_gram1357_run24 := by decide +kernel

private def box36647_15_gram1357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1357_run24.bind (run row36647Orientation.signs 2 0x213021a9))).map Grid.toRows)
private def box36647_15_gram1357_run32 : Option (Grid 11) := box36647_15_gram1357_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1357_run32_eq : (box36647_15_gram1357_run24.bind (run row36647Orientation.signs 2 0x213021a9)) = box36647_15_gram1357_run32 := by decide +kernel

private theorem box36647_15_gram1357_run : box36647_15_gram1356_left.bind (run row36647Orientation.signs 34 0x213021a9927632a491a431a44382a342a961a4614251321021a9429692a491a461a431a4769443824372a961a461425182a642a67465a265216561848254615242513120) = box36647_15_gram1357_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x213021a9927632a491a431a44382a342a961a4614251321021a9429692a491a461a431a4769443824372a961a461425182a642a67465a265216561848254615242513120 box36647_15_gram1357_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x213021a9927632a491a431a44382a342a961a4614251321021a9429692a491a461a431a4769443824372a961a461425182a642a6 box36647_15_gram1357_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x213021a9927632a491a431a44382a342a961a4614251321021a9429692a491a461a431a4 box36647_15_gram1357_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x213021a9927632a491a431a44382a342a961a461 box36647_15_gram1357_run24_eq (box36647_15_gram1357_run32_eq))))

def box36647_15_gram1357 : Tree 11 := .close 34 0x213021a9927632a491a431a44382a342a961a4614251321021a9429692a491a461a431a4769443824372a961a461425182a642a67465a265216561848254615242513120
private theorem box36647_15_gram1357_checked : box36647_15_gram1357.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1356_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1357_run (by decide +kernel)

private def box36647_15_gram1358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1356_right.bind (run row36647Orientation.signs 8 0x213021a932a882a686a591a431a482544382a4528542a342a961a461425121a9439782a6927686a542a57685a4657465a26585946184956491648654825461524251))).map Grid.toRows)
private def box36647_15_gram1358_run0 : Option (Grid 11) := box36647_15_gram1358_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1358_run0_eq : (box36647_15_gram1356_right.bind (run row36647Orientation.signs 8 0x213021a932a882a686a591a431a482544382a4528542a342a961a461425121a9439782a6927686a542a57685a4657465a26585946184956491648654825461524251)) = box36647_15_gram1358_run0 := by decide +kernel

private def box36647_15_gram1358_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1358_run0.bind (run row36647Orientation.signs 8 0x213021a932a882a686a591a431a482544382a4528542a342a961a461425121a9439782a6927686a542a57685a4657465a265))).map Grid.toRows)
private def box36647_15_gram1358_run8 : Option (Grid 11) := box36647_15_gram1358_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1358_run8_eq : (box36647_15_gram1358_run0.bind (run row36647Orientation.signs 8 0x213021a932a882a686a591a431a482544382a4528542a342a961a461425121a9439782a6927686a542a57685a4657465a265)) = box36647_15_gram1358_run8 := by decide +kernel

private def box36647_15_gram1358_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1358_run8.bind (run row36647Orientation.signs 8 0x213021a932a882a686a591a431a482544382a4528542a342a961a461425121a94397))).map Grid.toRows)
private def box36647_15_gram1358_run16 : Option (Grid 11) := box36647_15_gram1358_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1358_run16_eq : (box36647_15_gram1358_run8.bind (run row36647Orientation.signs 8 0x213021a932a882a686a591a431a482544382a4528542a342a961a461425121a94397)) = box36647_15_gram1358_run16 := by decide +kernel

private def box36647_15_gram1358_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1358_run16.bind (run row36647Orientation.signs 8 0x213021a932a882a686a591a431a482544382))).map Grid.toRows)
private def box36647_15_gram1358_run24 : Option (Grid 11) := box36647_15_gram1358_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1358_run24_eq : (box36647_15_gram1358_run16.bind (run row36647Orientation.signs 8 0x213021a932a882a686a591a431a482544382)) = box36647_15_gram1358_run24 := by decide +kernel

private def box36647_15_gram1358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1358_run24.bind (run row36647Orientation.signs 1 0x2130))).map Grid.toRows)
private def box36647_15_gram1358_run32 : Option (Grid 11) := box36647_15_gram1358_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1358_run32_eq : (box36647_15_gram1358_run24.bind (run row36647Orientation.signs 1 0x2130)) = box36647_15_gram1358_run32 := by decide +kernel

private theorem box36647_15_gram1358_run : box36647_15_gram1356_right.bind (run row36647Orientation.signs 33 0x213021a932a882a686a591a431a482544382a4528542a342a961a461425121a9439782a6927686a542a57685a4657465a26585946184956491648654825461524251) = box36647_15_gram1358_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x213021a932a882a686a591a431a482544382a4528542a342a961a461425121a9439782a6927686a542a57685a4657465a26585946184956491648654825461524251 box36647_15_gram1358_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x213021a932a882a686a591a431a482544382a4528542a342a961a461425121a9439782a6927686a542a57685a4657465a265 box36647_15_gram1358_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x213021a932a882a686a591a431a482544382a4528542a342a961a461425121a94397 box36647_15_gram1358_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x213021a932a882a686a591a431a482544382 box36647_15_gram1358_run24_eq (box36647_15_gram1358_run32_eq))))

def box36647_15_gram1358 : Tree 11 := .close 33 0x213021a932a882a686a591a431a482544382a4528542a342a961a461425121a9439782a6927686a542a57685a4657465a26585946184956491648654825461524251
private theorem box36647_15_gram1358_checked : box36647_15_gram1358.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1356_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1358_run (by decide +kernel)

def box36647_15_gram1356 : Tree 11 := .split 16 0x81a991646152a961618481a921a99164a96191a461a4618481a9986486546152 5 6 (127423732327198) box36647_15_gram1357 box36647_15_gram1358
private theorem box36647_15_gram1356_checked : box36647_15_gram1356.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1355_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1356_run box36647_15_gram1356_left_eq box36647_15_gram1356_right_eq box36647_15_gram1357_checked box36647_15_gram1358_checked

private def box36647_15_gram1359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1355_right.bind (run row36647Orientation.signs 8 0x219692a491a461a4a264a1646152a961a46142514296216592a461a46194916461524251))).map Grid.toRows)
private def box36647_15_gram1359_run0 : Option (Grid 11) := box36647_15_gram1359_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1359_run0_eq : (box36647_15_gram1355_right.bind (run row36647Orientation.signs 8 0x219692a491a461a4a264a1646152a961a46142514296216592a461a46194916461524251)) = box36647_15_gram1359_run0 := by decide +kernel

private def box36647_15_gram1359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1359_run0.bind (run row36647Orientation.signs 8 0x219692a491a461a4a264a1646152a961a4614251))).map Grid.toRows)
private def box36647_15_gram1359_run8 : Option (Grid 11) := box36647_15_gram1359_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1359_run8_eq : (box36647_15_gram1359_run0.bind (run row36647Orientation.signs 8 0x219692a491a461a4a264a1646152a961a4614251)) = box36647_15_gram1359_run8 := by decide +kernel

private def box36647_15_gram1359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1359_run8.bind (run row36647Orientation.signs 2 0x219692a4))).map Grid.toRows)
private def box36647_15_gram1359_run16 : Option (Grid 11) := box36647_15_gram1359_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1359_run16_eq : (box36647_15_gram1359_run8.bind (run row36647Orientation.signs 2 0x219692a4)) = box36647_15_gram1359_run16 := by decide +kernel

private theorem box36647_15_gram1359_run : box36647_15_gram1355_right.bind (run row36647Orientation.signs 18 0x219692a491a461a4a264a1646152a961a46142514296216592a461a46194916461524251) = box36647_15_gram1359_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x219692a491a461a4a264a1646152a961a46142514296216592a461a46194916461524251 box36647_15_gram1359_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x219692a491a461a4a264a1646152a961a4614251 box36647_15_gram1359_run8_eq (box36647_15_gram1359_run16_eq))

def box36647_15_gram1359 : Tree 11 := .close 18 0x219692a491a461a4a264a1646152a961a46142514296216592a461a46194916461524251
private theorem box36647_15_gram1359_checked : box36647_15_gram1359.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1355_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1359_run (by decide +kernel)

def box36647_15_gram1355 : Tree 11 := .split 12 0x21a9a9616194615221a991a4a9616194615221a991a49154 4 6 (-127423732327198) box36647_15_gram1356 box36647_15_gram1359
private theorem box36647_15_gram1355_checked : box36647_15_gram1355.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1354_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1355_run box36647_15_gram1355_left_eq box36647_15_gram1355_right_eq box36647_15_gram1356_checked box36647_15_gram1359_checked

private def box36647_15_gram1360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1354_right.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a7917691a96195614251954121a981a6a47591a461846152a791a96181a6927661a421a476946194a25471546152425121a942a5746591a4a964986486548154a451))).map Grid.toRows)
private def box36647_15_gram1360_run0 : Option (Grid 11) := box36647_15_gram1360_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1360_run0_eq : (box36647_15_gram1354_right.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a7917691a96195614251954121a981a6a47591a461846152a791a96181a6927661a421a476946194a25471546152425121a942a5746591a4a964986486548154a451)) = box36647_15_gram1360_run0 := by decide +kernel

private def box36647_15_gram1360_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1360_run0.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a7917691a96195614251954121a981a6a47591a461846152a791a96181a6927661a421a476946194a25471546152425121a9))).map Grid.toRows)
private def box36647_15_gram1360_run8 : Option (Grid 11) := box36647_15_gram1360_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1360_run8_eq : (box36647_15_gram1360_run0.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a7917691a96195614251954121a981a6a47591a461846152a791a96181a6927661a421a476946194a25471546152425121a9)) = box36647_15_gram1360_run8 := by decide +kernel

private def box36647_15_gram1360_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1360_run8.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a7917691a96195614251954121a981a6a47591a461846152a791a96181a6927661a4))).map Grid.toRows)
private def box36647_15_gram1360_run16 : Option (Grid 11) := box36647_15_gram1360_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1360_run16_eq : (box36647_15_gram1360_run8.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a7917691a96195614251954121a981a6a47591a461846152a791a96181a6927661a4)) = box36647_15_gram1360_run16 := by decide +kernel

private def box36647_15_gram1360_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1360_run16.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a7917691a96195614251954121a981a6a475))).map Grid.toRows)
private def box36647_15_gram1360_run24 : Option (Grid 11) := box36647_15_gram1360_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1360_run24_eq : (box36647_15_gram1360_run16.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a7917691a96195614251954121a981a6a475)) = box36647_15_gram1360_run24 := by decide +kernel

private def box36647_15_gram1360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1360_run24.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a791))).map Grid.toRows)
private def box36647_15_gram1360_run32 : Option (Grid 11) := box36647_15_gram1360_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1360_run32_eq : (box36647_15_gram1360_run24.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a791)) = box36647_15_gram1360_run32 := by decide +kernel

private def box36647_15_gram1360_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1360_run32.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a48594))).map Grid.toRows)
private def box36647_15_gram1360_run40 : Option (Grid 11) := box36647_15_gram1360_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1360_run40_eq : (box36647_15_gram1360_run32.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a48594)) = box36647_15_gram1360_run40 := by decide +kernel

private def box36647_15_gram1360_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1360_run40.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6))).map Grid.toRows)
private def box36647_15_gram1360_run48 : Option (Grid 11) := box36647_15_gram1360_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1360_run48_eq : (box36647_15_gram1360_run40.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6)) = box36647_15_gram1360_run48 := by decide +kernel

private def box36647_15_gram1360_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1360_run48.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961))).map Grid.toRows)
private def box36647_15_gram1360_run56 : Option (Grid 11) := box36647_15_gram1360_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1360_run56_eq : (box36647_15_gram1360_run48.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961)) = box36647_15_gram1360_run56 := by decide +kernel

private def box36647_15_gram1360_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1360_run56.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a461849854))).map Grid.toRows)
private def box36647_15_gram1360_run64 : Option (Grid 11) := box36647_15_gram1360_run64Rows.map Grid.ofRows
private theorem box36647_15_gram1360_run64_eq : (box36647_15_gram1360_run56.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a461849854)) = box36647_15_gram1360_run64 := by decide +kernel

private def box36647_15_gram1360_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1360_run64.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196))).map Grid.toRows)
private def box36647_15_gram1360_run72 : Option (Grid 11) := box36647_15_gram1360_run72Rows.map Grid.ofRows
private theorem box36647_15_gram1360_run72_eq : (box36647_15_gram1360_run64.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196)) = box36647_15_gram1360_run72 := by decide +kernel

private def box36647_15_gram1360_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1360_run72.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a461848732))).map Grid.toRows)
private def box36647_15_gram1360_run80 : Option (Grid 11) := box36647_15_gram1360_run80Rows.map Grid.ofRows
private theorem box36647_15_gram1360_run80_eq : (box36647_15_gram1360_run72.bind (run row36647Orientation.signs 8 0x21303276317621767195728595a461848732)) = box36647_15_gram1360_run80 := by decide +kernel

private def box36647_15_gram1360_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1360_run80.bind (run row36647Orientation.signs 1 0x2130))).map Grid.toRows)
private def box36647_15_gram1360_run88 : Option (Grid 11) := box36647_15_gram1360_run88Rows.map Grid.ofRows
private theorem box36647_15_gram1360_run88_eq : (box36647_15_gram1360_run80.bind (run row36647Orientation.signs 1 0x2130)) = box36647_15_gram1360_run88 := by decide +kernel

private theorem box36647_15_gram1360_run : box36647_15_gram1354_right.bind (run row36647Orientation.signs 89 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a7917691a96195614251954121a981a6a47591a461846152a791a96181a6927661a421a476946194a25471546152425121a942a5746591a4a964986486548154a451) = box36647_15_gram1360_run88 :=
  run_from_eq row36647Orientation.signs 8 81 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a7917691a96195614251954121a981a6a47591a461846152a791a96181a6927661a421a476946194a25471546152425121a942a5746591a4a964986486548154a451 box36647_15_gram1360_run0_eq (run_from_eq row36647Orientation.signs 8 73 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a7917691a96195614251954121a981a6a47591a461846152a791a96181a6927661a421a476946194a25471546152425121a9 box36647_15_gram1360_run8_eq (run_from_eq row36647Orientation.signs 8 65 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a7917691a96195614251954121a981a6a47591a461846152a791a96181a6927661a4 box36647_15_gram1360_run16_eq (run_from_eq row36647Orientation.signs 8 57 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a7917691a96195614251954121a981a6a475 box36647_15_gram1360_run24_eq (run_from_eq row36647Orientation.signs 8 49 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a791 box36647_15_gram1360_run32_eq (run_from_eq row36647Orientation.signs 8 41 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a48594 box36647_15_gram1360_run40_eq (run_from_eq row36647Orientation.signs 8 33 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6 box36647_15_gram1360_run48_eq (run_from_eq row36647Orientation.signs 8 25 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961 box36647_15_gram1360_run56_eq (run_from_eq row36647Orientation.signs 8 17 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a461849854 box36647_15_gram1360_run64_eq (run_from_eq row36647Orientation.signs 8 9 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196 box36647_15_gram1360_run72_eq (run_from_eq row36647Orientation.signs 8 1 0x21303276317621767195728595a461848732 box36647_15_gram1360_run80_eq (box36647_15_gram1360_run88_eq)))))))))))

def box36647_15_gram1360 : Tree 11 := .close 89 0x21303276317621767195728595a4618487327691a96195618541321063a882a68196317672a57195a26595a491a46184985486528152615276916591a391a291a961956195418541312021a993a863a882a6819692767195a385a47598a491a4859461849854a25482546152534292a1a7917691a96195614251954121a981a6a47591a461846152a791a96181a6927661a421a476946194a25471546152425121a942a5746591a4a964986486548154a451
private theorem box36647_15_gram1360_checked : box36647_15_gram1360.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1354_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1360_run (by decide +kernel)

def box36647_15_gram1354 : Tree 11 := .split 1 0xa265 4 5 (176538294099918) box36647_15_gram1355 box36647_15_gram1360
private theorem box36647_15_gram1354_checked : box36647_15_gram1354.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1353_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1354_run box36647_15_gram1354_left_eq box36647_15_gram1354_right_eq box36647_15_gram1355_checked box36647_15_gram1360_checked

private def box36647_15_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1353_right.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a582a542a56175a265769485947194986495647154506261526052425140519541504121a965a8439754a6927686a57465a26591a4859498648654915495627652))).map Grid.toRows)
private def box36647_15_gram1361_run0 : Option (Grid 11) := box36647_15_gram1361_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1361_run0_eq : (box36647_15_gram1353_right.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a582a542a56175a265769485947194986495647154506261526052425140519541504121a965a8439754a6927686a57465a26591a4859498648654915495627652)) = box36647_15_gram1361_run0 := by decide +kernel

private def box36647_15_gram1361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1361_run0.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a582a542a56175a265769485947194986495647154506261526052425140519541504121a965a8439754a6927686a57465))).map Grid.toRows)
private def box36647_15_gram1361_run8 : Option (Grid 11) := box36647_15_gram1361_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1361_run8_eq : (box36647_15_gram1361_run0.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a582a542a56175a265769485947194986495647154506261526052425140519541504121a965a8439754a6927686a57465)) = box36647_15_gram1361_run8 := by decide +kernel

private def box36647_15_gram1361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1361_run8.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a582a542a56175a265769485947194986495647154506261526052425140519541))).map Grid.toRows)
private def box36647_15_gram1361_run16 : Option (Grid 11) := box36647_15_gram1361_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1361_run16_eq : (box36647_15_gram1361_run8.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a582a542a56175a265769485947194986495647154506261526052425140519541)) = box36647_15_gram1361_run16 := by decide +kernel

private def box36647_15_gram1361_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1361_run16.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a582a542a56175a2657694859471949864))).map Grid.toRows)
private def box36647_15_gram1361_run24 : Option (Grid 11) := box36647_15_gram1361_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1361_run24_eq : (box36647_15_gram1361_run16.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a582a542a56175a2657694859471949864)) = box36647_15_gram1361_run24 := by decide +kernel

private def box36647_15_gram1361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1361_run24.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a5))).map Grid.toRows)
private def box36647_15_gram1361_run32 : Option (Grid 11) := box36647_15_gram1361_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1361_run32_eq : (box36647_15_gram1361_run24.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a5)) = box36647_15_gram1361_run32 := by decide +kernel

private def box36647_15_gram1361_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1361_run32.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a3424251))).map Grid.toRows)
private def box36647_15_gram1361_run40 : Option (Grid 11) := box36647_15_gram1361_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1361_run40_eq : (box36647_15_gram1361_run32.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a3424251)) = box36647_15_gram1361_run40 := by decide +kernel

private def box36647_15_gram1361_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1361_run40.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a48594))).map Grid.toRows)
private def box36647_15_gram1361_run48 : Option (Grid 11) := box36647_15_gram1361_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1361_run48_eq : (box36647_15_gram1361_run40.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a48594)) = box36647_15_gram1361_run48 := by decide +kernel

private def box36647_15_gram1361_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1361_run48.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a85387))).map Grid.toRows)
private def box36647_15_gram1361_run56 : Option (Grid 11) := box36647_15_gram1361_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1361_run56_eq : (box36647_15_gram1361_run48.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a85387)) = box36647_15_gram1361_run56 := by decide +kernel

private def box36647_15_gram1361_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1361_run56.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152))).map Grid.toRows)
private def box36647_15_gram1361_run64 : Option (Grid 11) := box36647_15_gram1361_run64Rows.map Grid.ofRows
private theorem box36647_15_gram1361_run64_eq : (box36647_15_gram1361_run56.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152)) = box36647_15_gram1361_run64 := by decide +kernel

private def box36647_15_gram1361_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1361_run64.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594))).map Grid.toRows)
private def box36647_15_gram1361_run72 : Option (Grid 11) := box36647_15_gram1361_run72Rows.map Grid.ofRows
private theorem box36647_15_gram1361_run72_eq : (box36647_15_gram1361_run64.bind (run row36647Orientation.signs 8 0x86546431312021a963a886a56175a26532a491a431a48594)) = box36647_15_gram1361_run72 := by decide +kernel

private def box36647_15_gram1361_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1361_run72.bind (run row36647Orientation.signs 4 0x86546431312021a9))).map Grid.toRows)
private def box36647_15_gram1361_run80 : Option (Grid 11) := box36647_15_gram1361_run80Rows.map Grid.ofRows
private theorem box36647_15_gram1361_run80_eq : (box36647_15_gram1361_run72.bind (run row36647Orientation.signs 4 0x86546431312021a9)) = box36647_15_gram1361_run80 := by decide +kernel

private theorem box36647_15_gram1361_run : box36647_15_gram1353_right.bind (run row36647Orientation.signs 84 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a582a542a56175a265769485947194986495647154506261526052425140519541504121a965a8439754a6927686a57465a26591a4859498648654915495627652) = box36647_15_gram1361_run80 :=
  run_from_eq row36647Orientation.signs 8 76 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a582a542a56175a265769485947194986495647154506261526052425140519541504121a965a8439754a6927686a57465a26591a4859498648654915495627652 box36647_15_gram1361_run0_eq (run_from_eq row36647Orientation.signs 8 68 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a582a542a56175a265769485947194986495647154506261526052425140519541504121a965a8439754a6927686a57465 box36647_15_gram1361_run8_eq (run_from_eq row36647Orientation.signs 8 60 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a582a542a56175a265769485947194986495647154506261526052425140519541 box36647_15_gram1361_run16_eq (run_from_eq row36647Orientation.signs 8 52 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a582a542a56175a2657694859471949864 box36647_15_gram1361_run24_eq (run_from_eq row36647Orientation.signs 8 44 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a5 box36647_15_gram1361_run32_eq (run_from_eq row36647Orientation.signs 8 36 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a3424251 box36647_15_gram1361_run40_eq (run_from_eq row36647Orientation.signs 8 28 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a48594 box36647_15_gram1361_run48_eq (run_from_eq row36647Orientation.signs 8 20 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a85387 box36647_15_gram1361_run56_eq (run_from_eq row36647Orientation.signs 8 12 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152 box36647_15_gram1361_run64_eq (run_from_eq row36647Orientation.signs 8 4 0x86546431312021a963a886a56175a26532a491a431a48594 box36647_15_gram1361_run72_eq (box36647_15_gram1361_run80_eq))))))))))

def box36647_15_gram1361 : Tree 11 := .close 84 0x86546431312021a963a886a56175a26532a491a431a48594986471545463437295625362a4526152a34292a142a1a961324065a863a8538785a6217686a542a5a265716591a485949864a2434372617261528742a34242514051324065a8a98692768276217686a582a542a56175a265769485947194986495647154506261526052425140519541504121a965a8439754a6927686a57465a26591a4859498648654915495627652
private theorem box36647_15_gram1361_checked : box36647_15_gram1361.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1353_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1361_run (by decide +kernel)

def box36647_15_gram1353 : Tree 11 := .split 7 0x95419154954191549541a9649564 5 6 (151981013213558) box36647_15_gram1354 box36647_15_gram1361
private theorem box36647_15_gram1353_checked : box36647_15_gram1353.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1345_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1353_run box36647_15_gram1353_left_eq box36647_15_gram1353_right_eq box36647_15_gram1354_checked box36647_15_gram1361_checked

def box36647_15_gram1345 : Tree 11 := .split 8 0x405150414051504140515041a4514051 4 6 (-151981013213558) box36647_15_gram1346 box36647_15_gram1353
theorem box36647_15_gram1345_checked : box36647_15_gram1345.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1293_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1345_run box36647_15_gram1345_left_eq box36647_15_gram1345_right_eq box36647_15_gram1346_checked box36647_15_gram1353_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
