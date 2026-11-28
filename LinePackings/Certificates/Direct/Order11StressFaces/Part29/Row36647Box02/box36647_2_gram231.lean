module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

/-! # Gram checks for row 36647 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_2_gram231_run : box36647_2_gram1_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram1_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram1_right

private def box36647_2_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram1_right 0 0 5 6 (92215466141150) false).map Grid.toRows)
private def box36647_2_gram231_left : Option (Grid 11) := box36647_2_gram231_leftRows.map Grid.ofRows
private theorem box36647_2_gram231_left_eq : splitChild? row36647Orientation.signs box36647_2_gram1_right 0 0 5 6 (92215466141150) false = box36647_2_gram231_left := by decide +kernel

private def box36647_2_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram1_right 0 0 5 6 (92215466141150) true).map Grid.toRows)
private def box36647_2_gram231_right : Option (Grid 11) := box36647_2_gram231_rightRows.map Grid.ofRows
private theorem box36647_2_gram231_right_eq : splitChild? row36647Orientation.signs box36647_2_gram1_right 0 0 5 6 (92215466141150) true = box36647_2_gram231_right := by decide +kernel

private def box36647_2_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram231_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_2_gram232_run0 : Option (Grid 11) := box36647_2_gram232_run0Rows.map Grid.ofRows
private theorem box36647_2_gram232_run0_eq : (box36647_2_gram231_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_2_gram232_run0 := by decide +kernel

private theorem box36647_2_gram232_run : box36647_2_gram231_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_2_gram232_run0 :=
  box36647_2_gram232_run0_eq

private def box36647_2_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram232_run0 0 0 4 6 (-40569534647558) false).map Grid.toRows)
private def box36647_2_gram232_left : Option (Grid 11) := box36647_2_gram232_leftRows.map Grid.ofRows
private theorem box36647_2_gram232_left_eq : splitChild? row36647Orientation.signs box36647_2_gram232_run0 0 0 4 6 (-40569534647558) false = box36647_2_gram232_left := by decide +kernel

private def box36647_2_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram232_run0 0 0 4 6 (-40569534647558) true).map Grid.toRows)
private def box36647_2_gram232_right : Option (Grid 11) := box36647_2_gram232_rightRows.map Grid.ofRows
private theorem box36647_2_gram232_right_eq : splitChild? row36647Orientation.signs box36647_2_gram232_run0 0 0 4 6 (-40569534647558) true = box36647_2_gram232_right := by decide +kernel

private def box36647_2_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram232_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_2_gram233_run0 : Option (Grid 11) := box36647_2_gram233_run0Rows.map Grid.ofRows
private theorem box36647_2_gram233_run0_eq : (box36647_2_gram232_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_2_gram233_run0 := by decide +kernel

private theorem box36647_2_gram233_run : box36647_2_gram232_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_2_gram233_run0 :=
  box36647_2_gram233_run0_eq

private def box36647_2_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram233_run0 0 0 4 5 (40569534647557) false).map Grid.toRows)
private def box36647_2_gram233_left : Option (Grid 11) := box36647_2_gram233_leftRows.map Grid.ofRows
private theorem box36647_2_gram233_left_eq : splitChild? row36647Orientation.signs box36647_2_gram233_run0 0 0 4 5 (40569534647557) false = box36647_2_gram233_left := by decide +kernel

private def box36647_2_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram233_run0 0 0 4 5 (40569534647557) true).map Grid.toRows)
private def box36647_2_gram233_right : Option (Grid 11) := box36647_2_gram233_rightRows.map Grid.ofRows
private theorem box36647_2_gram233_right_eq : splitChild? row36647Orientation.signs box36647_2_gram233_run0 0 0 4 5 (40569534647557) true = box36647_2_gram233_right := by decide +kernel

private def box36647_2_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram233_left.bind (run row36647Orientation.signs 4 0x21a6619491549564))).map Grid.toRows)
private def box36647_2_gram234_run0 : Option (Grid 11) := box36647_2_gram234_run0Rows.map Grid.ofRows
private theorem box36647_2_gram234_run0_eq : (box36647_2_gram233_left.bind (run row36647Orientation.signs 4 0x21a6619491549564)) = box36647_2_gram234_run0 := by decide +kernel

private theorem box36647_2_gram234_run : box36647_2_gram233_left.bind (run row36647Orientation.signs 4 0x21a6619491549564) = box36647_2_gram234_run0 :=
  box36647_2_gram234_run0_eq

private def box36647_2_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram234_run0 0 0 5 6 (41446578008334) false).map Grid.toRows)
private def box36647_2_gram234_left : Option (Grid 11) := box36647_2_gram234_leftRows.map Grid.ofRows
private theorem box36647_2_gram234_left_eq : splitChild? row36647Orientation.signs box36647_2_gram234_run0 0 0 5 6 (41446578008334) false = box36647_2_gram234_left := by decide +kernel

private def box36647_2_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram234_run0 0 0 5 6 (41446578008334) true).map Grid.toRows)
private def box36647_2_gram234_right : Option (Grid 11) := box36647_2_gram234_rightRows.map Grid.ofRows
private theorem box36647_2_gram234_right_eq : splitChild? row36647Orientation.signs box36647_2_gram234_run0 0 0 5 6 (41446578008334) true = box36647_2_gram234_right := by decide +kernel

private def box36647_2_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram234_left.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065a964856491648164a9625062a461546192a686a5a4656194a96485649154605465a2a4615461502121a661a5a2659564))).map Grid.toRows)
private def box36647_2_gram235_run0 : Option (Grid 11) := box36647_2_gram235_run0Rows.map Grid.ofRows
private theorem box36647_2_gram235_run0_eq : (box36647_2_gram234_left.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065a964856491648164a9625062a461546192a686a5a4656194a96485649154605465a2a4615461502121a661a5a2659564)) = box36647_2_gram235_run0 := by decide +kernel

private def box36647_2_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram235_run0.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065a964856491648164a9625062a461546192a686a5a4656194a964856491546054))).map Grid.toRows)
private def box36647_2_gram235_run8 : Option (Grid 11) := box36647_2_gram235_run8Rows.map Grid.ofRows
private theorem box36647_2_gram235_run8_eq : (box36647_2_gram235_run0.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065a964856491648164a9625062a461546192a686a5a4656194a964856491546054)) = box36647_2_gram235_run8 := by decide +kernel

private def box36647_2_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram235_run8.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065a964856491648164a9625062a4615461))).map Grid.toRows)
private def box36647_2_gram235_run16 : Option (Grid 11) := box36647_2_gram235_run16Rows.map Grid.ofRows
private theorem box36647_2_gram235_run16_eq : (box36647_2_gram235_run8.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065a964856491648164a9625062a4615461)) = box36647_2_gram235_run16 := by decide +kernel

private def box36647_2_gram235_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram235_run16.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065))).map Grid.toRows)
private def box36647_2_gram235_run24 : Option (Grid 11) := box36647_2_gram235_run24Rows.map Grid.ofRows
private theorem box36647_2_gram235_run24_eq : (box36647_2_gram235_run16.bind (run row36647Orientation.signs 8 0x80738792709280626052984286a1506190416041421092a682a54065)) = box36647_2_gram235_run24 := by decide +kernel

private def box36647_2_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram235_run24.bind (run row36647Orientation.signs 6 0x807387927092806260529842))).map Grid.toRows)
private def box36647_2_gram235_run32 : Option (Grid 11) := box36647_2_gram235_run32Rows.map Grid.ofRows
private theorem box36647_2_gram235_run32_eq : (box36647_2_gram235_run24.bind (run row36647Orientation.signs 6 0x807387927092806260529842)) = box36647_2_gram235_run32 := by decide +kernel

private theorem box36647_2_gram235_run : box36647_2_gram234_left.bind (run row36647Orientation.signs 38 0x80738792709280626052984286a1506190416041421092a682a54065a964856491648164a9625062a461546192a686a5a4656194a96485649154605465a2a4615461502121a661a5a2659564) = box36647_2_gram235_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x80738792709280626052984286a1506190416041421092a682a54065a964856491648164a9625062a461546192a686a5a4656194a96485649154605465a2a4615461502121a661a5a2659564 box36647_2_gram235_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x80738792709280626052984286a1506190416041421092a682a54065a964856491648164a9625062a461546192a686a5a4656194a964856491546054 box36647_2_gram235_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x80738792709280626052984286a1506190416041421092a682a54065a964856491648164a9625062a4615461 box36647_2_gram235_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x80738792709280626052984286a1506190416041421092a682a54065 box36647_2_gram235_run24_eq (box36647_2_gram235_run32_eq))))

def box36647_2_gram235 : Tree 11 := .close 38 0x80738792709280626052984286a1506190416041421092a682a54065a964856491648164a9625062a461546192a686a5a4656194a96485649154605465a2a4615461502121a661a5a2659564
private theorem box36647_2_gram235_checked : box36647_2_gram235.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram234_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram235_run (by decide +kernel)

private def box36647_2_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram234_right.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062a46154615061604192a691a686a540656194a964856460545062a461604191a6406586a46194a9646054a461502191a621a6619491a6a964a461a26542656152))).map Grid.toRows)
private def box36647_2_gram236_run0 : Option (Grid 11) := box36647_2_gram236_run0Rows.map Grid.ofRows
private theorem box36647_2_gram236_run0_eq : (box36647_2_gram234_right.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062a46154615061604192a691a686a540656194a964856460545062a461604191a6406586a46194a9646054a461502191a621a6619491a6a964a461a26542656152)) = box36647_2_gram236_run0 := by decide +kernel

private def box36647_2_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram236_run0.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062a46154615061604192a691a686a540656194a964856460545062a461604191a6406586a46194a9646054a461502191a6))).map Grid.toRows)
private def box36647_2_gram236_run8 : Option (Grid 11) := box36647_2_gram236_run8Rows.map Grid.ofRows
private theorem box36647_2_gram236_run8_eq : (box36647_2_gram236_run0.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062a46154615061604192a691a686a540656194a964856460545062a461604191a6406586a46194a9646054a461502191a6)) = box36647_2_gram236_run8 := by decide +kernel

private def box36647_2_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram236_run8.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062a46154615061604192a691a686a540656194a964856460545062a461604191a6))).map Grid.toRows)
private def box36647_2_gram236_run16 : Option (Grid 11) := box36647_2_gram236_run16Rows.map Grid.ofRows
private theorem box36647_2_gram236_run16_eq : (box36647_2_gram236_run8.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062a46154615061604192a691a686a540656194a964856460545062a461604191a6)) = box36647_2_gram236_run16 := by decide +kernel

private def box36647_2_gram236_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram236_run16.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062a46154615061604192a691a686a54065))).map Grid.toRows)
private def box36647_2_gram236_run24 : Option (Grid 11) := box36647_2_gram236_run24Rows.map Grid.ofRows
private theorem box36647_2_gram236_run24_eq : (box36647_2_gram236_run16.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062a46154615061604192a691a686a54065)) = box36647_2_gram236_run24 := by decide +kernel

private def box36647_2_gram236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram236_run24.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062))).map Grid.toRows)
private def box36647_2_gram236_run32 : Option (Grid 11) := box36647_2_gram236_run32Rows.map Grid.ofRows
private theorem box36647_2_gram236_run32_eq : (box36647_2_gram236_run24.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062)) = box36647_2_gram236_run32 := by decide +kernel

private def box36647_2_gram236_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram236_run32.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a6))).map Grid.toRows)
private def box36647_2_gram236_run40 : Option (Grid 11) := box36647_2_gram236_run40Rows.map Grid.ofRows
private theorem box36647_2_gram236_run40_eq : (box36647_2_gram236_run32.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a6)) = box36647_2_gram236_run40 := by decide +kernel

private def box36647_2_gram236_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram236_run40.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a9647492))).map Grid.toRows)
private def box36647_2_gram236_run48 : Option (Grid 11) := box36647_2_gram236_run48Rows.map Grid.ofRows
private theorem box36647_2_gram236_run48_eq : (box36647_2_gram236_run40.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a9647492)) = box36647_2_gram236_run48 := by decide +kernel

private def box36647_2_gram236_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram236_run48.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061))).map Grid.toRows)
private def box36647_2_gram236_run56 : Option (Grid 11) := box36647_2_gram236_run56Rows.map Grid.ofRows
private theorem box36647_2_gram236_run56_eq : (box36647_2_gram236_run48.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061)) = box36647_2_gram236_run56 := by decide +kernel

private def box36647_2_gram236_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram236_run56.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a26540656194856492649164))).map Grid.toRows)
private def box36647_2_gram236_run64 : Option (Grid 11) := box36647_2_gram236_run64Rows.map Grid.ofRows
private theorem box36647_2_gram236_run64_eq : (box36647_2_gram236_run56.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210749682a5a26540656194856492649164)) = box36647_2_gram236_run64 := by decide +kernel

private def box36647_2_gram236_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram236_run64.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210))).map Grid.toRows)
private def box36647_2_gram236_run72 : Option (Grid 11) := box36647_2_gram236_run72Rows.map Grid.ofRows
private theorem box36647_2_gram236_run72_eq : (box36647_2_gram236_run64.bind (run row36647Orientation.signs 8 0x80737092906280626052874286a15061904160414210)) = box36647_2_gram236_run72 := by decide +kernel

private def box36647_2_gram236_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram236_run72.bind (run row36647Orientation.signs 3 0x807370929062))).map Grid.toRows)
private def box36647_2_gram236_run80 : Option (Grid 11) := box36647_2_gram236_run80Rows.map Grid.ofRows
private theorem box36647_2_gram236_run80_eq : (box36647_2_gram236_run72.bind (run row36647Orientation.signs 3 0x807370929062)) = box36647_2_gram236_run80 := by decide +kernel

private theorem box36647_2_gram236_run : box36647_2_gram234_right.bind (run row36647Orientation.signs 83 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062a46154615061604192a691a686a540656194a964856460545062a461604191a6406586a46194a9646054a461502191a621a6619491a6a964a461a26542656152) = box36647_2_gram236_run80 :=
  run_from_eq row36647Orientation.signs 8 75 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062a46154615061604192a691a686a540656194a964856460545062a461604191a6406586a46194a9646054a461502191a621a6619491a6a964a461a26542656152 box36647_2_gram236_run0_eq (run_from_eq row36647Orientation.signs 8 67 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062a46154615061604192a691a686a540656194a964856460545062a461604191a6406586a46194a9646054a461502191a6 box36647_2_gram236_run8_eq (run_from_eq row36647Orientation.signs 8 59 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062a46154615061604192a691a686a540656194a964856460545062a461604191a6 box36647_2_gram236_run16_eq (run_from_eq row36647Orientation.signs 8 51 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062a46154615061604192a691a686a54065 box36647_2_gram236_run24_eq (run_from_eq row36647Orientation.signs 8 43 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062 box36647_2_gram236_run32_eq (run_from_eq row36647Orientation.signs 8 35 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a6 box36647_2_gram236_run40_eq (run_from_eq row36647Orientation.signs 8 27 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a9647492 box36647_2_gram236_run48_eq (run_from_eq row36647Orientation.signs 8 19 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061 box36647_2_gram236_run56_eq (run_from_eq row36647Orientation.signs 8 11 0x80737092906280626052874286a15061904160414210749682a5a26540656194856492649164 box36647_2_gram236_run64_eq (run_from_eq row36647Orientation.signs 8 3 0x80737092906280626052874286a15061904160414210 box36647_2_gram236_run72_eq (box36647_2_gram236_run80_eq))))))))))

def box36647_2_gram236 : Tree 11 := .close 83 0x80737092906280626052874286a15061904160414210749682a5a2654065619485649264916481646452615260527642654254615061421091a686a5426540656194a964749250626052a461546150616041421092a691a640656194a9648564605476925062a46154615061604192a691a686a540656194a964856460545062a461604191a6406586a46194a9646054a461502191a621a6619491a6a964a461a26542656152
private theorem box36647_2_gram236_checked : box36647_2_gram236.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram234_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram236_run (by decide +kernel)

def box36647_2_gram234 : Tree 11 := .split 4 0x21a6619491549564 5 6 (41446578008334) box36647_2_gram235 box36647_2_gram236
private theorem box36647_2_gram234_checked : box36647_2_gram234.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram233_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram234_run box36647_2_gram234_left_eq box36647_2_gram234_right_eq box36647_2_gram235_checked box36647_2_gram236_checked

private def box36647_2_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram233_right.bind (run row36647Orientation.signs 5 0x42a6a452a26565424251))).map Grid.toRows)
private def box36647_2_gram237_run0 : Option (Grid 11) := box36647_2_gram237_run0Rows.map Grid.ofRows
private theorem box36647_2_gram237_run0_eq : (box36647_2_gram233_right.bind (run row36647Orientation.signs 5 0x42a6a452a26565424251)) = box36647_2_gram237_run0 := by decide +kernel

private theorem box36647_2_gram237_run : box36647_2_gram233_right.bind (run row36647Orientation.signs 5 0x42a6a452a26565424251) = box36647_2_gram237_run0 :=
  box36647_2_gram237_run0_eq

private def box36647_2_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram237_run0 0 0 5 6 (36359712036879) false).map Grid.toRows)
private def box36647_2_gram237_left : Option (Grid 11) := box36647_2_gram237_leftRows.map Grid.ofRows
private theorem box36647_2_gram237_left_eq : splitChild? row36647Orientation.signs box36647_2_gram237_run0 0 0 5 6 (36359712036879) false = box36647_2_gram237_left := by decide +kernel

private def box36647_2_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram237_run0 0 0 5 6 (36359712036879) true).map Grid.toRows)
private def box36647_2_gram237_right : Option (Grid 11) := box36647_2_gram237_rightRows.map Grid.ofRows
private theorem box36647_2_gram237_right_eq : splitChild? row36647Orientation.signs box36647_2_gram237_run0 0 0 5 6 (36359712036879) true = box36647_2_gram237_right := by decide +kernel

private def box36647_2_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram237_left.bind (run row36647Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box36647_2_gram238_run0 : Option (Grid 11) := box36647_2_gram238_run0Rows.map Grid.ofRows
private theorem box36647_2_gram238_run0_eq : (box36647_2_gram237_left.bind (run row36647Orientation.signs 2 0xa652a265)) = box36647_2_gram238_run0 := by decide +kernel

private theorem box36647_2_gram238_run : box36647_2_gram237_left.bind (run row36647Orientation.signs 2 0xa652a265) = box36647_2_gram238_run0 :=
  box36647_2_gram238_run0_eq

def box36647_2_gram238 : Tree 11 := .close 2 0xa652a265
private theorem box36647_2_gram238_checked : box36647_2_gram238.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram237_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram238_run (by decide +kernel)

private def box36647_2_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram237_right.bind (run row36647Orientation.signs 8 0x425121a6619491545462426595646452))).map Grid.toRows)
private def box36647_2_gram239_run0 : Option (Grid 11) := box36647_2_gram239_run0Rows.map Grid.ofRows
private theorem box36647_2_gram239_run0_eq : (box36647_2_gram237_right.bind (run row36647Orientation.signs 8 0x425121a6619491545462426595646452)) = box36647_2_gram239_run0 := by decide +kernel

private theorem box36647_2_gram239_run : box36647_2_gram237_right.bind (run row36647Orientation.signs 8 0x425121a6619491545462426595646452) = box36647_2_gram239_run0 :=
  box36647_2_gram239_run0_eq

def box36647_2_gram239 : Tree 11 := .close 8 0x425121a6619491545462426595646452
private theorem box36647_2_gram239_checked : box36647_2_gram239.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram237_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram239_run (by decide +kernel)

def box36647_2_gram237 : Tree 11 := .split 5 0x42a6a452a26565424251 5 6 (36359712036879) box36647_2_gram238 box36647_2_gram239
private theorem box36647_2_gram237_checked : box36647_2_gram237.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram233_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram237_run box36647_2_gram237_left_eq box36647_2_gram237_right_eq box36647_2_gram238_checked box36647_2_gram239_checked

def box36647_2_gram233 : Tree 11 := .split 1 0x42a6 4 5 (40569534647557) box36647_2_gram234 box36647_2_gram237
private theorem box36647_2_gram233_checked : box36647_2_gram233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram232_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram233_run box36647_2_gram233_left_eq box36647_2_gram233_right_eq box36647_2_gram234_checked box36647_2_gram237_checked

private def box36647_2_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram232_right.bind (run row36647Orientation.signs 8 0x769292a6a964a462429692a6a964a462429692a6a964a462429692a621a66184a964))).map Grid.toRows)
private def box36647_2_gram240_run0 : Option (Grid 11) := box36647_2_gram240_run0Rows.map Grid.ofRows
private theorem box36647_2_gram240_run0_eq : (box36647_2_gram232_right.bind (run row36647Orientation.signs 8 0x769292a6a964a462429692a6a964a462429692a6a964a462429692a621a66184a964)) = box36647_2_gram240_run0 := by decide +kernel

private def box36647_2_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram240_run0.bind (run row36647Orientation.signs 8 0x769292a6a964a462429692a6a964a4624296))).map Grid.toRows)
private def box36647_2_gram240_run8 : Option (Grid 11) := box36647_2_gram240_run8Rows.map Grid.ofRows
private theorem box36647_2_gram240_run8_eq : (box36647_2_gram240_run0.bind (run row36647Orientation.signs 8 0x769292a6a964a462429692a6a964a4624296)) = box36647_2_gram240_run8 := by decide +kernel

private def box36647_2_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram240_run8.bind (run row36647Orientation.signs 1 0x7692))).map Grid.toRows)
private def box36647_2_gram240_run16 : Option (Grid 11) := box36647_2_gram240_run16Rows.map Grid.ofRows
private theorem box36647_2_gram240_run16_eq : (box36647_2_gram240_run8.bind (run row36647Orientation.signs 1 0x7692)) = box36647_2_gram240_run16 := by decide +kernel

private theorem box36647_2_gram240_run : box36647_2_gram232_right.bind (run row36647Orientation.signs 17 0x769292a6a964a462429692a6a964a462429692a6a964a462429692a621a66184a964) = box36647_2_gram240_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x769292a6a964a462429692a6a964a462429692a6a964a462429692a621a66184a964 box36647_2_gram240_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x769292a6a964a462429692a6a964a4624296 box36647_2_gram240_run8_eq (box36647_2_gram240_run16_eq))

private def box36647_2_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram240_run16 0 0 4 5 (40569534647557) false).map Grid.toRows)
private def box36647_2_gram240_left : Option (Grid 11) := box36647_2_gram240_leftRows.map Grid.ofRows
private theorem box36647_2_gram240_left_eq : splitChild? row36647Orientation.signs box36647_2_gram240_run16 0 0 4 5 (40569534647557) false = box36647_2_gram240_left := by decide +kernel

private def box36647_2_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram240_run16 0 0 4 5 (40569534647557) true).map Grid.toRows)
private def box36647_2_gram240_right : Option (Grid 11) := box36647_2_gram240_rightRows.map Grid.ofRows
private theorem box36647_2_gram240_right_eq : splitChild? row36647Orientation.signs box36647_2_gram240_run16 0 0 4 5 (40569534647557) true = box36647_2_gram240_right := by decide +kernel

private def box36647_2_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram240_left.bind (run row36647Orientation.signs 8 0x42969275956472647692749264729562746292a6a29672966574a964726476547492a45265424251))).map Grid.toRows)
private def box36647_2_gram241_run0 : Option (Grid 11) := box36647_2_gram241_run0Rows.map Grid.ofRows
private theorem box36647_2_gram241_run0_eq : (box36647_2_gram240_left.bind (run row36647Orientation.signs 8 0x42969275956472647692749264729562746292a6a29672966574a964726476547492a45265424251)) = box36647_2_gram241_run0 := by decide +kernel

private def box36647_2_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram241_run0.bind (run row36647Orientation.signs 8 0x42969275956472647692749264729562746292a6a2967296))).map Grid.toRows)
private def box36647_2_gram241_run8 : Option (Grid 11) := box36647_2_gram241_run8Rows.map Grid.ofRows
private theorem box36647_2_gram241_run8_eq : (box36647_2_gram241_run0.bind (run row36647Orientation.signs 8 0x42969275956472647692749264729562746292a6a2967296)) = box36647_2_gram241_run8 := by decide +kernel

private def box36647_2_gram241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram241_run8.bind (run row36647Orientation.signs 4 0x4296927595647264))).map Grid.toRows)
private def box36647_2_gram241_run16 : Option (Grid 11) := box36647_2_gram241_run16Rows.map Grid.ofRows
private theorem box36647_2_gram241_run16_eq : (box36647_2_gram241_run8.bind (run row36647Orientation.signs 4 0x4296927595647264)) = box36647_2_gram241_run16 := by decide +kernel

private theorem box36647_2_gram241_run : box36647_2_gram240_left.bind (run row36647Orientation.signs 20 0x42969275956472647692749264729562746292a6a29672966574a964726476547492a45265424251) = box36647_2_gram241_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x42969275956472647692749264729562746292a6a29672966574a964726476547492a45265424251 box36647_2_gram241_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x42969275956472647692749264729562746292a6a2967296 box36647_2_gram241_run8_eq (box36647_2_gram241_run16_eq))

def box36647_2_gram241 : Tree 11 := .close 20 0x42969275956472647692749264729562746292a6a29672966574a964726476547492a45265424251
private theorem box36647_2_gram241_checked : box36647_2_gram241.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram240_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram241_run (by decide +kernel)

private def box36647_2_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram240_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_2_gram242_run0 : Option (Grid 11) := box36647_2_gram242_run0Rows.map Grid.ofRows
private theorem box36647_2_gram242_run0_eq : (box36647_2_gram240_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_2_gram242_run0 := by decide +kernel

private theorem box36647_2_gram242_run : box36647_2_gram240_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_2_gram242_run0 :=
  box36647_2_gram242_run0_eq

def box36647_2_gram242 : Tree 11 := .close 1 0x4251
private theorem box36647_2_gram242_checked : box36647_2_gram242.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram240_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram242_run (by decide +kernel)

def box36647_2_gram240 : Tree 11 := .split 17 0x769292a6a964a462429692a6a964a462429692a6a964a462429692a621a66184a964 4 5 (40569534647557) box36647_2_gram241 box36647_2_gram242
private theorem box36647_2_gram240_checked : box36647_2_gram240.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram232_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram240_run box36647_2_gram240_left_eq box36647_2_gram240_right_eq box36647_2_gram241_checked box36647_2_gram242_checked

def box36647_2_gram232 : Tree 11 := .split 2 0x61a5a265 4 6 (-40569534647558) box36647_2_gram233 box36647_2_gram240
private theorem box36647_2_gram232_checked : box36647_2_gram232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram231_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram232_run box36647_2_gram232_left_eq box36647_2_gram232_right_eq box36647_2_gram233_checked box36647_2_gram240_checked

private def box36647_2_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram231_right.bind (run row36647Orientation.signs 1 0x9276))).map Grid.toRows)
private def box36647_2_gram243_run0 : Option (Grid 11) := box36647_2_gram243_run0Rows.map Grid.ofRows
private theorem box36647_2_gram243_run0_eq : (box36647_2_gram231_right.bind (run row36647Orientation.signs 1 0x9276)) = box36647_2_gram243_run0 := by decide +kernel

private theorem box36647_2_gram243_run : box36647_2_gram231_right.bind (run row36647Orientation.signs 1 0x9276) = box36647_2_gram243_run0 :=
  box36647_2_gram243_run0_eq

private def box36647_2_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram243_run0 0 0 4 6 (-40569534647558) false).map Grid.toRows)
private def box36647_2_gram243_left : Option (Grid 11) := box36647_2_gram243_leftRows.map Grid.ofRows
private theorem box36647_2_gram243_left_eq : splitChild? row36647Orientation.signs box36647_2_gram243_run0 0 0 4 6 (-40569534647558) false = box36647_2_gram243_left := by decide +kernel

private def box36647_2_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram243_run0 0 0 4 6 (-40569534647558) true).map Grid.toRows)
private def box36647_2_gram243_right : Option (Grid 11) := box36647_2_gram243_rightRows.map Grid.ofRows
private theorem box36647_2_gram243_right_eq : splitChild? row36647Orientation.signs box36647_2_gram243_run0 0 0 4 6 (-40569534647558) true = box36647_2_gram243_right := by decide +kernel

private theorem box36647_2_gram244_run : box36647_2_gram243_left.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram243_left :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram243_left

private def box36647_2_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram243_left 0 0 5 6 (143861397634743) false).map Grid.toRows)
private def box36647_2_gram244_left : Option (Grid 11) := box36647_2_gram244_leftRows.map Grid.ofRows
private theorem box36647_2_gram244_left_eq : splitChild? row36647Orientation.signs box36647_2_gram243_left 0 0 5 6 (143861397634743) false = box36647_2_gram244_left := by decide +kernel

private def box36647_2_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram243_left 0 0 5 6 (143861397634743) true).map Grid.toRows)
private def box36647_2_gram244_right : Option (Grid 11) := box36647_2_gram244_rightRows.map Grid.ofRows
private theorem box36647_2_gram244_right_eq : splitChild? row36647Orientation.signs box36647_2_gram243_left 0 0 5 6 (143861397634743) true = box36647_2_gram244_right := by decide +kernel

private def box36647_2_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram244_left.bind (run row36647Orientation.signs 3 0x426542a6a265))).map Grid.toRows)
private def box36647_2_gram245_run0 : Option (Grid 11) := box36647_2_gram245_run0Rows.map Grid.ofRows
private theorem box36647_2_gram245_run0_eq : (box36647_2_gram244_left.bind (run row36647Orientation.signs 3 0x426542a6a265)) = box36647_2_gram245_run0 := by decide +kernel

private theorem box36647_2_gram245_run : box36647_2_gram244_left.bind (run row36647Orientation.signs 3 0x426542a6a265) = box36647_2_gram245_run0 :=
  box36647_2_gram245_run0_eq

private def box36647_2_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram245_run0 0 0 4 5 (40569534647557) false).map Grid.toRows)
private def box36647_2_gram245_left : Option (Grid 11) := box36647_2_gram245_leftRows.map Grid.ofRows
private theorem box36647_2_gram245_left_eq : splitChild? row36647Orientation.signs box36647_2_gram245_run0 0 0 4 5 (40569534647557) false = box36647_2_gram245_left := by decide +kernel

private def box36647_2_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram245_run0 0 0 4 5 (40569534647557) true).map Grid.toRows)
private def box36647_2_gram245_right : Option (Grid 11) := box36647_2_gram245_rightRows.map Grid.ofRows
private theorem box36647_2_gram245_right_eq : splitChild? row36647Orientation.signs box36647_2_gram245_run0 0 0 4 5 (40569534647557) true = box36647_2_gram245_right := by decide +kernel

private def box36647_2_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram245_left.bind (run row36647Orientation.signs 8 0x9164645261526542425121a6a2656194915461542154546265424251))).map Grid.toRows)
private def box36647_2_gram246_run0 : Option (Grid 11) := box36647_2_gram246_run0Rows.map Grid.ofRows
private theorem box36647_2_gram246_run0_eq : (box36647_2_gram245_left.bind (run row36647Orientation.signs 8 0x9164645261526542425121a6a2656194915461542154546265424251)) = box36647_2_gram246_run0 := by decide +kernel

private def box36647_2_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram246_run0.bind (run row36647Orientation.signs 6 0x9164645261526542425121a6))).map Grid.toRows)
private def box36647_2_gram246_run8 : Option (Grid 11) := box36647_2_gram246_run8Rows.map Grid.ofRows
private theorem box36647_2_gram246_run8_eq : (box36647_2_gram246_run0.bind (run row36647Orientation.signs 6 0x9164645261526542425121a6)) = box36647_2_gram246_run8 := by decide +kernel

private theorem box36647_2_gram246_run : box36647_2_gram245_left.bind (run row36647Orientation.signs 14 0x9164645261526542425121a6a2656194915461542154546265424251) = box36647_2_gram246_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x9164645261526542425121a6a2656194915461542154546265424251 box36647_2_gram246_run0_eq (box36647_2_gram246_run8_eq)

def box36647_2_gram246 : Tree 11 := .close 14 0x9164645261526542425121a6a2656194915461542154546265424251
private theorem box36647_2_gram246_checked : box36647_2_gram246.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram245_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram246_run (by decide +kernel)

private def box36647_2_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram245_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_2_gram247_run0 : Option (Grid 11) := box36647_2_gram247_run0Rows.map Grid.ofRows
private theorem box36647_2_gram247_run0_eq : (box36647_2_gram245_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_2_gram247_run0 := by decide +kernel

private theorem box36647_2_gram247_run : box36647_2_gram245_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_2_gram247_run0 :=
  box36647_2_gram247_run0_eq

def box36647_2_gram247 : Tree 11 := .close 2 0x65424251
private theorem box36647_2_gram247_checked : box36647_2_gram247.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram245_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram247_run (by decide +kernel)

def box36647_2_gram245 : Tree 11 := .split 3 0x426542a6a265 4 5 (40569534647557) box36647_2_gram246 box36647_2_gram247
private theorem box36647_2_gram245_checked : box36647_2_gram245.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram244_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram245_run box36647_2_gram245_left_eq box36647_2_gram245_right_eq box36647_2_gram246_checked box36647_2_gram247_checked

private def box36647_2_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram244_right.bind (run row36647Orientation.signs 8 0x21505062605242969276a265506276526052))).map Grid.toRows)
private def box36647_2_gram248_run0 : Option (Grid 11) := box36647_2_gram248_run0Rows.map Grid.ofRows
private theorem box36647_2_gram248_run0_eq : (box36647_2_gram244_right.bind (run row36647Orientation.signs 8 0x21505062605242969276a265506276526052)) = box36647_2_gram248_run0 := by decide +kernel

private def box36647_2_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram248_run0.bind (run row36647Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36647_2_gram248_run8 : Option (Grid 11) := box36647_2_gram248_run8Rows.map Grid.ofRows
private theorem box36647_2_gram248_run8_eq : (box36647_2_gram248_run0.bind (run row36647Orientation.signs 1 0x2150)) = box36647_2_gram248_run8 := by decide +kernel

private theorem box36647_2_gram248_run : box36647_2_gram244_right.bind (run row36647Orientation.signs 9 0x21505062605242969276a265506276526052) = box36647_2_gram248_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x21505062605242969276a265506276526052 box36647_2_gram248_run0_eq (box36647_2_gram248_run8_eq)

private def box36647_2_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram248_run8 0 0 4 5 (40569534647557) false).map Grid.toRows)
private def box36647_2_gram248_left : Option (Grid 11) := box36647_2_gram248_leftRows.map Grid.ofRows
private theorem box36647_2_gram248_left_eq : splitChild? row36647Orientation.signs box36647_2_gram248_run8 0 0 4 5 (40569534647557) false = box36647_2_gram248_left := by decide +kernel

private def box36647_2_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram248_run8 0 0 4 5 (40569534647557) true).map Grid.toRows)
private def box36647_2_gram248_right : Option (Grid 11) := box36647_2_gram248_rightRows.map Grid.ofRows
private theorem box36647_2_gram248_right_eq : splitChild? row36647Orientation.signs box36647_2_gram248_run8 0 0 4 5 (40569534647557) true = box36647_2_gram248_right := by decide +kernel

private def box36647_2_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram248_left.bind (run row36647Orientation.signs 8 0x425121a5a26542655462654242a6a4654251))).map Grid.toRows)
private def box36647_2_gram249_run0 : Option (Grid 11) := box36647_2_gram249_run0Rows.map Grid.ofRows
private theorem box36647_2_gram249_run0_eq : (box36647_2_gram248_left.bind (run row36647Orientation.signs 8 0x425121a5a26542655462654242a6a4654251)) = box36647_2_gram249_run0 := by decide +kernel

private def box36647_2_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram249_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_2_gram249_run8 : Option (Grid 11) := box36647_2_gram249_run8Rows.map Grid.ofRows
private theorem box36647_2_gram249_run8_eq : (box36647_2_gram249_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_2_gram249_run8 := by decide +kernel

private theorem box36647_2_gram249_run : box36647_2_gram248_left.bind (run row36647Orientation.signs 9 0x425121a5a26542655462654242a6a4654251) = box36647_2_gram249_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x425121a5a26542655462654242a6a4654251 box36647_2_gram249_run0_eq (box36647_2_gram249_run8_eq)

def box36647_2_gram249 : Tree 11 := .close 9 0x425121a5a26542655462654242a6a4654251
private theorem box36647_2_gram249_checked : box36647_2_gram249.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram248_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram249_run (by decide +kernel)

private def box36647_2_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram248_right.bind (run row36647Orientation.signs 6 0x764242979276769474624251))).map Grid.toRows)
private def box36647_2_gram250_run0 : Option (Grid 11) := box36647_2_gram250_run0Rows.map Grid.ofRows
private theorem box36647_2_gram250_run0_eq : (box36647_2_gram248_right.bind (run row36647Orientation.signs 6 0x764242979276769474624251)) = box36647_2_gram250_run0 := by decide +kernel

private theorem box36647_2_gram250_run : box36647_2_gram248_right.bind (run row36647Orientation.signs 6 0x764242979276769474624251) = box36647_2_gram250_run0 :=
  box36647_2_gram250_run0_eq

def box36647_2_gram250 : Tree 11 := .close 6 0x764242979276769474624251
private theorem box36647_2_gram250_checked : box36647_2_gram250.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram248_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram250_run (by decide +kernel)

def box36647_2_gram248 : Tree 11 := .split 9 0x21505062605242969276a265506276526052 4 5 (40569534647557) box36647_2_gram249 box36647_2_gram250
private theorem box36647_2_gram248_checked : box36647_2_gram248.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram244_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram248_run box36647_2_gram248_left_eq box36647_2_gram248_right_eq box36647_2_gram249_checked box36647_2_gram250_checked

def box36647_2_gram244 : Tree 11 := .split 0 0x0 5 6 (143861397634743) box36647_2_gram245 box36647_2_gram248
private theorem box36647_2_gram244_checked : box36647_2_gram244.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram243_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram244_run box36647_2_gram244_left_eq box36647_2_gram244_right_eq box36647_2_gram245_checked box36647_2_gram248_checked

private def box36647_2_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram243_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_2_gram251_run0 : Option (Grid 11) := box36647_2_gram251_run0Rows.map Grid.ofRows
private theorem box36647_2_gram251_run0_eq : (box36647_2_gram243_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_2_gram251_run0 := by decide +kernel

private theorem box36647_2_gram251_run : box36647_2_gram243_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_2_gram251_run0 :=
  box36647_2_gram251_run0_eq

private def box36647_2_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram251_run0 0 0 5 6 (143861397634743) false).map Grid.toRows)
private def box36647_2_gram251_left : Option (Grid 11) := box36647_2_gram251_leftRows.map Grid.ofRows
private theorem box36647_2_gram251_left_eq : splitChild? row36647Orientation.signs box36647_2_gram251_run0 0 0 5 6 (143861397634743) false = box36647_2_gram251_left := by decide +kernel

private def box36647_2_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram251_run0 0 0 5 6 (143861397634743) true).map Grid.toRows)
private def box36647_2_gram251_right : Option (Grid 11) := box36647_2_gram251_rightRows.map Grid.ofRows
private theorem box36647_2_gram251_right_eq : splitChild? row36647Orientation.signs box36647_2_gram251_run0 0 0 5 6 (143861397634743) true = box36647_2_gram251_right := by decide +kernel

private def box36647_2_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram251_left.bind (run row36647Orientation.signs 8 0x2165615421545462654242a6a2656452))).map Grid.toRows)
private def box36647_2_gram252_run0 : Option (Grid 11) := box36647_2_gram252_run0Rows.map Grid.ofRows
private theorem box36647_2_gram252_run0_eq : (box36647_2_gram251_left.bind (run row36647Orientation.signs 8 0x2165615421545462654242a6a2656452)) = box36647_2_gram252_run0 := by decide +kernel

private theorem box36647_2_gram252_run : box36647_2_gram251_left.bind (run row36647Orientation.signs 8 0x2165615421545462654242a6a2656452) = box36647_2_gram252_run0 :=
  box36647_2_gram252_run0_eq

def box36647_2_gram252 : Tree 11 := .close 8 0x2165615421545462654242a6a2656452
private theorem box36647_2_gram252_checked : box36647_2_gram252.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram251_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram252_run (by decide +kernel)

private def box36647_2_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram251_right.bind (run row36647Orientation.signs 7 0x6542425142a621a5a465a2655462))).map Grid.toRows)
private def box36647_2_gram253_run0 : Option (Grid 11) := box36647_2_gram253_run0Rows.map Grid.ofRows
private theorem box36647_2_gram253_run0_eq : (box36647_2_gram251_right.bind (run row36647Orientation.signs 7 0x6542425142a621a5a465a2655462)) = box36647_2_gram253_run0 := by decide +kernel

private theorem box36647_2_gram253_run : box36647_2_gram251_right.bind (run row36647Orientation.signs 7 0x6542425142a621a5a465a2655462) = box36647_2_gram253_run0 :=
  box36647_2_gram253_run0_eq

def box36647_2_gram253 : Tree 11 := .close 7 0x6542425142a621a5a465a2655462
private theorem box36647_2_gram253_checked : box36647_2_gram253.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram251_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram253_run (by decide +kernel)

def box36647_2_gram251 : Tree 11 := .split 1 0x4296 5 6 (143861397634743) box36647_2_gram252 box36647_2_gram253
private theorem box36647_2_gram251_checked : box36647_2_gram251.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram243_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram251_run box36647_2_gram251_left_eq box36647_2_gram251_right_eq box36647_2_gram252_checked box36647_2_gram253_checked

def box36647_2_gram243 : Tree 11 := .split 1 0x9276 4 6 (-40569534647558) box36647_2_gram244 box36647_2_gram251
private theorem box36647_2_gram243_checked : box36647_2_gram243.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram231_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram243_run box36647_2_gram243_left_eq box36647_2_gram243_right_eq box36647_2_gram244_checked box36647_2_gram251_checked

def box36647_2_gram231 : Tree 11 := .split 0 0x0 5 6 (92215466141150) box36647_2_gram232 box36647_2_gram243
theorem box36647_2_gram231_checked : box36647_2_gram231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram231_run box36647_2_gram231_left_eq box36647_2_gram231_right_eq box36647_2_gram232_checked box36647_2_gram243_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
