module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1003_left.bind (run row17503Orientation.signs 7 0x903153a8938191a882a5a28591a4))).map Grid.toRows)
private def box17503_10_gram1004_run0 : Option (Grid 11) := box17503_10_gram1004_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1004_run0_eq : (box17503_10_gram1003_left.bind (run row17503Orientation.signs 7 0x903153a8938191a882a5a28591a4)) = box17503_10_gram1004_run0 := by decide +kernel

private theorem box17503_10_gram1004_run : box17503_10_gram1003_left.bind (run row17503Orientation.signs 7 0x903153a8938191a882a5a28591a4) = box17503_10_gram1004_run0 :=
  box17503_10_gram1004_run0_eq

private def box17503_10_gram1004_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1004_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram1004_left : Option (Grid 11) := box17503_10_gram1004_leftRows.map Grid.ofRows
private theorem box17503_10_gram1004_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1004_run0 0 0 1 8 (126034387028458) false = box17503_10_gram1004_left := by decide +kernel

private def box17503_10_gram1004_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1004_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram1004_right : Option (Grid 11) := box17503_10_gram1004_rightRows.map Grid.ofRows
private theorem box17503_10_gram1004_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1004_run0 0 0 1 8 (126034387028458) true = box17503_10_gram1004_right := by decide +kernel

private def box17503_10_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1004_left.bind (run row17503Orientation.signs 8 0x50434081849054a353a854a143819081a37151a891a4718387a184a1a9818031))).map Grid.toRows)
private def box17503_10_gram1005_run0 : Option (Grid 11) := box17503_10_gram1005_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1005_run0_eq : (box17503_10_gram1004_left.bind (run row17503Orientation.signs 8 0x50434081849054a353a854a143819081a37151a891a4718387a184a1a9818031)) = box17503_10_gram1005_run0 := by decide +kernel

private def box17503_10_gram1005_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1005_run0.bind (run row17503Orientation.signs 8 0x50434081849054a353a854a143819081))).map Grid.toRows)
private def box17503_10_gram1005_run8 : Option (Grid 11) := box17503_10_gram1005_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1005_run8_eq : (box17503_10_gram1005_run0.bind (run row17503Orientation.signs 8 0x50434081849054a353a854a143819081)) = box17503_10_gram1005_run8 := by decide +kernel

private theorem box17503_10_gram1005_run : box17503_10_gram1004_left.bind (run row17503Orientation.signs 16 0x50434081849054a353a854a143819081a37151a891a4718387a184a1a9818031) = box17503_10_gram1005_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x50434081849054a353a854a143819081a37151a891a4718387a184a1a9818031 box17503_10_gram1005_run0_eq (box17503_10_gram1005_run8_eq)

private def box17503_10_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1005_run8 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1005_left : Option (Grid 11) := box17503_10_gram1005_leftRows.map Grid.ofRows
private theorem box17503_10_gram1005_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1005_run8 0 0 1 10 (161370278254329) false = box17503_10_gram1005_left := by decide +kernel

private def box17503_10_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1005_run8 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1005_right : Option (Grid 11) := box17503_10_gram1005_rightRows.map Grid.ofRows
private theorem box17503_10_gram1005_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1005_run8 0 0 1 10 (161370278254329) true = box17503_10_gram1005_right := by decide +kernel

private theorem box17503_10_gram1006_run : box17503_10_gram1005_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram1005_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram1005_left

private def box17503_10_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1005_left 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram1006_left : Option (Grid 11) := box17503_10_gram1006_leftRows.map Grid.ofRows
private theorem box17503_10_gram1006_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1005_left 0 0 8 10 (-136319630653018) false = box17503_10_gram1006_left := by decide +kernel

private def box17503_10_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1005_left 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram1006_right : Option (Grid 11) := box17503_10_gram1006_rightRows.map Grid.ofRows
private theorem box17503_10_gram1006_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1005_left 0 0 8 10 (-136319630653018) true = box17503_10_gram1006_right := by decide +kernel

private def box17503_10_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1006_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251a94184906480605254a192a1938190818671612050a85198a09891a4619464a995a895a3a94153a891a8a28591a4718387a184a1a981a381a081))).map Grid.toRows)
private def box17503_10_gram1007_run0 : Option (Grid 11) := box17503_10_gram1007_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1007_run0_eq : (box17503_10_gram1006_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251a94184906480605254a192a1938190818671612050a85198a09891a4619464a995a895a3a94153a891a8a28591a4718387a184a1a981a381a081)) = box17503_10_gram1007_run0 := by decide +kernel

private def box17503_10_gram1007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1007_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251a94184906480605254a192a1938190818671612050a85198a09891a4619464a995a895a3a94153a891a8))).map Grid.toRows)
private def box17503_10_gram1007_run8 : Option (Grid 11) := box17503_10_gram1007_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1007_run8_eq : (box17503_10_gram1007_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251a94184906480605254a192a1938190818671612050a85198a09891a4619464a995a895a3a94153a891a8)) = box17503_10_gram1007_run8 := by decide +kernel

private def box17503_10_gram1007_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1007_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251a94184906480605254a192a1938190818671612050a85198a098))).map Grid.toRows)
private def box17503_10_gram1007_run16 : Option (Grid 11) := box17503_10_gram1007_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1007_run16_eq : (box17503_10_gram1007_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251a94184906480605254a192a1938190818671612050a85198a098)) = box17503_10_gram1007_run16 := by decide +kernel

private def box17503_10_gram1007_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1007_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251a94184906480605254a1))).map Grid.toRows)
private def box17503_10_gram1007_run24 : Option (Grid 11) := box17503_10_gram1007_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1007_run24_eq : (box17503_10_gram1007_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251a94184906480605254a1)) = box17503_10_gram1007_run24 := by decide +kernel

private def box17503_10_gram1007_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1007_run24.bind (run row17503Orientation.signs 5 0x312032a921a9a2858240))).map Grid.toRows)
private def box17503_10_gram1007_run32 : Option (Grid 11) := box17503_10_gram1007_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1007_run32_eq : (box17503_10_gram1007_run24.bind (run row17503Orientation.signs 5 0x312032a921a9a2858240)) = box17503_10_gram1007_run32 := by decide +kernel

private theorem box17503_10_gram1007_run : box17503_10_gram1006_left.bind (run row17503Orientation.signs 37 0x312032a921a9a2858240429640814251a94184906480605254a192a1938190818671612050a85198a09891a4619464a995a895a3a94153a891a8a28591a4718387a184a1a981a381a081) = box17503_10_gram1007_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x312032a921a9a2858240429640814251a94184906480605254a192a1938190818671612050a85198a09891a4619464a995a895a3a94153a891a8a28591a4718387a184a1a981a381a081 box17503_10_gram1007_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x312032a921a9a2858240429640814251a94184906480605254a192a1938190818671612050a85198a09891a4619464a995a895a3a94153a891a8 box17503_10_gram1007_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x312032a921a9a2858240429640814251a94184906480605254a192a1938190818671612050a85198a098 box17503_10_gram1007_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a921a9a2858240429640814251a94184906480605254a1 box17503_10_gram1007_run24_eq (box17503_10_gram1007_run32_eq))))

def box17503_10_gram1007 : Tree 11 := .close 37 0x312032a921a9a2858240429640814251a94184906480605254a192a1938190818671612050a85198a09891a4619464a995a895a3a94153a891a8a28591a4718387a184a1a981a381a081
private theorem box17503_10_gram1007_checked : box17503_10_gram1007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1006_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1007_run (by decide +kernel)

private def box17503_10_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1006_right.bind (run row17503Orientation.signs 5 0x91a46194a941612053a8))).map Grid.toRows)
private def box17503_10_gram1008_run0 : Option (Grid 11) := box17503_10_gram1008_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1008_run0_eq : (box17503_10_gram1006_right.bind (run row17503Orientation.signs 5 0x91a46194a941612053a8)) = box17503_10_gram1008_run0 := by decide +kernel

private theorem box17503_10_gram1008_run : box17503_10_gram1006_right.bind (run row17503Orientation.signs 5 0x91a46194a941612053a8) = box17503_10_gram1008_run0 :=
  box17503_10_gram1008_run0_eq

private def box17503_10_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1008_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram1008_left : Option (Grid 11) := box17503_10_gram1008_leftRows.map Grid.ofRows
private theorem box17503_10_gram1008_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1008_run0 0 0 1 8 (113882409923818) false = box17503_10_gram1008_left := by decide +kernel

private def box17503_10_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1008_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram1008_right : Option (Grid 11) := box17503_10_gram1008_rightRows.map Grid.ofRows
private theorem box17503_10_gram1008_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1008_run0 0 0 1 8 (113882409923818) true = box17503_10_gram1008_right := by decide +kernel

private def box17503_10_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1008_left.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a1a25182a0648042802180215050a84253605254a14381a08140818671425153a851a850a8a09854a384a1a3814381a08190818031))).map Grid.toRows)
private def box17503_10_gram1009_run0 : Option (Grid 11) := box17503_10_gram1009_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1009_run0_eq : (box17503_10_gram1008_left.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a1a25182a0648042802180215050a84253605254a14381a08140818671425153a851a850a8a09854a384a1a3814381a08190818031)) = box17503_10_gram1009_run0 := by decide +kernel

private def box17503_10_gram1009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1009_run0.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a1a25182a0648042802180215050a84253605254a14381a08140818671425153a851a850a8))).map Grid.toRows)
private def box17503_10_gram1009_run8 : Option (Grid 11) := box17503_10_gram1009_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1009_run8_eq : (box17503_10_gram1009_run0.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a1a25182a0648042802180215050a84253605254a14381a08140818671425153a851a850a8)) = box17503_10_gram1009_run8 := by decide +kernel

private def box17503_10_gram1009_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1009_run8.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a1a25182a0648042802180215050a84253605254a1))).map Grid.toRows)
private def box17503_10_gram1009_run16 : Option (Grid 11) := box17503_10_gram1009_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1009_run16_eq : (box17503_10_gram1009_run8.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a1a25182a0648042802180215050a84253605254a1)) = box17503_10_gram1009_run16 := by decide +kernel

private def box17503_10_gram1009_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1009_run16.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a1a25182a0))).map Grid.toRows)
private def box17503_10_gram1009_run24 : Option (Grid 11) := box17503_10_gram1009_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1009_run24_eq : (box17503_10_gram1009_run16.bind (run row17503Orientation.signs 8 0xa1422180824084204296a28592a1a25182a0)) = box17503_10_gram1009_run24 := by decide +kernel

private def box17503_10_gram1009_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1009_run24.bind (run row17503Orientation.signs 1 0xa142))).map Grid.toRows)
private def box17503_10_gram1009_run32 : Option (Grid 11) := box17503_10_gram1009_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1009_run32_eq : (box17503_10_gram1009_run24.bind (run row17503Orientation.signs 1 0xa142)) = box17503_10_gram1009_run32 := by decide +kernel

private theorem box17503_10_gram1009_run : box17503_10_gram1008_left.bind (run row17503Orientation.signs 33 0xa1422180824084204296a28592a1a25182a0648042802180215050a84253605254a14381a08140818671425153a851a850a8a09854a384a1a3814381a08190818031) = box17503_10_gram1009_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa1422180824084204296a28592a1a25182a0648042802180215050a84253605254a14381a08140818671425153a851a850a8a09854a384a1a3814381a08190818031 box17503_10_gram1009_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa1422180824084204296a28592a1a25182a0648042802180215050a84253605254a14381a08140818671425153a851a850a8 box17503_10_gram1009_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa1422180824084204296a28592a1a25182a0648042802180215050a84253605254a1 box17503_10_gram1009_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa1422180824084204296a28592a1a25182a0 box17503_10_gram1009_run24_eq (box17503_10_gram1009_run32_eq))))

def box17503_10_gram1009 : Tree 11 := .close 33 0xa1422180824084204296a28592a1a25182a0648042802180215050a84253605254a14381a08140818671425153a851a850a8a09854a384a1a3814381a08190818031
private theorem box17503_10_gram1009_checked : box17503_10_gram1009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1008_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1009_run (by decide +kernel)

private def box17503_10_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1008_right.bind (run row17503Orientation.signs 8 0x5142218082402130842032a95198429654a392a3a253938143814081a251a941849064804280321091a460529081408186714251a9418490215053a891a851a890a850a85198a09891a495a354a3718387a184a1a981a38193814381a08190818031))).map Grid.toRows)
private def box17503_10_gram1010_run0 : Option (Grid 11) := box17503_10_gram1010_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1010_run0_eq : (box17503_10_gram1008_right.bind (run row17503Orientation.signs 8 0x5142218082402130842032a95198429654a392a3a253938143814081a251a941849064804280321091a460529081408186714251a9418490215053a891a851a890a850a85198a09891a495a354a3718387a184a1a981a38193814381a08190818031)) = box17503_10_gram1010_run0 := by decide +kernel

private def box17503_10_gram1010_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1010_run0.bind (run row17503Orientation.signs 8 0x5142218082402130842032a95198429654a392a3a253938143814081a251a941849064804280321091a460529081408186714251a9418490215053a891a851a890a850a85198a09891a495a354a3718387a1))).map Grid.toRows)
private def box17503_10_gram1010_run8 : Option (Grid 11) := box17503_10_gram1010_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1010_run8_eq : (box17503_10_gram1010_run0.bind (run row17503Orientation.signs 8 0x5142218082402130842032a95198429654a392a3a253938143814081a251a941849064804280321091a460529081408186714251a9418490215053a891a851a890a850a85198a09891a495a354a3718387a1)) = box17503_10_gram1010_run8 := by decide +kernel

private def box17503_10_gram1010_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1010_run8.bind (run row17503Orientation.signs 8 0x5142218082402130842032a95198429654a392a3a253938143814081a251a941849064804280321091a460529081408186714251a9418490215053a891a851a890a8))).map Grid.toRows)
private def box17503_10_gram1010_run16 : Option (Grid 11) := box17503_10_gram1010_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1010_run16_eq : (box17503_10_gram1010_run8.bind (run row17503Orientation.signs 8 0x5142218082402130842032a95198429654a392a3a253938143814081a251a941849064804280321091a460529081408186714251a9418490215053a891a851a890a8)) = box17503_10_gram1010_run16 := by decide +kernel

private def box17503_10_gram1010_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1010_run16.bind (run row17503Orientation.signs 8 0x5142218082402130842032a95198429654a392a3a253938143814081a251a941849064804280321091a46052908140818671))).map Grid.toRows)
private def box17503_10_gram1010_run24 : Option (Grid 11) := box17503_10_gram1010_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1010_run24_eq : (box17503_10_gram1010_run16.bind (run row17503Orientation.signs 8 0x5142218082402130842032a95198429654a392a3a253938143814081a251a941849064804280321091a46052908140818671)) = box17503_10_gram1010_run24 := by decide +kernel

private def box17503_10_gram1010_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1010_run24.bind (run row17503Orientation.signs 8 0x5142218082402130842032a95198429654a392a3a253938143814081a251a9418490))).map Grid.toRows)
private def box17503_10_gram1010_run32 : Option (Grid 11) := box17503_10_gram1010_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1010_run32_eq : (box17503_10_gram1010_run24.bind (run row17503Orientation.signs 8 0x5142218082402130842032a95198429654a392a3a253938143814081a251a9418490)) = box17503_10_gram1010_run32 := by decide +kernel

private def box17503_10_gram1010_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1010_run32.bind (run row17503Orientation.signs 8 0x5142218082402130842032a95198429654a3))).map Grid.toRows)
private def box17503_10_gram1010_run40 : Option (Grid 11) := box17503_10_gram1010_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1010_run40_eq : (box17503_10_gram1010_run32.bind (run row17503Orientation.signs 8 0x5142218082402130842032a95198429654a3)) = box17503_10_gram1010_run40 := by decide +kernel

private def box17503_10_gram1010_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1010_run40.bind (run row17503Orientation.signs 1 0x5142))).map Grid.toRows)
private def box17503_10_gram1010_run48 : Option (Grid 11) := box17503_10_gram1010_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1010_run48_eq : (box17503_10_gram1010_run40.bind (run row17503Orientation.signs 1 0x5142)) = box17503_10_gram1010_run48 := by decide +kernel

private theorem box17503_10_gram1010_run : box17503_10_gram1008_right.bind (run row17503Orientation.signs 49 0x5142218082402130842032a95198429654a392a3a253938143814081a251a941849064804280321091a460529081408186714251a9418490215053a891a851a890a850a85198a09891a495a354a3718387a184a1a981a38193814381a08190818031) = box17503_10_gram1010_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x5142218082402130842032a95198429654a392a3a253938143814081a251a941849064804280321091a460529081408186714251a9418490215053a891a851a890a850a85198a09891a495a354a3718387a184a1a981a38193814381a08190818031 box17503_10_gram1010_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x5142218082402130842032a95198429654a392a3a253938143814081a251a941849064804280321091a460529081408186714251a9418490215053a891a851a890a850a85198a09891a495a354a3718387a1 box17503_10_gram1010_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x5142218082402130842032a95198429654a392a3a253938143814081a251a941849064804280321091a460529081408186714251a9418490215053a891a851a890a8 box17503_10_gram1010_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x5142218082402130842032a95198429654a392a3a253938143814081a251a941849064804280321091a46052908140818671 box17503_10_gram1010_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x5142218082402130842032a95198429654a392a3a253938143814081a251a9418490 box17503_10_gram1010_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x5142218082402130842032a95198429654a3 box17503_10_gram1010_run40_eq (box17503_10_gram1010_run48_eq))))))

def box17503_10_gram1010 : Tree 11 := .close 49 0x5142218082402130842032a95198429654a392a3a253938143814081a251a941849064804280321091a460529081408186714251a9418490215053a891a851a890a850a85198a09891a495a354a3718387a184a1a981a38193814381a08190818031
private theorem box17503_10_gram1010_checked : box17503_10_gram1010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1008_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1010_run (by decide +kernel)

def box17503_10_gram1008 : Tree 11 := .split 5 0x91a46194a941612053a8 1 8 (113882409923818) box17503_10_gram1009 box17503_10_gram1010
private theorem box17503_10_gram1008_checked : box17503_10_gram1008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1006_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1008_run box17503_10_gram1008_left_eq box17503_10_gram1008_right_eq box17503_10_gram1009_checked box17503_10_gram1010_checked

def box17503_10_gram1006 : Tree 11 := .split 0 0x0 8 10 (-136319630653018) box17503_10_gram1007 box17503_10_gram1008
private theorem box17503_10_gram1006_checked : box17503_10_gram1006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1005_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1006_run box17503_10_gram1006_left_eq box17503_10_gram1006_right_eq box17503_10_gram1007_checked box17503_10_gram1008_checked

private def box17503_10_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1005_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640819271425184906480519895a354a3978193819081408186718490612091a46194605292a19081a371a941648091a890a850a886a791a4718387a184a1a981a081a031))).map Grid.toRows)
private def box17503_10_gram1011_run0 : Option (Grid 11) := box17503_10_gram1011_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1011_run0_eq : (box17503_10_gram1005_right.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640819271425184906480519895a354a3978193819081408186718490612091a46194605292a19081a371a941648091a890a850a886a791a4718387a184a1a981a081a031)) = box17503_10_gram1011_run0 := by decide +kernel

private def box17503_10_gram1011_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1011_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640819271425184906480519895a354a3978193819081408186718490612091a46194605292a19081a371a941648091a890a850a8))).map Grid.toRows)
private def box17503_10_gram1011_run8 : Option (Grid 11) := box17503_10_gram1011_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1011_run8_eq : (box17503_10_gram1011_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640819271425184906480519895a354a3978193819081408186718490612091a46194605292a19081a371a941648091a890a850a8)) = box17503_10_gram1011_run8 := by decide +kernel

private def box17503_10_gram1011_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1011_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640819271425184906480519895a354a3978193819081408186718490612091a461946052))).map Grid.toRows)
private def box17503_10_gram1011_run16 : Option (Grid 11) := box17503_10_gram1011_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1011_run16_eq : (box17503_10_gram1011_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640819271425184906480519895a354a3978193819081408186718490612091a461946052)) = box17503_10_gram1011_run16 := by decide +kernel

private def box17503_10_gram1011_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1011_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640819271425184906480519895a354a397819381))).map Grid.toRows)
private def box17503_10_gram1011_run24 : Option (Grid 11) := box17503_10_gram1011_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1011_run24_eq : (box17503_10_gram1011_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640819271425184906480519895a354a397819381)) = box17503_10_gram1011_run24 := by decide +kernel

private def box17503_10_gram1011_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1011_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640819271))).map Grid.toRows)
private def box17503_10_gram1011_run32 : Option (Grid 11) := box17503_10_gram1011_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1011_run32_eq : (box17503_10_gram1011_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640819271)) = box17503_10_gram1011_run32 := by decide +kernel

private theorem box17503_10_gram1011_run : box17503_10_gram1005_right.bind (run row17503Orientation.signs 40 0x312032a921a9a2858240429640819271425184906480519895a354a3978193819081408186718490612091a46194605292a19081a371a941648091a890a850a886a791a4718387a184a1a981a081a031) = box17503_10_gram1011_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x312032a921a9a2858240429640819271425184906480519895a354a3978193819081408186718490612091a46194605292a19081a371a941648091a890a850a886a791a4718387a184a1a981a081a031 box17503_10_gram1011_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x312032a921a9a2858240429640819271425184906480519895a354a3978193819081408186718490612091a46194605292a19081a371a941648091a890a850a8 box17503_10_gram1011_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x312032a921a9a2858240429640819271425184906480519895a354a3978193819081408186718490612091a461946052 box17503_10_gram1011_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a9a2858240429640819271425184906480519895a354a397819381 box17503_10_gram1011_run24_eq (box17503_10_gram1011_run32_eq))))

def box17503_10_gram1011 : Tree 11 := .close 40 0x312032a921a9a2858240429640819271425184906480519895a354a3978193819081408186718490612091a46194605292a19081a371a941648091a890a850a886a791a4718387a184a1a981a081a031
private theorem box17503_10_gram1011_checked : box17503_10_gram1011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1005_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1011_run (by decide +kernel)

def box17503_10_gram1005 : Tree 11 := .split 16 0x50434081849054a353a854a143819081a37151a891a4718387a184a1a9818031 1 10 (161370278254329) box17503_10_gram1006 box17503_10_gram1011
private theorem box17503_10_gram1005_checked : box17503_10_gram1005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1004_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1005_run box17503_10_gram1005_left_eq box17503_10_gram1005_right_eq box17503_10_gram1006_checked box17503_10_gram1011_checked

private def box17503_10_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1004_right.bind (run row17503Orientation.signs 8 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198619495a354a3504384919381438140819271a941903164a953a891a454a392a354a18491978193814381a371a94175a891a891a47183518387a184a1a9818031))).map Grid.toRows)
private def box17503_10_gram1012_run0 : Option (Grid 11) := box17503_10_gram1012_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1012_run0_eq : (box17503_10_gram1004_right.bind (run row17503Orientation.signs 8 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198619495a354a3504384919381438140819271a941903164a953a891a454a392a354a18491978193814381a371a94175a891a891a47183518387a184a1a9818031)) = box17503_10_gram1012_run0 := by decide +kernel

private def box17503_10_gram1012_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1012_run0.bind (run row17503Orientation.signs 8 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198619495a354a3504384919381438140819271a941903164a953a891a454a392a354a18491978193814381a371a94175a8))).map Grid.toRows)
private def box17503_10_gram1012_run8 : Option (Grid 11) := box17503_10_gram1012_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1012_run8_eq : (box17503_10_gram1012_run0.bind (run row17503Orientation.signs 8 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198619495a354a3504384919381438140819271a941903164a953a891a454a392a354a18491978193814381a371a94175a8)) = box17503_10_gram1012_run8 := by decide +kernel

private def box17503_10_gram1012_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1012_run8.bind (run row17503Orientation.signs 8 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198619495a354a3504384919381438140819271a941903164a953a891a454a392a3))).map Grid.toRows)
private def box17503_10_gram1012_run16 : Option (Grid 11) := box17503_10_gram1012_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1012_run16_eq : (box17503_10_gram1012_run8.bind (run row17503Orientation.signs 8 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198619495a354a3504384919381438140819271a941903164a953a891a454a392a3)) = box17503_10_gram1012_run16 := by decide +kernel

private def box17503_10_gram1012_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1012_run16.bind (run row17503Orientation.signs 8 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198619495a354a350438491938143814081))).map Grid.toRows)
private def box17503_10_gram1012_run24 : Option (Grid 11) := box17503_10_gram1012_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1012_run24_eq : (box17503_10_gram1012_run16.bind (run row17503Orientation.signs 8 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198619495a354a350438491938143814081)) = box17503_10_gram1012_run24 := by decide +kernel

private def box17503_10_gram1012_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1012_run24.bind (run row17503Orientation.signs 8 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198))).map Grid.toRows)
private def box17503_10_gram1012_run32 : Option (Grid 11) := box17503_10_gram1012_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1012_run32_eq : (box17503_10_gram1012_run24.bind (run row17503Orientation.signs 8 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198)) = box17503_10_gram1012_run32 := by decide +kernel

private def box17503_10_gram1012_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1012_run32.bind (run row17503Orientation.signs 8 0x60526081657186906130631050986194608490626052657163716480619460845043))).map Grid.toRows)
private def box17503_10_gram1012_run40 : Option (Grid 11) := box17503_10_gram1012_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1012_run40_eq : (box17503_10_gram1012_run32.bind (run row17503Orientation.signs 8 0x60526081657186906130631050986194608490626052657163716480619460845043)) = box17503_10_gram1012_run40 := by decide +kernel

private def box17503_10_gram1012_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1012_run40.bind (run row17503Orientation.signs 8 0x605260816571869061306310509861946084))).map Grid.toRows)
private def box17503_10_gram1012_run48 : Option (Grid 11) := box17503_10_gram1012_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1012_run48_eq : (box17503_10_gram1012_run40.bind (run row17503Orientation.signs 8 0x605260816571869061306310509861946084)) = box17503_10_gram1012_run48 := by decide +kernel

private def box17503_10_gram1012_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1012_run48.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_10_gram1012_run56 : Option (Grid 11) := box17503_10_gram1012_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1012_run56_eq : (box17503_10_gram1012_run48.bind (run row17503Orientation.signs 1 0x6052)) = box17503_10_gram1012_run56 := by decide +kernel

private theorem box17503_10_gram1012_run : box17503_10_gram1004_right.bind (run row17503Orientation.signs 57 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198619495a354a3504384919381438140819271a941903164a953a891a454a392a354a18491978193814381a371a94175a891a891a47183518387a184a1a9818031) = box17503_10_gram1012_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198619495a354a3504384919381438140819271a941903164a953a891a454a392a354a18491978193814381a371a94175a891a891a47183518387a184a1a9818031 box17503_10_gram1012_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198619495a354a3504384919381438140819271a941903164a953a891a454a392a354a18491978193814381a371a94175a8 box17503_10_gram1012_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198619495a354a3504384919381438140819271a941903164a953a891a454a392a3 box17503_10_gram1012_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198619495a354a350438491938143814081 box17503_10_gram1012_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198 box17503_10_gram1012_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x60526081657186906130631050986194608490626052657163716480619460845043 box17503_10_gram1012_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x605260816571869061306310509861946084 box17503_10_gram1012_run48_eq (box17503_10_gram1012_run56_eq)))))))

def box17503_10_gram1012 : Tree 11 := .close 57 0x605260816571869061306310509861946084906260526571637164806194608450436052438140818671657164a961a95198619495a354a3504384919381438140819271a941903164a953a891a454a392a354a18491978193814381a371a94175a891a891a47183518387a184a1a9818031
private theorem box17503_10_gram1012_checked : box17503_10_gram1012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1004_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1012_run (by decide +kernel)

def box17503_10_gram1004 : Tree 11 := .split 7 0x903153a8938191a882a5a28591a4 1 8 (126034387028458) box17503_10_gram1005 box17503_10_gram1012
theorem box17503_10_gram1004_checked : box17503_10_gram1004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1003_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1004_run box17503_10_gram1004_left_eq box17503_10_gram1004_right_eq box17503_10_gram1005_checked box17503_10_gram1012_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
