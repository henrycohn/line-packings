module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram811_left.bind (run row17503Orientation.signs 6 0x9031938191a882a5a28584a1))).map Grid.toRows)
private def box17503_8_gram812_run0 : Option (Grid 11) := box17503_8_gram812_run0Rows.map Grid.ofRows
private theorem box17503_8_gram812_run0_eq : (box17503_8_gram811_left.bind (run row17503Orientation.signs 6 0x9031938191a882a5a28584a1)) = box17503_8_gram812_run0 := by decide +kernel

private theorem box17503_8_gram812_run : box17503_8_gram811_left.bind (run row17503Orientation.signs 6 0x9031938191a882a5a28584a1) = box17503_8_gram812_run0 :=
  box17503_8_gram812_run0_eq

private def box17503_8_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram812_run0 0 0 1 8 (124662301298082) false).map Grid.toRows)
private def box17503_8_gram812_left : Option (Grid 11) := box17503_8_gram812_leftRows.map Grid.ofRows
private theorem box17503_8_gram812_left_eq : splitChild? row17503Orientation.signs box17503_8_gram812_run0 0 0 1 8 (124662301298082) false = box17503_8_gram812_left := by decide +kernel

private def box17503_8_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram812_run0 0 0 1 8 (124662301298082) true).map Grid.toRows)
private def box17503_8_gram812_right : Option (Grid 11) := box17503_8_gram812_rightRows.map Grid.ofRows
private theorem box17503_8_gram812_right_eq : splitChild? row17503Orientation.signs box17503_8_gram812_run0 0 0 1 8 (124662301298082) true = box17503_8_gram812_right := by decide +kernel

private def box17503_8_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram812_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_8_gram813_run0 : Option (Grid 11) := box17503_8_gram813_run0Rows.map Grid.ofRows
private theorem box17503_8_gram813_run0_eq : (box17503_8_gram812_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_8_gram813_run0 := by decide +kernel

private theorem box17503_8_gram813_run : box17503_8_gram812_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_8_gram813_run0 :=
  box17503_8_gram813_run0_eq

private def box17503_8_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram813_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram813_left : Option (Grid 11) := box17503_8_gram813_leftRows.map Grid.ofRows
private theorem box17503_8_gram813_left_eq : splitChild? row17503Orientation.signs box17503_8_gram813_run0 0 0 1 10 (160217974637284) false = box17503_8_gram813_left := by decide +kernel

private def box17503_8_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram813_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram813_right : Option (Grid 11) := box17503_8_gram813_rightRows.map Grid.ofRows
private theorem box17503_8_gram813_right_eq : splitChild? row17503Orientation.signs box17503_8_gram813_run0 0 0 1 10 (160217974637284) true = box17503_8_gram813_right := by decide +kernel

private def box17503_8_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram813_left.bind (run row17503Orientation.signs 8 0x6194504354a1438153a851a891a451a4a981a371))).map Grid.toRows)
private def box17503_8_gram814_run0 : Option (Grid 11) := box17503_8_gram814_run0Rows.map Grid.ofRows
private theorem box17503_8_gram814_run0_eq : (box17503_8_gram813_left.bind (run row17503Orientation.signs 8 0x6194504354a1438153a851a891a451a4a981a371)) = box17503_8_gram814_run0 := by decide +kernel

private def box17503_8_gram814_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram814_run0.bind (run row17503Orientation.signs 2 0x61945043))).map Grid.toRows)
private def box17503_8_gram814_run8 : Option (Grid 11) := box17503_8_gram814_run8Rows.map Grid.ofRows
private theorem box17503_8_gram814_run8_eq : (box17503_8_gram814_run0.bind (run row17503Orientation.signs 2 0x61945043)) = box17503_8_gram814_run8 := by decide +kernel

private theorem box17503_8_gram814_run : box17503_8_gram813_left.bind (run row17503Orientation.signs 10 0x6194504354a1438153a851a891a451a4a981a371) = box17503_8_gram814_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x6194504354a1438153a851a891a451a4a981a371 box17503_8_gram814_run0_eq (box17503_8_gram814_run8_eq)

private def box17503_8_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram814_run8 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram814_left : Option (Grid 11) := box17503_8_gram814_leftRows.map Grid.ofRows
private theorem box17503_8_gram814_left_eq : splitChild? row17503Orientation.signs box17503_8_gram814_run8 0 0 8 10 (-134972278045934) false = box17503_8_gram814_left := by decide +kernel

private def box17503_8_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram814_run8 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram814_right : Option (Grid 11) := box17503_8_gram814_rightRows.map Grid.ofRows
private theorem box17503_8_gram814_right_eq : splitChild? row17503Orientation.signs box17503_8_gram814_run8 0 0 8 10 (-134972278045934) true = box17503_8_gram814_right := by decide +kernel

private def box17503_8_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram814_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251849064809062867161946084867164806194605254a192a186716480612050a85198a098619460529081867164a995a850a8a09891a4619495a393819081a94164a991a8a28591a4718387a184a1a981a381a081))).map Grid.toRows)
private def box17503_8_gram815_run0 : Option (Grid 11) := box17503_8_gram815_run0Rows.map Grid.ofRows
private theorem box17503_8_gram815_run0_eq : (box17503_8_gram814_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251849064809062867161946084867164806194605254a192a186716480612050a85198a098619460529081867164a995a850a8a09891a4619495a393819081a94164a991a8a28591a4718387a184a1a981a381a081)) = box17503_8_gram815_run0 := by decide +kernel

private def box17503_8_gram815_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram815_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251849064809062867161946084867164806194605254a192a186716480612050a85198a098619460529081867164a995a850a8a09891a4619495a393819081a94164a991a8))).map Grid.toRows)
private def box17503_8_gram815_run8 : Option (Grid 11) := box17503_8_gram815_run8Rows.map Grid.ofRows
private theorem box17503_8_gram815_run8_eq : (box17503_8_gram815_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251849064809062867161946084867164806194605254a192a186716480612050a85198a098619460529081867164a995a850a8a09891a4619495a393819081a94164a991a8)) = box17503_8_gram815_run8 := by decide +kernel

private def box17503_8_gram815_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram815_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251849064809062867161946084867164806194605254a192a186716480612050a85198a098619460529081867164a995a850a8a098))).map Grid.toRows)
private def box17503_8_gram815_run16 : Option (Grid 11) := box17503_8_gram815_run16Rows.map Grid.ofRows
private theorem box17503_8_gram815_run16_eq : (box17503_8_gram815_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251849064809062867161946084867164806194605254a192a186716480612050a85198a098619460529081867164a995a850a8a098)) = box17503_8_gram815_run16 := by decide +kernel

private def box17503_8_gram815_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram815_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251849064809062867161946084867164806194605254a192a186716480612050a85198a098))).map Grid.toRows)
private def box17503_8_gram815_run24 : Option (Grid 11) := box17503_8_gram815_run24Rows.map Grid.ofRows
private theorem box17503_8_gram815_run24_eq : (box17503_8_gram815_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a2858240429640814251849064809062867161946084867164806194605254a192a186716480612050a85198a098)) = box17503_8_gram815_run24 := by decide +kernel

private def box17503_8_gram815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram815_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296408142518490648090628671619460848671648061946052))).map Grid.toRows)
private def box17503_8_gram815_run32 : Option (Grid 11) := box17503_8_gram815_run32Rows.map Grid.ofRows
private theorem box17503_8_gram815_run32_eq : (box17503_8_gram815_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a28582404296408142518490648090628671619460848671648061946052)) = box17503_8_gram815_run32 := by decide +kernel

private def box17503_8_gram815_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram815_run32.bind (run row17503Orientation.signs 8 0x312032a921a9a285824042964081425184906480))).map Grid.toRows)
private def box17503_8_gram815_run40 : Option (Grid 11) := box17503_8_gram815_run40Rows.map Grid.ofRows
private theorem box17503_8_gram815_run40_eq : (box17503_8_gram815_run32.bind (run row17503Orientation.signs 8 0x312032a921a9a285824042964081425184906480)) = box17503_8_gram815_run40 := by decide +kernel

private def box17503_8_gram815_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram815_run40.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_8_gram815_run48 : Option (Grid 11) := box17503_8_gram815_run48Rows.map Grid.ofRows
private theorem box17503_8_gram815_run48_eq : (box17503_8_gram815_run40.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_8_gram815_run48 := by decide +kernel

private theorem box17503_8_gram815_run : box17503_8_gram814_left.bind (run row17503Orientation.signs 50 0x312032a921a9a2858240429640814251849064809062867161946084867164806194605254a192a186716480612050a85198a098619460529081867164a995a850a8a09891a4619495a393819081a94164a991a8a28591a4718387a184a1a981a381a081) = box17503_8_gram815_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x312032a921a9a2858240429640814251849064809062867161946084867164806194605254a192a186716480612050a85198a098619460529081867164a995a850a8a09891a4619495a393819081a94164a991a8a28591a4718387a184a1a981a381a081 box17503_8_gram815_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x312032a921a9a2858240429640814251849064809062867161946084867164806194605254a192a186716480612050a85198a098619460529081867164a995a850a8a09891a4619495a393819081a94164a991a8 box17503_8_gram815_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x312032a921a9a2858240429640814251849064809062867161946084867164806194605254a192a186716480612050a85198a098619460529081867164a995a850a8a098 box17503_8_gram815_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a921a9a2858240429640814251849064809062867161946084867164806194605254a192a186716480612050a85198a098 box17503_8_gram815_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921a9a28582404296408142518490648090628671619460848671648061946052 box17503_8_gram815_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a9a285824042964081425184906480 box17503_8_gram815_run40_eq (box17503_8_gram815_run48_eq))))))

def box17503_8_gram815 : Tree 11 := .close 50 0x312032a921a9a2858240429640814251849064809062867161946084867164806194605254a192a186716480612050a85198a098619460529081867164a995a850a8a09891a4619495a393819081a94164a991a8a28591a4718387a184a1a981a381a081
private theorem box17503_8_gram815_checked : box17503_8_gram815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram814_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram815_run (by decide +kernel)

private theorem box17503_8_gram816_run : box17503_8_gram814_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram814_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram814_right

private def box17503_8_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram814_right 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram816_left : Option (Grid 11) := box17503_8_gram816_leftRows.map Grid.ofRows
private theorem box17503_8_gram816_left_eq : splitChild? row17503Orientation.signs box17503_8_gram814_right 0 0 1 8 (112424931593711) false = box17503_8_gram816_left := by decide +kernel

private def box17503_8_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram814_right 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram816_right : Option (Grid 11) := box17503_8_gram816_rightRows.map Grid.ofRows
private theorem box17503_8_gram816_right_eq : splitChild? row17503Orientation.signs box17503_8_gram814_right 0 0 1 8 (112424931593711) true = box17503_8_gram816_right := by decide +kernel

private def box17503_8_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram816_left.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321032a921a9a28591a4a943905293819281923182a02180a250215093a850a84381a08151a8a09891a495a384a1a981a381938190818031))).map Grid.toRows)
private def box17503_8_gram817_run0 : Option (Grid 11) := box17503_8_gram817_run0Rows.map Grid.ofRows
private theorem box17503_8_gram817_run0_eq : (box17503_8_gram816_left.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321032a921a9a28591a4a943905293819281923182a02180a250215093a850a84381a08151a8a09891a495a384a1a981a381938190818031)) = box17503_8_gram817_run0 := by decide +kernel

private def box17503_8_gram817_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram817_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321032a921a9a28591a4a943905293819281923182a02180a250215093a850a84381a08151a8a098))).map Grid.toRows)
private def box17503_8_gram817_run8 : Option (Grid 11) := box17503_8_gram817_run8Rows.map Grid.ofRows
private theorem box17503_8_gram817_run8_eq : (box17503_8_gram817_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321032a921a9a28591a4a943905293819281923182a02180a250215093a850a84381a08151a8a098)) = box17503_8_gram817_run8 := by decide +kernel

private def box17503_8_gram817_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram817_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321032a921a9a28591a4a943905293819281923182a02180))).map Grid.toRows)
private def box17503_8_gram817_run16 : Option (Grid 11) := box17503_8_gram817_run16Rows.map Grid.ofRows
private theorem box17503_8_gram817_run16_eq : (box17503_8_gram817_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321032a921a9a28591a4a943905293819281923182a02180)) = box17503_8_gram817_run16 := by decide +kernel

private def box17503_8_gram817_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram817_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321032a921a9a285))).map Grid.toRows)
private def box17503_8_gram817_run24 : Option (Grid 11) := box17503_8_gram817_run24Rows.map Grid.ofRows
private theorem box17503_8_gram817_run24_eq : (box17503_8_gram817_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a920321032a921a9a285)) = box17503_8_gram817_run24 := by decide +kernel

private def box17503_8_gram817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram817_run24.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_8_gram817_run32 : Option (Grid 11) := box17503_8_gram817_run32Rows.map Grid.ofRows
private theorem box17503_8_gram817_run32_eq : (box17503_8_gram817_run24.bind (run row17503Orientation.signs 1 0xa941)) = box17503_8_gram817_run32 := by decide +kernel

private theorem box17503_8_gram817_run : box17503_8_gram816_left.bind (run row17503Orientation.signs 33 0xa941a92191802130a920321032a921a9a28591a4a943905293819281923182a02180a250215093a850a84381a08151a8a09891a495a384a1a981a381938190818031) = box17503_8_gram817_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa941a92191802130a920321032a921a9a28591a4a943905293819281923182a02180a250215093a850a84381a08151a8a09891a495a384a1a981a381938190818031 box17503_8_gram817_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa941a92191802130a920321032a921a9a28591a4a943905293819281923182a02180a250215093a850a84381a08151a8a098 box17503_8_gram817_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa941a92191802130a920321032a921a9a28591a4a943905293819281923182a02180 box17503_8_gram817_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa941a92191802130a920321032a921a9a285 box17503_8_gram817_run24_eq (box17503_8_gram817_run32_eq))))

def box17503_8_gram817 : Tree 11 := .close 33 0xa941a92191802130a920321032a921a9a28591a4a943905293819281923182a02180a250215093a850a84381a08151a8a09891a495a384a1a981a381938190818031
private theorem box17503_8_gram817_checked : box17503_8_gram817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram816_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram817_run (by decide +kernel)

private def box17503_8_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram816_right.bind (run row17503Orientation.signs 8 0x8052504254a18291928121808240429692a16480428021802150519891a4425395435043605254a14381408186714251849053a891a851a890a850a85198a09895a354a3718387a184a1a981a38193814381a08190818031))).map Grid.toRows)
private def box17503_8_gram818_run0 : Option (Grid 11) := box17503_8_gram818_run0Rows.map Grid.ofRows
private theorem box17503_8_gram818_run0_eq : (box17503_8_gram816_right.bind (run row17503Orientation.signs 8 0x8052504254a18291928121808240429692a16480428021802150519891a4425395435043605254a14381408186714251849053a891a851a890a850a85198a09895a354a3718387a184a1a981a38193814381a08190818031)) = box17503_8_gram818_run0 := by decide +kernel

private def box17503_8_gram818_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram818_run0.bind (run row17503Orientation.signs 8 0x8052504254a18291928121808240429692a16480428021802150519891a4425395435043605254a14381408186714251849053a891a851a890a850a85198a09895a354a3718387a1))).map Grid.toRows)
private def box17503_8_gram818_run8 : Option (Grid 11) := box17503_8_gram818_run8Rows.map Grid.ofRows
private theorem box17503_8_gram818_run8_eq : (box17503_8_gram818_run0.bind (run row17503Orientation.signs 8 0x8052504254a18291928121808240429692a16480428021802150519891a4425395435043605254a14381408186714251849053a891a851a890a850a85198a09895a354a3718387a1)) = box17503_8_gram818_run8 := by decide +kernel

private def box17503_8_gram818_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram818_run8.bind (run row17503Orientation.signs 8 0x8052504254a18291928121808240429692a16480428021802150519891a4425395435043605254a14381408186714251849053a891a851a8))).map Grid.toRows)
private def box17503_8_gram818_run16 : Option (Grid 11) := box17503_8_gram818_run16Rows.map Grid.ofRows
private theorem box17503_8_gram818_run16_eq : (box17503_8_gram818_run8.bind (run row17503Orientation.signs 8 0x8052504254a18291928121808240429692a16480428021802150519891a4425395435043605254a14381408186714251849053a891a851a8)) = box17503_8_gram818_run16 := by decide +kernel

private def box17503_8_gram818_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram818_run16.bind (run row17503Orientation.signs 8 0x8052504254a18291928121808240429692a16480428021802150519891a4425395435043605254a1))).map Grid.toRows)
private def box17503_8_gram818_run24 : Option (Grid 11) := box17503_8_gram818_run24Rows.map Grid.ofRows
private theorem box17503_8_gram818_run24_eq : (box17503_8_gram818_run16.bind (run row17503Orientation.signs 8 0x8052504254a18291928121808240429692a16480428021802150519891a4425395435043605254a1)) = box17503_8_gram818_run24 := by decide +kernel

private def box17503_8_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram818_run24.bind (run row17503Orientation.signs 8 0x8052504254a18291928121808240429692a1648042802180))).map Grid.toRows)
private def box17503_8_gram818_run32 : Option (Grid 11) := box17503_8_gram818_run32Rows.map Grid.ofRows
private theorem box17503_8_gram818_run32_eq : (box17503_8_gram818_run24.bind (run row17503Orientation.signs 8 0x8052504254a18291928121808240429692a1648042802180)) = box17503_8_gram818_run32 := by decide +kernel

private def box17503_8_gram818_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram818_run32.bind (run row17503Orientation.signs 4 0x8052504254a18291))).map Grid.toRows)
private def box17503_8_gram818_run40 : Option (Grid 11) := box17503_8_gram818_run40Rows.map Grid.ofRows
private theorem box17503_8_gram818_run40_eq : (box17503_8_gram818_run32.bind (run row17503Orientation.signs 4 0x8052504254a18291)) = box17503_8_gram818_run40 := by decide +kernel

private theorem box17503_8_gram818_run : box17503_8_gram816_right.bind (run row17503Orientation.signs 44 0x8052504254a18291928121808240429692a16480428021802150519891a4425395435043605254a14381408186714251849053a891a851a890a850a85198a09895a354a3718387a184a1a981a38193814381a08190818031) = box17503_8_gram818_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x8052504254a18291928121808240429692a16480428021802150519891a4425395435043605254a14381408186714251849053a891a851a890a850a85198a09895a354a3718387a184a1a981a38193814381a08190818031 box17503_8_gram818_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x8052504254a18291928121808240429692a16480428021802150519891a4425395435043605254a14381408186714251849053a891a851a890a850a85198a09895a354a3718387a1 box17503_8_gram818_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x8052504254a18291928121808240429692a16480428021802150519891a4425395435043605254a14381408186714251849053a891a851a8 box17503_8_gram818_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x8052504254a18291928121808240429692a16480428021802150519891a4425395435043605254a1 box17503_8_gram818_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x8052504254a18291928121808240429692a1648042802180 box17503_8_gram818_run32_eq (box17503_8_gram818_run40_eq)))))

def box17503_8_gram818 : Tree 11 := .close 44 0x8052504254a18291928121808240429692a16480428021802150519891a4425395435043605254a14381408186714251849053a891a851a890a850a85198a09895a354a3718387a184a1a981a38193814381a08190818031
private theorem box17503_8_gram818_checked : box17503_8_gram818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram816_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram818_run (by decide +kernel)

def box17503_8_gram816 : Tree 11 := .split 0 0x0 1 8 (112424931593711) box17503_8_gram817 box17503_8_gram818
private theorem box17503_8_gram816_checked : box17503_8_gram816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram814_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram816_run box17503_8_gram816_left_eq box17503_8_gram816_right_eq box17503_8_gram817_checked box17503_8_gram818_checked

def box17503_8_gram814 : Tree 11 := .split 10 0x6194504354a1438153a851a891a451a4a981a371 8 10 (-134972278045934) box17503_8_gram815 box17503_8_gram816
private theorem box17503_8_gram814_checked : box17503_8_gram814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram813_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram814_run box17503_8_gram814_left_eq box17503_8_gram814_right_eq box17503_8_gram815_checked box17503_8_gram816_checked

private def box17503_8_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram813_right.bind (run row17503Orientation.signs 8 0x605261949081867164a9619495a3a94164a950a891a4504354a14381a94153a891a891a451a4718387a184a1a981a381a081a031))).map Grid.toRows)
private def box17503_8_gram819_run0 : Option (Grid 11) := box17503_8_gram819_run0Rows.map Grid.ofRows
private theorem box17503_8_gram819_run0_eq : (box17503_8_gram813_right.bind (run row17503Orientation.signs 8 0x605261949081867164a9619495a3a94164a950a891a4504354a14381a94153a891a891a451a4718387a184a1a981a381a081a031)) = box17503_8_gram819_run0 := by decide +kernel

private def box17503_8_gram819_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram819_run0.bind (run row17503Orientation.signs 8 0x605261949081867164a9619495a3a94164a950a891a4504354a14381a94153a891a891a4))).map Grid.toRows)
private def box17503_8_gram819_run8 : Option (Grid 11) := box17503_8_gram819_run8Rows.map Grid.ofRows
private theorem box17503_8_gram819_run8_eq : (box17503_8_gram819_run0.bind (run row17503Orientation.signs 8 0x605261949081867164a9619495a3a94164a950a891a4504354a14381a94153a891a891a4)) = box17503_8_gram819_run8 := by decide +kernel

private def box17503_8_gram819_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram819_run8.bind (run row17503Orientation.signs 8 0x605261949081867164a9619495a3a94164a950a8))).map Grid.toRows)
private def box17503_8_gram819_run16 : Option (Grid 11) := box17503_8_gram819_run16Rows.map Grid.ofRows
private theorem box17503_8_gram819_run16_eq : (box17503_8_gram819_run8.bind (run row17503Orientation.signs 8 0x605261949081867164a9619495a3a94164a950a8)) = box17503_8_gram819_run16 := by decide +kernel

private def box17503_8_gram819_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram819_run16.bind (run row17503Orientation.signs 2 0x60526194))).map Grid.toRows)
private def box17503_8_gram819_run24 : Option (Grid 11) := box17503_8_gram819_run24Rows.map Grid.ofRows
private theorem box17503_8_gram819_run24_eq : (box17503_8_gram819_run16.bind (run row17503Orientation.signs 2 0x60526194)) = box17503_8_gram819_run24 := by decide +kernel

private theorem box17503_8_gram819_run : box17503_8_gram813_right.bind (run row17503Orientation.signs 26 0x605261949081867164a9619495a3a94164a950a891a4504354a14381a94153a891a891a451a4718387a184a1a981a381a081a031) = box17503_8_gram819_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x605261949081867164a9619495a3a94164a950a891a4504354a14381a94153a891a891a451a4718387a184a1a981a381a081a031 box17503_8_gram819_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x605261949081867164a9619495a3a94164a950a891a4504354a14381a94153a891a891a4 box17503_8_gram819_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x605261949081867164a9619495a3a94164a950a8 box17503_8_gram819_run16_eq (box17503_8_gram819_run24_eq)))

private def box17503_8_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram819_run24 0 0 8 10 (-134972278045934) false).map Grid.toRows)
private def box17503_8_gram819_left : Option (Grid 11) := box17503_8_gram819_leftRows.map Grid.ofRows
private theorem box17503_8_gram819_left_eq : splitChild? row17503Orientation.signs box17503_8_gram819_run24 0 0 8 10 (-134972278045934) false = box17503_8_gram819_left := by decide +kernel

private def box17503_8_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram819_run24 0 0 8 10 (-134972278045934) true).map Grid.toRows)
private def box17503_8_gram819_right : Option (Grid 11) := box17503_8_gram819_rightRows.map Grid.ofRows
private theorem box17503_8_gram819_right_eq : splitChild? row17503Orientation.signs box17503_8_gram819_run24 0 0 8 10 (-134972278045934) true = box17503_8_gram819_right := by decide +kernel

private def box17503_8_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram819_left.bind (run row17503Orientation.signs 8 0x9062605292a1908165712180215061a975a891a851a850a85198a09882a591a46194608495a3718387a184a1a981a0814081867184906480))).map Grid.toRows)
private def box17503_8_gram820_run0 : Option (Grid 11) := box17503_8_gram820_run0Rows.map Grid.ofRows
private theorem box17503_8_gram820_run0_eq : (box17503_8_gram819_left.bind (run row17503Orientation.signs 8 0x9062605292a1908165712180215061a975a891a851a850a85198a09882a591a46194608495a3718387a184a1a981a0814081867184906480)) = box17503_8_gram820_run0 := by decide +kernel

private def box17503_8_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram820_run0.bind (run row17503Orientation.signs 8 0x9062605292a1908165712180215061a975a891a851a850a85198a09882a591a46194608495a37183))).map Grid.toRows)
private def box17503_8_gram820_run8 : Option (Grid 11) := box17503_8_gram820_run8Rows.map Grid.ofRows
private theorem box17503_8_gram820_run8_eq : (box17503_8_gram820_run0.bind (run row17503Orientation.signs 8 0x9062605292a1908165712180215061a975a891a851a850a85198a09882a591a46194608495a37183)) = box17503_8_gram820_run8 := by decide +kernel

private def box17503_8_gram820_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram820_run8.bind (run row17503Orientation.signs 8 0x9062605292a1908165712180215061a975a891a851a850a8))).map Grid.toRows)
private def box17503_8_gram820_run16 : Option (Grid 11) := box17503_8_gram820_run16Rows.map Grid.ofRows
private theorem box17503_8_gram820_run16_eq : (box17503_8_gram820_run8.bind (run row17503Orientation.signs 8 0x9062605292a1908165712180215061a975a891a851a850a8)) = box17503_8_gram820_run16 := by decide +kernel

private def box17503_8_gram820_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram820_run16.bind (run row17503Orientation.signs 4 0x9062605292a19081))).map Grid.toRows)
private def box17503_8_gram820_run24 : Option (Grid 11) := box17503_8_gram820_run24Rows.map Grid.ofRows
private theorem box17503_8_gram820_run24_eq : (box17503_8_gram820_run16.bind (run row17503Orientation.signs 4 0x9062605292a19081)) = box17503_8_gram820_run24 := by decide +kernel

private theorem box17503_8_gram820_run : box17503_8_gram819_left.bind (run row17503Orientation.signs 28 0x9062605292a1908165712180215061a975a891a851a850a85198a09882a591a46194608495a3718387a184a1a981a0814081867184906480) = box17503_8_gram820_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x9062605292a1908165712180215061a975a891a851a850a85198a09882a591a46194608495a3718387a184a1a981a0814081867184906480 box17503_8_gram820_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x9062605292a1908165712180215061a975a891a851a850a85198a09882a591a46194608495a37183 box17503_8_gram820_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x9062605292a1908165712180215061a975a891a851a850a8 box17503_8_gram820_run16_eq (box17503_8_gram820_run24_eq)))

def box17503_8_gram820 : Tree 11 := .close 28 0x9062605292a1908165712180215061a975a891a851a850a85198a09882a591a46194608495a3718387a184a1a981a0814081867184906480
private theorem box17503_8_gram820_checked : box17503_8_gram820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram819_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram820_run (by decide +kernel)

private def box17503_8_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram819_right.bind (run row17503Orientation.signs 8 0x6480619460524081867142518490648051a890a850a8619454a386716480))).map Grid.toRows)
private def box17503_8_gram821_run0 : Option (Grid 11) := box17503_8_gram821_run0Rows.map Grid.ofRows
private theorem box17503_8_gram821_run0_eq : (box17503_8_gram819_right.bind (run row17503Orientation.signs 8 0x6480619460524081867142518490648051a890a850a8619454a386716480)) = box17503_8_gram821_run0 := by decide +kernel

private def box17503_8_gram821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram821_run0.bind (run row17503Orientation.signs 7 0x6480619460524081867142518490))).map Grid.toRows)
private def box17503_8_gram821_run8 : Option (Grid 11) := box17503_8_gram821_run8Rows.map Grid.ofRows
private theorem box17503_8_gram821_run8_eq : (box17503_8_gram821_run0.bind (run row17503Orientation.signs 7 0x6480619460524081867142518490)) = box17503_8_gram821_run8 := by decide +kernel

private theorem box17503_8_gram821_run : box17503_8_gram819_right.bind (run row17503Orientation.signs 15 0x6480619460524081867142518490648051a890a850a8619454a386716480) = box17503_8_gram821_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x6480619460524081867142518490648051a890a850a8619454a386716480 box17503_8_gram821_run0_eq (box17503_8_gram821_run8_eq)

private def box17503_8_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram821_run8 0 0 1 8 (112424931593711) false).map Grid.toRows)
private def box17503_8_gram821_left : Option (Grid 11) := box17503_8_gram821_leftRows.map Grid.ofRows
private theorem box17503_8_gram821_left_eq : splitChild? row17503Orientation.signs box17503_8_gram821_run8 0 0 1 8 (112424931593711) false = box17503_8_gram821_left := by decide +kernel

private def box17503_8_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram821_run8 0 0 1 8 (112424931593711) true).map Grid.toRows)
private def box17503_8_gram821_right : Option (Grid 11) := box17503_8_gram821_rightRows.map Grid.ofRows
private theorem box17503_8_gram821_right_eq : splitChild? row17503Orientation.signs box17503_8_gram821_run8 0 0 1 8 (112424931593711) true = box17503_8_gram821_right := by decide +kernel

private def box17503_8_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram821_left.bind (run row17503Orientation.signs 8 0x90626052928192312180215050a8519860849381a081908140818031))).map Grid.toRows)
private def box17503_8_gram822_run0 : Option (Grid 11) := box17503_8_gram822_run0Rows.map Grid.ofRows
private theorem box17503_8_gram822_run0_eq : (box17503_8_gram821_left.bind (run row17503Orientation.signs 8 0x90626052928192312180215050a8519860849381a081908140818031)) = box17503_8_gram822_run0 := by decide +kernel

private def box17503_8_gram822_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram822_run0.bind (run row17503Orientation.signs 6 0x906260529281923121802150))).map Grid.toRows)
private def box17503_8_gram822_run8 : Option (Grid 11) := box17503_8_gram822_run8Rows.map Grid.ofRows
private theorem box17503_8_gram822_run8_eq : (box17503_8_gram822_run0.bind (run row17503Orientation.signs 6 0x906260529281923121802150)) = box17503_8_gram822_run8 := by decide +kernel

private theorem box17503_8_gram822_run : box17503_8_gram821_left.bind (run row17503Orientation.signs 14 0x90626052928192312180215050a8519860849381a081908140818031) = box17503_8_gram822_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x90626052928192312180215050a8519860849381a081908140818031 box17503_8_gram822_run0_eq (box17503_8_gram822_run8_eq)

def box17503_8_gram822 : Tree 11 := .close 14 0x90626052928192312180215050a8519860849381a081908140818031
private theorem box17503_8_gram822_checked : box17503_8_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram821_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram822_run (by decide +kernel)

private def box17503_8_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram821_right.bind (run row17503Orientation.signs 8 0x729197817261725121802150824075a891a861a85198429691a4508495a354a392a3718387a184a1a981a381938140818031))).map Grid.toRows)
private def box17503_8_gram823_run0 : Option (Grid 11) := box17503_8_gram823_run0Rows.map Grid.ofRows
private theorem box17503_8_gram823_run0_eq : (box17503_8_gram821_right.bind (run row17503Orientation.signs 8 0x729197817261725121802150824075a891a861a85198429691a4508495a354a392a3718387a184a1a981a381938140818031)) = box17503_8_gram823_run0 := by decide +kernel

private def box17503_8_gram823_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram823_run0.bind (run row17503Orientation.signs 8 0x729197817261725121802150824075a891a861a85198429691a4508495a354a392a3))).map Grid.toRows)
private def box17503_8_gram823_run8 : Option (Grid 11) := box17503_8_gram823_run8Rows.map Grid.ofRows
private theorem box17503_8_gram823_run8_eq : (box17503_8_gram823_run0.bind (run row17503Orientation.signs 8 0x729197817261725121802150824075a891a861a85198429691a4508495a354a392a3)) = box17503_8_gram823_run8 := by decide +kernel

private def box17503_8_gram823_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram823_run8.bind (run row17503Orientation.signs 8 0x729197817261725121802150824075a891a8))).map Grid.toRows)
private def box17503_8_gram823_run16 : Option (Grid 11) := box17503_8_gram823_run16Rows.map Grid.ofRows
private theorem box17503_8_gram823_run16_eq : (box17503_8_gram823_run8.bind (run row17503Orientation.signs 8 0x729197817261725121802150824075a891a8)) = box17503_8_gram823_run16 := by decide +kernel

private def box17503_8_gram823_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram823_run16.bind (run row17503Orientation.signs 1 0x7291))).map Grid.toRows)
private def box17503_8_gram823_run24 : Option (Grid 11) := box17503_8_gram823_run24Rows.map Grid.ofRows
private theorem box17503_8_gram823_run24_eq : (box17503_8_gram823_run16.bind (run row17503Orientation.signs 1 0x7291)) = box17503_8_gram823_run24 := by decide +kernel

private theorem box17503_8_gram823_run : box17503_8_gram821_right.bind (run row17503Orientation.signs 25 0x729197817261725121802150824075a891a861a85198429691a4508495a354a392a3718387a184a1a981a381938140818031) = box17503_8_gram823_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x729197817261725121802150824075a891a861a85198429691a4508495a354a392a3718387a184a1a981a381938140818031 box17503_8_gram823_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x729197817261725121802150824075a891a861a85198429691a4508495a354a392a3 box17503_8_gram823_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x729197817261725121802150824075a891a8 box17503_8_gram823_run16_eq (box17503_8_gram823_run24_eq)))

def box17503_8_gram823 : Tree 11 := .close 25 0x729197817261725121802150824075a891a861a85198429691a4508495a354a392a3718387a184a1a981a381938140818031
private theorem box17503_8_gram823_checked : box17503_8_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram821_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram823_run (by decide +kernel)

def box17503_8_gram821 : Tree 11 := .split 15 0x6480619460524081867142518490648051a890a850a8619454a386716480 1 8 (112424931593711) box17503_8_gram822 box17503_8_gram823
private theorem box17503_8_gram821_checked : box17503_8_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram819_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram821_run box17503_8_gram821_left_eq box17503_8_gram821_right_eq box17503_8_gram822_checked box17503_8_gram823_checked

def box17503_8_gram819 : Tree 11 := .split 26 0x605261949081867164a9619495a3a94164a950a891a4504354a14381a94153a891a891a451a4718387a184a1a981a381a081a031 8 10 (-134972278045934) box17503_8_gram820 box17503_8_gram821
private theorem box17503_8_gram819_checked : box17503_8_gram819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram813_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram819_run box17503_8_gram819_left_eq box17503_8_gram819_right_eq box17503_8_gram820_checked box17503_8_gram821_checked

def box17503_8_gram813 : Tree 11 := .split 2 0x40818031 1 10 (160217974637284) box17503_8_gram814 box17503_8_gram819
private theorem box17503_8_gram813_checked : box17503_8_gram813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram812_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram813_run box17503_8_gram813_left_eq box17503_8_gram813_right_eq box17503_8_gram814_checked box17503_8_gram819_checked

private def box17503_8_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram812_right.bind (run row17503Orientation.signs 8 0x61946480867161946480867161944381519895a38491938164a953a891a4a371a94175a891a891a4718387a184a140a1a981a0818031))).map Grid.toRows)
private def box17503_8_gram824_run0 : Option (Grid 11) := box17503_8_gram824_run0Rows.map Grid.ofRows
private theorem box17503_8_gram824_run0_eq : (box17503_8_gram812_right.bind (run row17503Orientation.signs 8 0x61946480867161946480867161944381519895a38491938164a953a891a4a371a94175a891a891a4718387a184a140a1a981a0818031)) = box17503_8_gram824_run0 := by decide +kernel

private def box17503_8_gram824_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram824_run0.bind (run row17503Orientation.signs 8 0x61946480867161946480867161944381519895a38491938164a953a891a4a371a94175a891a8))).map Grid.toRows)
private def box17503_8_gram824_run8 : Option (Grid 11) := box17503_8_gram824_run8Rows.map Grid.ofRows
private theorem box17503_8_gram824_run8_eq : (box17503_8_gram824_run0.bind (run row17503Orientation.signs 8 0x61946480867161946480867161944381519895a38491938164a953a891a4a371a94175a891a8)) = box17503_8_gram824_run8 := by decide +kernel

private def box17503_8_gram824_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram824_run8.bind (run row17503Orientation.signs 8 0x61946480867161946480867161944381519895a38491))).map Grid.toRows)
private def box17503_8_gram824_run16 : Option (Grid 11) := box17503_8_gram824_run16Rows.map Grid.ofRows
private theorem box17503_8_gram824_run16_eq : (box17503_8_gram824_run8.bind (run row17503Orientation.signs 8 0x61946480867161946480867161944381519895a38491)) = box17503_8_gram824_run16 := by decide +kernel

private def box17503_8_gram824_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram824_run16.bind (run row17503Orientation.signs 3 0x619464808671))).map Grid.toRows)
private def box17503_8_gram824_run24 : Option (Grid 11) := box17503_8_gram824_run24Rows.map Grid.ofRows
private theorem box17503_8_gram824_run24_eq : (box17503_8_gram824_run16.bind (run row17503Orientation.signs 3 0x619464808671)) = box17503_8_gram824_run24 := by decide +kernel

private theorem box17503_8_gram824_run : box17503_8_gram812_right.bind (run row17503Orientation.signs 27 0x61946480867161946480867161944381519895a38491938164a953a891a4a371a94175a891a891a4718387a184a140a1a981a0818031) = box17503_8_gram824_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x61946480867161946480867161944381519895a38491938164a953a891a4a371a94175a891a891a4718387a184a140a1a981a0818031 box17503_8_gram824_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x61946480867161946480867161944381519895a38491938164a953a891a4a371a94175a891a8 box17503_8_gram824_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x61946480867161946480867161944381519895a38491 box17503_8_gram824_run16_eq (box17503_8_gram824_run24_eq)))

private def box17503_8_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram824_run24 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram824_left : Option (Grid 11) := box17503_8_gram824_leftRows.map Grid.ofRows
private theorem box17503_8_gram824_left_eq : splitChild? row17503Orientation.signs box17503_8_gram824_run24 0 0 1 10 (160217974637284) false = box17503_8_gram824_left := by decide +kernel

private def box17503_8_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram824_run24 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram824_right : Option (Grid 11) := box17503_8_gram824_rightRows.map Grid.ofRows
private theorem box17503_8_gram824_right_eq : splitChild? row17503Orientation.signs box17503_8_gram824_run24 0 0 1 10 (160217974637284) true = box17503_8_gram824_right := by decide +kernel

private def box17503_8_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram824_left.bind (run row17503Orientation.signs 8 0x31909310906260529081657161a9608492a3504375a184a154a140a1a941))).map Grid.toRows)
private def box17503_8_gram825_run0 : Option (Grid 11) := box17503_8_gram825_run0Rows.map Grid.ofRows
private theorem box17503_8_gram825_run0_eq : (box17503_8_gram824_left.bind (run row17503Orientation.signs 8 0x31909310906260529081657161a9608492a3504375a184a154a140a1a941)) = box17503_8_gram825_run0 := by decide +kernel

private def box17503_8_gram825_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram825_run0.bind (run row17503Orientation.signs 7 0x31909310906260529081657161a9))).map Grid.toRows)
private def box17503_8_gram825_run8 : Option (Grid 11) := box17503_8_gram825_run8Rows.map Grid.ofRows
private theorem box17503_8_gram825_run8_eq : (box17503_8_gram825_run0.bind (run row17503Orientation.signs 7 0x31909310906260529081657161a9)) = box17503_8_gram825_run8 := by decide +kernel

private theorem box17503_8_gram825_run : box17503_8_gram824_left.bind (run row17503Orientation.signs 15 0x31909310906260529081657161a9608492a3504375a184a154a140a1a941) = box17503_8_gram825_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x31909310906260529081657161a9608492a3504375a184a154a140a1a941 box17503_8_gram825_run0_eq (box17503_8_gram825_run8_eq)

def box17503_8_gram825 : Tree 11 := .close 15 0x31909310906260529081657161a9608492a3504375a184a154a140a1a941
private theorem box17503_8_gram825_checked : box17503_8_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram824_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram825_run (by decide +kernel)

private def box17503_8_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram824_right.bind (run row17503Orientation.signs 8 0x5062657161a975a891a8519891a46084508495a354a3867387a184a140a1a981a081a3716371a031))).map Grid.toRows)
private def box17503_8_gram826_run0 : Option (Grid 11) := box17503_8_gram826_run0Rows.map Grid.ofRows
private theorem box17503_8_gram826_run0_eq : (box17503_8_gram824_right.bind (run row17503Orientation.signs 8 0x5062657161a975a891a8519891a46084508495a354a3867387a184a140a1a981a081a3716371a031)) = box17503_8_gram826_run0 := by decide +kernel

private def box17503_8_gram826_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram826_run0.bind (run row17503Orientation.signs 8 0x5062657161a975a891a8519891a46084508495a354a38673))).map Grid.toRows)
private def box17503_8_gram826_run8 : Option (Grid 11) := box17503_8_gram826_run8Rows.map Grid.ofRows
private theorem box17503_8_gram826_run8_eq : (box17503_8_gram826_run0.bind (run row17503Orientation.signs 8 0x5062657161a975a891a8519891a46084508495a354a38673)) = box17503_8_gram826_run8 := by decide +kernel

private def box17503_8_gram826_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram826_run8.bind (run row17503Orientation.signs 4 0x5062657161a975a8))).map Grid.toRows)
private def box17503_8_gram826_run16 : Option (Grid 11) := box17503_8_gram826_run16Rows.map Grid.ofRows
private theorem box17503_8_gram826_run16_eq : (box17503_8_gram826_run8.bind (run row17503Orientation.signs 4 0x5062657161a975a8)) = box17503_8_gram826_run16 := by decide +kernel

private theorem box17503_8_gram826_run : box17503_8_gram824_right.bind (run row17503Orientation.signs 20 0x5062657161a975a891a8519891a46084508495a354a3867387a184a140a1a981a081a3716371a031) = box17503_8_gram826_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x5062657161a975a891a8519891a46084508495a354a3867387a184a140a1a981a081a3716371a031 box17503_8_gram826_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x5062657161a975a891a8519891a46084508495a354a38673 box17503_8_gram826_run8_eq (box17503_8_gram826_run16_eq))

def box17503_8_gram826 : Tree 11 := .close 20 0x5062657161a975a891a8519891a46084508495a354a3867387a184a140a1a981a081a3716371a031
private theorem box17503_8_gram826_checked : box17503_8_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram824_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram826_run (by decide +kernel)

def box17503_8_gram824 : Tree 11 := .split 27 0x61946480867161946480867161944381519895a38491938164a953a891a4a371a94175a891a891a4718387a184a140a1a981a0818031 1 10 (160217974637284) box17503_8_gram825 box17503_8_gram826
private theorem box17503_8_gram824_checked : box17503_8_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram812_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram824_run box17503_8_gram824_left_eq box17503_8_gram824_right_eq box17503_8_gram825_checked box17503_8_gram826_checked

def box17503_8_gram812 : Tree 11 := .split 6 0x9031938191a882a5a28584a1 1 8 (124662301298082) box17503_8_gram813 box17503_8_gram824
theorem box17503_8_gram812_checked : box17503_8_gram812.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram811_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram812_run box17503_8_gram812_left_eq box17503_8_gram812_right_eq box17503_8_gram813_checked box17503_8_gram824_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
