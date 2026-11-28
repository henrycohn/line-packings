module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram664_right.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_5_gram706_run0 : Option (Grid 11) := box17503_5_gram706_run0Rows.map Grid.ofRows
private theorem box17503_5_gram706_run0_eq : (box17503_5_gram664_right.bind (run row17503Orientation.signs 1 0xa371)) = box17503_5_gram706_run0 := by decide +kernel

private theorem box17503_5_gram706_run : box17503_5_gram664_right.bind (run row17503Orientation.signs 1 0xa371) = box17503_5_gram706_run0 :=
  box17503_5_gram706_run0_eq

private def box17503_5_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram706_run0 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram706_left : Option (Grid 11) := box17503_5_gram706_leftRows.map Grid.ofRows
private theorem box17503_5_gram706_left_eq : splitChild? row17503Orientation.signs box17503_5_gram706_run0 0 0 8 10 (-120189499548354) false = box17503_5_gram706_left := by decide +kernel

private def box17503_5_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram706_run0 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram706_right : Option (Grid 11) := box17503_5_gram706_rightRows.map Grid.ofRows
private theorem box17503_5_gram706_right_eq : splitChild? row17503Orientation.signs box17503_5_gram706_run0 0 0 8 10 (-120189499548354) true = box17503_5_gram706_right := by decide +kernel

private def box17503_5_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram706_left.bind (run row17503Orientation.signs 8 0x8671619454a3849164808671a941903191a46194648043818671a941619464a991a4a94153a891a454a1a371a94191a851a882a5a28591a451a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_5_gram707_run0 : Option (Grid 11) := box17503_5_gram707_run0Rows.map Grid.ofRows
private theorem box17503_5_gram707_run0_eq : (box17503_5_gram706_left.bind (run row17503Orientation.signs 8 0x8671619454a3849164808671a941903191a46194648043818671a941619464a991a4a94153a891a454a1a371a94191a851a882a5a28591a451a4718387a184a140a1a981a081)) = box17503_5_gram707_run0 := by decide +kernel

private def box17503_5_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram707_run0.bind (run row17503Orientation.signs 8 0x8671619454a3849164808671a941903191a46194648043818671a941619464a991a4a94153a891a454a1a371a94191a851a882a5a285))).map Grid.toRows)
private def box17503_5_gram707_run8 : Option (Grid 11) := box17503_5_gram707_run8Rows.map Grid.ofRows
private theorem box17503_5_gram707_run8_eq : (box17503_5_gram707_run0.bind (run row17503Orientation.signs 8 0x8671619454a3849164808671a941903191a46194648043818671a941619464a991a4a94153a891a454a1a371a94191a851a882a5a285)) = box17503_5_gram707_run8 := by decide +kernel

private def box17503_5_gram707_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram707_run8.bind (run row17503Orientation.signs 8 0x8671619454a3849164808671a941903191a46194648043818671a941619464a991a4a94153a8))).map Grid.toRows)
private def box17503_5_gram707_run16 : Option (Grid 11) := box17503_5_gram707_run16Rows.map Grid.ofRows
private theorem box17503_5_gram707_run16_eq : (box17503_5_gram707_run8.bind (run row17503Orientation.signs 8 0x8671619454a3849164808671a941903191a46194648043818671a941619464a991a4a94153a8)) = box17503_5_gram707_run16 := by decide +kernel

private def box17503_5_gram707_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram707_run16.bind (run row17503Orientation.signs 8 0x8671619454a3849164808671a941903191a461946480))).map Grid.toRows)
private def box17503_5_gram707_run24 : Option (Grid 11) := box17503_5_gram707_run24Rows.map Grid.ofRows
private theorem box17503_5_gram707_run24_eq : (box17503_5_gram707_run16.bind (run row17503Orientation.signs 8 0x8671619454a3849164808671a941903191a461946480)) = box17503_5_gram707_run24 := by decide +kernel

private def box17503_5_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram707_run24.bind (run row17503Orientation.signs 3 0x8671619454a3))).map Grid.toRows)
private def box17503_5_gram707_run32 : Option (Grid 11) := box17503_5_gram707_run32Rows.map Grid.ofRows
private theorem box17503_5_gram707_run32_eq : (box17503_5_gram707_run24.bind (run row17503Orientation.signs 3 0x8671619454a3)) = box17503_5_gram707_run32 := by decide +kernel

private theorem box17503_5_gram707_run : box17503_5_gram706_left.bind (run row17503Orientation.signs 35 0x8671619454a3849164808671a941903191a46194648043818671a941619464a991a4a94153a891a454a1a371a94191a851a882a5a28591a451a4718387a184a140a1a981a081) = box17503_5_gram707_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x8671619454a3849164808671a941903191a46194648043818671a941619464a991a4a94153a891a454a1a371a94191a851a882a5a28591a451a4718387a184a140a1a981a081 box17503_5_gram707_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x8671619454a3849164808671a941903191a46194648043818671a941619464a991a4a94153a891a454a1a371a94191a851a882a5a285 box17503_5_gram707_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x8671619454a3849164808671a941903191a46194648043818671a941619464a991a4a94153a8 box17503_5_gram707_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x8671619454a3849164808671a941903191a461946480 box17503_5_gram707_run24_eq (box17503_5_gram707_run32_eq))))

private def box17503_5_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram707_run32 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram707_left : Option (Grid 11) := box17503_5_gram707_leftRows.map Grid.ofRows
private theorem box17503_5_gram707_left_eq : splitChild? row17503Orientation.signs box17503_5_gram707_run32 0 0 1 8 (122614586246532) false = box17503_5_gram707_left := by decide +kernel

private def box17503_5_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram707_run32 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram707_right : Option (Grid 11) := box17503_5_gram707_rightRows.map Grid.ofRows
private theorem box17503_5_gram707_right_eq : splitChild? row17503Orientation.signs box17503_5_gram707_run32 0 0 1 8 (122614586246532) true = box17503_5_gram707_right := by decide +kernel

private def box17503_5_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram707_left.bind (run row17503Orientation.signs 8 0x82919271726191802180824061302130429661946094325454a390626052978143814081a3714251648050a851984296608495a354a392a37183504387a184a1849193814381a0819081408180316480))).map Grid.toRows)
private def box17503_5_gram708_run0 : Option (Grid 11) := box17503_5_gram708_run0Rows.map Grid.ofRows
private theorem box17503_5_gram708_run0_eq : (box17503_5_gram707_left.bind (run row17503Orientation.signs 8 0x82919271726191802180824061302130429661946094325454a390626052978143814081a3714251648050a851984296608495a354a392a37183504387a184a1849193814381a0819081408180316480)) = box17503_5_gram708_run0 := by decide +kernel

private def box17503_5_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram708_run0.bind (run row17503Orientation.signs 8 0x82919271726191802180824061302130429661946094325454a390626052978143814081a3714251648050a851984296608495a354a392a37183504387a184a1))).map Grid.toRows)
private def box17503_5_gram708_run8 : Option (Grid 11) := box17503_5_gram708_run8Rows.map Grid.ofRows
private theorem box17503_5_gram708_run8_eq : (box17503_5_gram708_run0.bind (run row17503Orientation.signs 8 0x82919271726191802180824061302130429661946094325454a390626052978143814081a3714251648050a851984296608495a354a392a37183504387a184a1)) = box17503_5_gram708_run8 := by decide +kernel

private def box17503_5_gram708_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram708_run8.bind (run row17503Orientation.signs 8 0x82919271726191802180824061302130429661946094325454a390626052978143814081a3714251648050a851984296))).map Grid.toRows)
private def box17503_5_gram708_run16 : Option (Grid 11) := box17503_5_gram708_run16Rows.map Grid.ofRows
private theorem box17503_5_gram708_run16_eq : (box17503_5_gram708_run8.bind (run row17503Orientation.signs 8 0x82919271726191802180824061302130429661946094325454a390626052978143814081a3714251648050a851984296)) = box17503_5_gram708_run16 := by decide +kernel

private def box17503_5_gram708_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram708_run16.bind (run row17503Orientation.signs 8 0x82919271726191802180824061302130429661946094325454a3906260529781))).map Grid.toRows)
private def box17503_5_gram708_run24 : Option (Grid 11) := box17503_5_gram708_run24Rows.map Grid.ofRows
private theorem box17503_5_gram708_run24_eq : (box17503_5_gram708_run16.bind (run row17503Orientation.signs 8 0x82919271726191802180824061302130429661946094325454a3906260529781)) = box17503_5_gram708_run24 := by decide +kernel

private def box17503_5_gram708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram708_run24.bind (run row17503Orientation.signs 8 0x82919271726191802180824061302130))).map Grid.toRows)
private def box17503_5_gram708_run32 : Option (Grid 11) := box17503_5_gram708_run32Rows.map Grid.ofRows
private theorem box17503_5_gram708_run32_eq : (box17503_5_gram708_run24.bind (run row17503Orientation.signs 8 0x82919271726191802180824061302130)) = box17503_5_gram708_run32 := by decide +kernel

private theorem box17503_5_gram708_run : box17503_5_gram707_left.bind (run row17503Orientation.signs 40 0x82919271726191802180824061302130429661946094325454a390626052978143814081a3714251648050a851984296608495a354a392a37183504387a184a1849193814381a0819081408180316480) = box17503_5_gram708_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x82919271726191802180824061302130429661946094325454a390626052978143814081a3714251648050a851984296608495a354a392a37183504387a184a1849193814381a0819081408180316480 box17503_5_gram708_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x82919271726191802180824061302130429661946094325454a390626052978143814081a3714251648050a851984296608495a354a392a37183504387a184a1 box17503_5_gram708_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x82919271726191802180824061302130429661946094325454a390626052978143814081a3714251648050a851984296 box17503_5_gram708_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x82919271726191802180824061302130429661946094325454a3906260529781 box17503_5_gram708_run24_eq (box17503_5_gram708_run32_eq))))

def box17503_5_gram708 : Tree 11 := .close 40 0x82919271726191802180824061302130429661946094325454a390626052978143814081a3714251648050a851984296608495a354a392a37183504387a184a1849193814381a0819081408180316480
private theorem box17503_5_gram708_checked : box17503_5_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram707_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram708_run (by decide +kernel)

private def box17503_5_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram707_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_5_gram709_run0 : Option (Grid 11) := box17503_5_gram709_run0Rows.map Grid.ofRows
private theorem box17503_5_gram709_run0_eq : (box17503_5_gram707_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_5_gram709_run0 := by decide +kernel

private theorem box17503_5_gram709_run : box17503_5_gram707_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_5_gram709_run0 :=
  box17503_5_gram709_run0_eq

def box17503_5_gram709 : Tree 11 := .close 1 0x91a8
private theorem box17503_5_gram709_checked : box17503_5_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram707_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram709_run (by decide +kernel)

def box17503_5_gram707 : Tree 11 := .split 35 0x8671619454a3849164808671a941903191a46194648043818671a941619464a991a4a94153a891a454a1a371a94191a851a882a5a28591a451a4718387a184a140a1a981a081 1 8 (122614586246532) box17503_5_gram708 box17503_5_gram709
private theorem box17503_5_gram707_checked : box17503_5_gram707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram706_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram707_run box17503_5_gram707_left_eq box17503_5_gram707_right_eq box17503_5_gram708_checked box17503_5_gram709_checked

private def box17503_5_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram706_right.bind (run row17503Orientation.signs 5 0x51a453a891a891a4a981))).map Grid.toRows)
private def box17503_5_gram710_run0 : Option (Grid 11) := box17503_5_gram710_run0Rows.map Grid.ofRows
private theorem box17503_5_gram710_run0_eq : (box17503_5_gram706_right.bind (run row17503Orientation.signs 5 0x51a453a891a891a4a981)) = box17503_5_gram710_run0 := by decide +kernel

private theorem box17503_5_gram710_run : box17503_5_gram706_right.bind (run row17503Orientation.signs 5 0x51a453a891a891a4a981) = box17503_5_gram710_run0 :=
  box17503_5_gram710_run0_eq

private def box17503_5_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram710_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram710_left : Option (Grid 11) := box17503_5_gram710_leftRows.map Grid.ofRows
private theorem box17503_5_gram710_left_eq : splitChild? row17503Orientation.signs box17503_5_gram710_run0 0 0 1 8 (122614586246532) false = box17503_5_gram710_left := by decide +kernel

private def box17503_5_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram710_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram710_right : Option (Grid 11) := box17503_5_gram710_rightRows.map Grid.ofRows
private theorem box17503_5_gram710_right_eq : splitChild? row17503Orientation.signs box17503_5_gram710_run0 0 0 1 8 (122614586246532) true = box17503_5_gram710_right := by decide +kernel

private def box17503_5_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram710_left.bind (run row17503Orientation.signs 4 0x90319381a0818031))).map Grid.toRows)
private def box17503_5_gram711_run0 : Option (Grid 11) := box17503_5_gram711_run0Rows.map Grid.ofRows
private theorem box17503_5_gram711_run0_eq : (box17503_5_gram710_left.bind (run row17503Orientation.signs 4 0x90319381a0818031)) = box17503_5_gram711_run0 := by decide +kernel

private theorem box17503_5_gram711_run : box17503_5_gram710_left.bind (run row17503Orientation.signs 4 0x90319381a0818031) = box17503_5_gram711_run0 :=
  box17503_5_gram711_run0_eq

private def box17503_5_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram711_run0 0 0 1 10 (184029020196662) false).map Grid.toRows)
private def box17503_5_gram711_left : Option (Grid 11) := box17503_5_gram711_leftRows.map Grid.ofRows
private theorem box17503_5_gram711_left_eq : splitChild? row17503Orientation.signs box17503_5_gram711_run0 0 0 1 10 (184029020196662) false = box17503_5_gram711_left := by decide +kernel

private def box17503_5_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram711_run0 0 0 1 10 (184029020196662) true).map Grid.toRows)
private def box17503_5_gram711_right : Option (Grid 11) := box17503_5_gram711_rightRows.map Grid.ofRows
private theorem box17503_5_gram711_right_eq : splitChild? row17503Orientation.signs box17503_5_gram711_run0 0 0 1 10 (184029020196662) true = box17503_5_gram711_right := by decide +kernel

private def box17503_5_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram711_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4504354a1a981438151a891a4718387a184a140a1a981a031))).map Grid.toRows)
private def box17503_5_gram712_run0 : Option (Grid 11) := box17503_5_gram712_run0Rows.map Grid.ofRows
private theorem box17503_5_gram712_run0_eq : (box17503_5_gram711_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4504354a1a981438151a891a4718387a184a140a1a981a031)) = box17503_5_gram712_run0 := by decide +kernel

private def box17503_5_gram712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram712_run0.bind (run row17503Orientation.signs 7 0x91a4a98191a4504354a1a9814381))).map Grid.toRows)
private def box17503_5_gram712_run8 : Option (Grid 11) := box17503_5_gram712_run8Rows.map Grid.ofRows
private theorem box17503_5_gram712_run8_eq : (box17503_5_gram712_run0.bind (run row17503Orientation.signs 7 0x91a4a98191a4504354a1a9814381)) = box17503_5_gram712_run8 := by decide +kernel

private theorem box17503_5_gram712_run : box17503_5_gram711_left.bind (run row17503Orientation.signs 15 0x91a4a98191a4504354a1a981438151a891a4718387a184a140a1a981a031) = box17503_5_gram712_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x91a4a98191a4504354a1a981438151a891a4718387a184a140a1a981a031 box17503_5_gram712_run0_eq (box17503_5_gram712_run8_eq)

private def box17503_5_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram712_run8 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram712_left : Option (Grid 11) := box17503_5_gram712_leftRows.map Grid.ofRows
private theorem box17503_5_gram712_left_eq : splitChild? row17503Orientation.signs box17503_5_gram712_run8 0 0 8 10 (-107421595418692) false = box17503_5_gram712_left := by decide +kernel

private def box17503_5_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram712_run8 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram712_right : Option (Grid 11) := box17503_5_gram712_rightRows.map Grid.ofRows
private theorem box17503_5_gram712_right_eq : splitChild? row17503Orientation.signs box17503_5_gram712_run8 0 0 8 10 (-107421595418692) true = box17503_5_gram712_right := by decide +kernel

private def box17503_5_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram712_left.bind (run row17503Orientation.signs 8 0x8052504254a14081824051984296849192719231215095a893a891a8519891a4425397814251a94164805198a98591a495a354a3605293814381a371a94153a891a851a850a886a782a591a4718387a184a140a1a981a381a081))).map Grid.toRows)
private def box17503_5_gram713_run0 : Option (Grid 11) := box17503_5_gram713_run0Rows.map Grid.ofRows
private theorem box17503_5_gram713_run0_eq : (box17503_5_gram712_left.bind (run row17503Orientation.signs 8 0x8052504254a14081824051984296849192719231215095a893a891a8519891a4425397814251a94164805198a98591a495a354a3605293814381a371a94153a891a851a850a886a782a591a4718387a184a140a1a981a381a081)) = box17503_5_gram713_run0 := by decide +kernel

private def box17503_5_gram713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram713_run0.bind (run row17503Orientation.signs 8 0x8052504254a14081824051984296849192719231215095a893a891a8519891a4425397814251a94164805198a98591a495a354a3605293814381a371a94153a891a851a850a886a782a5))).map Grid.toRows)
private def box17503_5_gram713_run8 : Option (Grid 11) := box17503_5_gram713_run8Rows.map Grid.ofRows
private theorem box17503_5_gram713_run8_eq : (box17503_5_gram713_run0.bind (run row17503Orientation.signs 8 0x8052504254a14081824051984296849192719231215095a893a891a8519891a4425397814251a94164805198a98591a495a354a3605293814381a371a94153a891a851a850a886a782a5)) = box17503_5_gram713_run8 := by decide +kernel

private def box17503_5_gram713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram713_run8.bind (run row17503Orientation.signs 8 0x8052504254a14081824051984296849192719231215095a893a891a8519891a4425397814251a94164805198a98591a495a354a3605293814381))).map Grid.toRows)
private def box17503_5_gram713_run16 : Option (Grid 11) := box17503_5_gram713_run16Rows.map Grid.ofRows
private theorem box17503_5_gram713_run16_eq : (box17503_5_gram713_run8.bind (run row17503Orientation.signs 8 0x8052504254a14081824051984296849192719231215095a893a891a8519891a4425397814251a94164805198a98591a495a354a3605293814381)) = box17503_5_gram713_run16 := by decide +kernel

private def box17503_5_gram713_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram713_run16.bind (run row17503Orientation.signs 8 0x8052504254a14081824051984296849192719231215095a893a891a8519891a4425397814251a9416480))).map Grid.toRows)
private def box17503_5_gram713_run24 : Option (Grid 11) := box17503_5_gram713_run24Rows.map Grid.ofRows
private theorem box17503_5_gram713_run24_eq : (box17503_5_gram713_run16.bind (run row17503Orientation.signs 8 0x8052504254a14081824051984296849192719231215095a893a891a8519891a4425397814251a9416480)) = box17503_5_gram713_run24 := by decide +kernel

private def box17503_5_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram713_run24.bind (run row17503Orientation.signs 8 0x8052504254a14081824051984296849192719231215095a893a8))).map Grid.toRows)
private def box17503_5_gram713_run32 : Option (Grid 11) := box17503_5_gram713_run32Rows.map Grid.ofRows
private theorem box17503_5_gram713_run32_eq : (box17503_5_gram713_run24.bind (run row17503Orientation.signs 8 0x8052504254a14081824051984296849192719231215095a893a8)) = box17503_5_gram713_run32 := by decide +kernel

private def box17503_5_gram713_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram713_run32.bind (run row17503Orientation.signs 5 0x8052504254a140818240))).map Grid.toRows)
private def box17503_5_gram713_run40 : Option (Grid 11) := box17503_5_gram713_run40Rows.map Grid.ofRows
private theorem box17503_5_gram713_run40_eq : (box17503_5_gram713_run32.bind (run row17503Orientation.signs 5 0x8052504254a140818240)) = box17503_5_gram713_run40 := by decide +kernel

private theorem box17503_5_gram713_run : box17503_5_gram712_left.bind (run row17503Orientation.signs 45 0x8052504254a14081824051984296849192719231215095a893a891a8519891a4425397814251a94164805198a98591a495a354a3605293814381a371a94153a891a851a850a886a782a591a4718387a184a140a1a981a381a081) = box17503_5_gram713_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x8052504254a14081824051984296849192719231215095a893a891a8519891a4425397814251a94164805198a98591a495a354a3605293814381a371a94153a891a851a850a886a782a591a4718387a184a140a1a981a381a081 box17503_5_gram713_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x8052504254a14081824051984296849192719231215095a893a891a8519891a4425397814251a94164805198a98591a495a354a3605293814381a371a94153a891a851a850a886a782a5 box17503_5_gram713_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x8052504254a14081824051984296849192719231215095a893a891a8519891a4425397814251a94164805198a98591a495a354a3605293814381 box17503_5_gram713_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x8052504254a14081824051984296849192719231215095a893a891a8519891a4425397814251a9416480 box17503_5_gram713_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x8052504254a14081824051984296849192719231215095a893a8 box17503_5_gram713_run32_eq (box17503_5_gram713_run40_eq)))))

def box17503_5_gram713 : Tree 11 := .close 45 0x8052504254a14081824051984296849192719231215095a893a891a8519891a4425397814251a94164805198a98591a495a354a3605293814381a371a94153a891a851a850a886a782a591a4718387a184a140a1a981a381a081
private theorem box17503_5_gram713_checked : box17503_5_gram713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram712_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram713_run (by decide +kernel)

private def box17503_5_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram712_right.bind (run row17503Orientation.signs 5 0x605253a891a850a8a381))).map Grid.toRows)
private def box17503_5_gram714_run0 : Option (Grid 11) := box17503_5_gram714_run0Rows.map Grid.ofRows
private theorem box17503_5_gram714_run0_eq : (box17503_5_gram712_right.bind (run row17503Orientation.signs 5 0x605253a891a850a8a381)) = box17503_5_gram714_run0 := by decide +kernel

private theorem box17503_5_gram714_run : box17503_5_gram712_right.bind (run row17503Orientation.signs 5 0x605253a891a850a8a381) = box17503_5_gram714_run0 :=
  box17503_5_gram714_run0_eq

private def box17503_5_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram714_run0 0 0 1 8 (110250863233233) false).map Grid.toRows)
private def box17503_5_gram714_left : Option (Grid 11) := box17503_5_gram714_leftRows.map Grid.ofRows
private theorem box17503_5_gram714_left_eq : splitChild? row17503Orientation.signs box17503_5_gram714_run0 0 0 1 8 (110250863233233) false = box17503_5_gram714_left := by decide +kernel

private def box17503_5_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram714_run0 0 0 1 8 (110250863233233) true).map Grid.toRows)
private def box17503_5_gram714_right : Option (Grid 11) := box17503_5_gram714_rightRows.map Grid.ofRows
private theorem box17503_5_gram714_right_eq : splitChild? row17503Orientation.signs box17503_5_gram714_run0 0 0 1 8 (110250863233233) true = box17503_5_gram714_right := by decide +kernel

private def box17503_5_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram714_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a02180a250215050a85198a98595a3a943a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram715_run0 : Option (Grid 11) := box17503_5_gram715_run0Rows.map Grid.ofRows
private theorem box17503_5_gram715_run0_eq : (box17503_5_gram714_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a02180a250215050a85198a98595a3a943a38193814381a0818031)) = box17503_5_gram715_run0 := by decide +kernel

private def box17503_5_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram715_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a02180a250215050a85198))).map Grid.toRows)
private def box17503_5_gram715_run8 : Option (Grid 11) := box17503_5_gram715_run8Rows.map Grid.ofRows
private theorem box17503_5_gram715_run8_eq : (box17503_5_gram715_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a482a02180a250215050a85198)) = box17503_5_gram715_run8 := by decide +kernel

private def box17503_5_gram715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram715_run8.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_5_gram715_run16 : Option (Grid 11) := box17503_5_gram715_run16Rows.map Grid.ofRows
private theorem box17503_5_gram715_run16_eq : (box17503_5_gram715_run8.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_5_gram715_run16 := by decide +kernel

private theorem box17503_5_gram715_run : box17503_5_gram714_left.bind (run row17503Orientation.signs 19 0x321032a921a9a28591a482a02180a250215050a85198a98595a3a943a38193814381a0818031) = box17503_5_gram715_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032a921a9a28591a482a02180a250215050a85198a98595a3a943a38193814381a0818031 box17503_5_gram715_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a9a28591a482a02180a250215050a85198 box17503_5_gram715_run8_eq (box17503_5_gram715_run16_eq))

def box17503_5_gram715 : Tree 11 := .close 19 0x321032a921a9a28591a482a02180a250215050a85198a98595a3a943a38193814381a0818031
private theorem box17503_5_gram715_checked : box17503_5_gram715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram714_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram715_run (by decide +kernel)

private def box17503_5_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram714_right.bind (run row17503Orientation.signs 8 0x9532938192319180215032405198429691a4a9439052438190819271425192316480215095a893a853a891a851a850a8519886a7a98591a495a37183a94387a184a140a19781a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram716_run0 : Option (Grid 11) := box17503_5_gram716_run0Rows.map Grid.ofRows
private theorem box17503_5_gram716_run0_eq : (box17503_5_gram714_right.bind (run row17503Orientation.signs 8 0x9532938192319180215032405198429691a4a9439052438190819271425192316480215095a893a853a891a851a850a8519886a7a98591a495a37183a94387a184a140a19781a38193814381a0818031)) = box17503_5_gram716_run0 := by decide +kernel

private def box17503_5_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram716_run0.bind (run row17503Orientation.signs 8 0x9532938192319180215032405198429691a4a9439052438190819271425192316480215095a893a853a891a851a850a8519886a7a98591a495a37183a94387a1))).map Grid.toRows)
private def box17503_5_gram716_run8 : Option (Grid 11) := box17503_5_gram716_run8Rows.map Grid.ofRows
private theorem box17503_5_gram716_run8_eq : (box17503_5_gram716_run0.bind (run row17503Orientation.signs 8 0x9532938192319180215032405198429691a4a9439052438190819271425192316480215095a893a853a891a851a850a8519886a7a98591a495a37183a94387a1)) = box17503_5_gram716_run8 := by decide +kernel

private def box17503_5_gram716_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram716_run8.bind (run row17503Orientation.signs 8 0x9532938192319180215032405198429691a4a9439052438190819271425192316480215095a893a853a891a851a850a8))).map Grid.toRows)
private def box17503_5_gram716_run16 : Option (Grid 11) := box17503_5_gram716_run16Rows.map Grid.ofRows
private theorem box17503_5_gram716_run16_eq : (box17503_5_gram716_run8.bind (run row17503Orientation.signs 8 0x9532938192319180215032405198429691a4a9439052438190819271425192316480215095a893a853a891a851a850a8)) = box17503_5_gram716_run16 := by decide +kernel

private def box17503_5_gram716_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram716_run16.bind (run row17503Orientation.signs 8 0x9532938192319180215032405198429691a4a943905243819081927142519231))).map Grid.toRows)
private def box17503_5_gram716_run24 : Option (Grid 11) := box17503_5_gram716_run24Rows.map Grid.ofRows
private theorem box17503_5_gram716_run24_eq : (box17503_5_gram716_run16.bind (run row17503Orientation.signs 8 0x9532938192319180215032405198429691a4a943905243819081927142519231)) = box17503_5_gram716_run24 := by decide +kernel

private def box17503_5_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram716_run24.bind (run row17503Orientation.signs 8 0x95329381923191802150324051984296))).map Grid.toRows)
private def box17503_5_gram716_run32 : Option (Grid 11) := box17503_5_gram716_run32Rows.map Grid.ofRows
private theorem box17503_5_gram716_run32_eq : (box17503_5_gram716_run24.bind (run row17503Orientation.signs 8 0x95329381923191802150324051984296)) = box17503_5_gram716_run32 := by decide +kernel

private theorem box17503_5_gram716_run : box17503_5_gram714_right.bind (run row17503Orientation.signs 40 0x9532938192319180215032405198429691a4a9439052438190819271425192316480215095a893a853a891a851a850a8519886a7a98591a495a37183a94387a184a140a19781a38193814381a0818031) = box17503_5_gram716_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x9532938192319180215032405198429691a4a9439052438190819271425192316480215095a893a853a891a851a850a8519886a7a98591a495a37183a94387a184a140a19781a38193814381a0818031 box17503_5_gram716_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x9532938192319180215032405198429691a4a9439052438190819271425192316480215095a893a853a891a851a850a8519886a7a98591a495a37183a94387a1 box17503_5_gram716_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x9532938192319180215032405198429691a4a9439052438190819271425192316480215095a893a853a891a851a850a8 box17503_5_gram716_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x9532938192319180215032405198429691a4a943905243819081927142519231 box17503_5_gram716_run24_eq (box17503_5_gram716_run32_eq))))

def box17503_5_gram716 : Tree 11 := .close 40 0x9532938192319180215032405198429691a4a9439052438190819271425192316480215095a893a853a891a851a850a8519886a7a98591a495a37183a94387a184a140a19781a38193814381a0818031
private theorem box17503_5_gram716_checked : box17503_5_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram714_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram716_run (by decide +kernel)

def box17503_5_gram714 : Tree 11 := .split 5 0x605253a891a850a8a381 1 8 (110250863233233) box17503_5_gram715 box17503_5_gram716
private theorem box17503_5_gram714_checked : box17503_5_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram712_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram714_run box17503_5_gram714_left_eq box17503_5_gram714_right_eq box17503_5_gram715_checked box17503_5_gram716_checked

def box17503_5_gram712 : Tree 11 := .split 15 0x91a4a98191a4504354a1a981438151a891a4718387a184a140a1a981a031 8 10 (-107421595418692) box17503_5_gram713 box17503_5_gram714
private theorem box17503_5_gram712_checked : box17503_5_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram711_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram712_run box17503_5_gram712_left_eq box17503_5_gram712_right_eq box17503_5_gram713_checked box17503_5_gram714_checked

private def box17503_5_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram711_right.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781938190818671612053a891a85198a98591a4619495a3a943605293814381a371648053a891a850a886a791a450a4718387a184a154a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_5_gram717_run0 : Option (Grid 11) := box17503_5_gram717_run0Rows.map Grid.ofRows
private theorem box17503_5_gram717_run0_eq : (box17503_5_gram711_right.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781938190818671612053a891a85198a98591a4619495a3a943605293814381a371648053a891a850a886a791a450a4718387a184a154a140a1a981a081a371a031)) = box17503_5_gram717_run0 := by decide +kernel

private def box17503_5_gram717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram717_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781938190818671612053a891a85198a98591a4619495a3a943605293814381a371648053a891a850a886a791a450a47183))).map Grid.toRows)
private def box17503_5_gram717_run8 : Option (Grid 11) := box17503_5_gram717_run8Rows.map Grid.ofRows
private theorem box17503_5_gram717_run8_eq : (box17503_5_gram717_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781938190818671612053a891a85198a98591a4619495a3a943605293814381a371648053a891a850a886a791a450a47183)) = box17503_5_gram717_run8 := by decide +kernel

private def box17503_5_gram717_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram717_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781938190818671612053a891a85198a98591a4619495a3a943605293814381a371))).map Grid.toRows)
private def box17503_5_gram717_run16 : Option (Grid 11) := box17503_5_gram717_run16Rows.map Grid.ofRows
private theorem box17503_5_gram717_run16_eq : (box17503_5_gram717_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781938190818671612053a891a85198a98591a4619495a3a943605293814381a371)) = box17503_5_gram717_run16 := by decide +kernel

private def box17503_5_gram717_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram717_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781938190818671612053a891a85198a985))).map Grid.toRows)
private def box17503_5_gram717_run24 : Option (Grid 11) := box17503_5_gram717_run24Rows.map Grid.ofRows
private theorem box17503_5_gram717_run24_eq : (box17503_5_gram717_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781938190818671612053a891a85198a985)) = box17503_5_gram717_run24 := by decide +kernel

private def box17503_5_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram717_run24.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781))).map Grid.toRows)
private def box17503_5_gram717_run32 : Option (Grid 11) := box17503_5_gram717_run32Rows.map Grid.ofRows
private theorem box17503_5_gram717_run32_eq : (box17503_5_gram717_run24.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781)) = box17503_5_gram717_run32 := by decide +kernel

private def box17503_5_gram717_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram717_run32.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390624381))).map Grid.toRows)
private def box17503_5_gram717_run40 : Option (Grid 11) := box17503_5_gram717_run40Rows.map Grid.ofRows
private theorem box17503_5_gram717_run40_eq : (box17503_5_gram717_run32.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a3a94390624381)) = box17503_5_gram717_run40 := by decide +kernel

private def box17503_5_gram717_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram717_run40.bind (run row17503Orientation.signs 2 0x54205098))).map Grid.toRows)
private def box17503_5_gram717_run48 : Option (Grid 11) := box17503_5_gram717_run48Rows.map Grid.ofRows
private theorem box17503_5_gram717_run48_eq : (box17503_5_gram717_run40.bind (run row17503Orientation.signs 2 0x54205098)) = box17503_5_gram717_run48 := by decide +kernel

private theorem box17503_5_gram717_run : box17503_5_gram711_right.bind (run row17503Orientation.signs 50 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781938190818671612053a891a85198a98591a4619495a3a943605293814381a371648053a891a850a886a791a450a4718387a184a154a140a1a981a081a371a031) = box17503_5_gram717_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781938190818671612053a891a85198a98591a4619495a3a943605293814381a371648053a891a850a886a791a450a4718387a184a154a140a1a981a081a371a031 box17503_5_gram717_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781938190818671612053a891a85198a98591a4619495a3a943605293814381a371648053a891a850a886a791a450a47183 box17503_5_gram717_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781938190818671612053a891a85198a98591a4619495a3a943605293814381a371 box17503_5_gram717_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781938190818671612053a891a85198a985 box17503_5_gram717_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781 box17503_5_gram717_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x5420509842964096609495a354a3a94390624381 box17503_5_gram717_run40_eq (box17503_5_gram717_run48_eq))))))

def box17503_5_gram717 : Tree 11 := .close 50 0x5420509842964096609495a354a3a94390624381927164802150608492a3a94384919781938190818671612053a891a85198a98591a4619495a3a943605293814381a371648053a891a850a886a791a450a4718387a184a154a140a1a981a081a371a031
private theorem box17503_5_gram717_checked : box17503_5_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram711_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram717_run (by decide +kernel)

def box17503_5_gram711 : Tree 11 := .split 4 0x90319381a0818031 1 10 (184029020196662) box17503_5_gram712 box17503_5_gram717
private theorem box17503_5_gram711_checked : box17503_5_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram710_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram711_run box17503_5_gram711_left_eq box17503_5_gram711_right_eq box17503_5_gram712_checked box17503_5_gram717_checked

private def box17503_5_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram710_right.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941215064a950a8519891a492a3504384914251a94153a891a85198a98591a495a354a393814381a371a94191a886a791a4718387a184a154a140a1a981a0818031))).map Grid.toRows)
private def box17503_5_gram718_run0 : Option (Grid 11) := box17503_5_gram718_run0Rows.map Grid.ofRows
private theorem box17503_5_gram718_run0_eq : (box17503_5_gram710_right.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941215064a950a8519891a492a3504384914251a94153a891a85198a98591a495a354a393814381a371a94191a886a791a4718387a184a154a140a1a981a0818031)) = box17503_5_gram718_run0 := by decide +kernel

private def box17503_5_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram718_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941215064a950a8519891a492a3504384914251a94153a891a85198a98591a495a354a393814381a371a94191a886a791a4))).map Grid.toRows)
private def box17503_5_gram718_run8 : Option (Grid 11) := box17503_5_gram718_run8Rows.map Grid.ofRows
private theorem box17503_5_gram718_run8_eq : (box17503_5_gram718_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941215064a950a8519891a492a3504384914251a94153a891a85198a98591a495a354a393814381a371a94191a886a791a4)) = box17503_5_gram718_run8 := by decide +kernel

private def box17503_5_gram718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram718_run8.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941215064a950a8519891a492a3504384914251a94153a891a85198a98591a495a3))).map Grid.toRows)
private def box17503_5_gram718_run16 : Option (Grid 11) := box17503_5_gram718_run16Rows.map Grid.ofRows
private theorem box17503_5_gram718_run16_eq : (box17503_5_gram718_run8.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941215064a950a8519891a492a3504384914251a94153a891a85198a98591a495a3)) = box17503_5_gram718_run16 := by decide +kernel

private def box17503_5_gram718_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram718_run16.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941215064a950a8519891a492a350438491))).map Grid.toRows)
private def box17503_5_gram718_run24 : Option (Grid 11) := box17503_5_gram718_run24Rows.map Grid.ofRows
private theorem box17503_5_gram718_run24_eq : (box17503_5_gram718_run16.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941215064a950a8519891a492a350438491)) = box17503_5_gram718_run24 := by decide +kernel

private def box17503_5_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram718_run24.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941))).map Grid.toRows)
private def box17503_5_gram718_run32 : Option (Grid 11) := box17503_5_gram718_run32Rows.map Grid.ofRows
private theorem box17503_5_gram718_run32_eq : (box17503_5_gram718_run24.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941)) = box17503_5_gram718_run32 := by decide +kernel

private def box17503_5_gram718_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram718_run32.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241324021304296a254325492436480429642539381438186719271648061203210))).map Grid.toRows)
private def box17503_5_gram718_run40 : Option (Grid 11) := box17503_5_gram718_run40Rows.map Grid.ofRows
private theorem box17503_5_gram718_run40_eq : (box17503_5_gram718_run32.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241324021304296a254325492436480429642539381438186719271648061203210)) = box17503_5_gram718_run40 := by decide +kernel

private def box17503_5_gram718_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram718_run40.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241324021304296a2543254924364804296))).map Grid.toRows)
private def box17503_5_gram718_run48 : Option (Grid 11) := box17503_5_gram718_run48Rows.map Grid.ofRows
private theorem box17503_5_gram718_run48_eq : (box17503_5_gram718_run40.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241324021304296a2543254924364804296)) = box17503_5_gram718_run48 := by decide +kernel

private def box17503_5_gram718_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram718_run48.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241))).map Grid.toRows)
private def box17503_5_gram718_run56 : Option (Grid 11) := box17503_5_gram718_run56Rows.map Grid.ofRows
private theorem box17503_5_gram718_run56_eq : (box17503_5_gram718_run48.bind (run row17503Orientation.signs 8 0x321032a8219882a5a28582a3a253a241)) = box17503_5_gram718_run56 := by decide +kernel

private theorem box17503_5_gram718_run : box17503_5_gram710_right.bind (run row17503Orientation.signs 64 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941215064a950a8519891a492a3504384914251a94153a891a85198a98591a495a354a393814381a371a94191a886a791a4718387a184a154a140a1a981a0818031) = box17503_5_gram718_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941215064a950a8519891a492a3504384914251a94153a891a85198a98591a495a354a393814381a371a94191a886a791a4718387a184a154a140a1a981a0818031 box17503_5_gram718_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941215064a950a8519891a492a3504384914251a94153a891a85198a98591a495a354a393814381a371a94191a886a791a4 box17503_5_gram718_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941215064a950a8519891a492a3504384914251a94153a891a85198a98591a495a3 box17503_5_gram718_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941215064a950a8519891a492a350438491 box17503_5_gram718_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941 box17503_5_gram718_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a8219882a5a28582a3a253a241324021304296a254325492436480429642539381438186719271648061203210 box17503_5_gram718_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a8219882a5a28582a3a253a241324021304296a2543254924364804296 box17503_5_gram718_run48_eq (box17503_5_gram718_run56_eq)))))))

def box17503_5_gram718 : Tree 11 := .close 64 0x321032a8219882a5a28582a3a253a241324021304296a25432549243648042964253938143818671927164806120321091a4619454a36052849197814381a941215064a950a8519891a492a3504384914251a94153a891a85198a98591a495a354a393814381a371a94191a886a791a4718387a184a154a140a1a981a0818031
private theorem box17503_5_gram718_checked : box17503_5_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram710_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram718_run (by decide +kernel)

def box17503_5_gram710 : Tree 11 := .split 5 0x51a453a891a891a4a981 1 8 (122614586246532) box17503_5_gram711 box17503_5_gram718
private theorem box17503_5_gram710_checked : box17503_5_gram710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram706_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram710_run box17503_5_gram710_left_eq box17503_5_gram710_right_eq box17503_5_gram711_checked box17503_5_gram718_checked

def box17503_5_gram706 : Tree 11 := .split 1 0xa371 8 10 (-120189499548354) box17503_5_gram707 box17503_5_gram710
theorem box17503_5_gram706_checked : box17503_5_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram664_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram706_run box17503_5_gram706_left_eq box17503_5_gram706_right_eq box17503_5_gram707_checked box17503_5_gram710_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
