module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram664_run : box17503_4_gram622_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram622_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram622_right

private def box17503_4_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram622_right 0 0 8 10 (-119471492268052) false).map Grid.toRows)
private def box17503_4_gram664_left : Option (Grid 11) := box17503_4_gram664_leftRows.map Grid.ofRows
private theorem box17503_4_gram664_left_eq : splitChild? row17503Orientation.signs box17503_4_gram622_right 0 0 8 10 (-119471492268052) false = box17503_4_gram664_left := by decide +kernel

private def box17503_4_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram622_right 0 0 8 10 (-119471492268052) true).map Grid.toRows)
private def box17503_4_gram664_right : Option (Grid 11) := box17503_4_gram664_rightRows.map Grid.ofRows
private theorem box17503_4_gram664_right_eq : splitChild? row17503Orientation.signs box17503_4_gram622_right 0 0 8 10 (-119471492268052) true = box17503_4_gram664_right := by decide +kernel

private def box17503_4_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram664_left.bind (run row17503Orientation.signs 8 0x91a4619464a9a94191a4a94153a891a454a1a371a94191a8a28591a451a4718387a184a1a981))).map Grid.toRows)
private def box17503_4_gram665_run0 : Option (Grid 11) := box17503_4_gram665_run0Rows.map Grid.ofRows
private theorem box17503_4_gram665_run0_eq : (box17503_4_gram664_left.bind (run row17503Orientation.signs 8 0x91a4619464a9a94191a4a94153a891a454a1a371a94191a8a28591a451a4718387a184a1a981)) = box17503_4_gram665_run0 := by decide +kernel

private def box17503_4_gram665_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram665_run0.bind (run row17503Orientation.signs 8 0x91a4619464a9a94191a4a94153a891a454a1a371a941))).map Grid.toRows)
private def box17503_4_gram665_run8 : Option (Grid 11) := box17503_4_gram665_run8Rows.map Grid.ofRows
private theorem box17503_4_gram665_run8_eq : (box17503_4_gram665_run0.bind (run row17503Orientation.signs 8 0x91a4619464a9a94191a4a94153a891a454a1a371a941)) = box17503_4_gram665_run8 := by decide +kernel

private def box17503_4_gram665_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram665_run8.bind (run row17503Orientation.signs 3 0x91a4619464a9))).map Grid.toRows)
private def box17503_4_gram665_run16 : Option (Grid 11) := box17503_4_gram665_run16Rows.map Grid.ofRows
private theorem box17503_4_gram665_run16_eq : (box17503_4_gram665_run8.bind (run row17503Orientation.signs 3 0x91a4619464a9)) = box17503_4_gram665_run16 := by decide +kernel

private theorem box17503_4_gram665_run : box17503_4_gram664_left.bind (run row17503Orientation.signs 19 0x91a4619464a9a94191a4a94153a891a454a1a371a94191a8a28591a451a4718387a184a1a981) = box17503_4_gram665_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x91a4619464a9a94191a4a94153a891a454a1a371a94191a8a28591a451a4718387a184a1a981 box17503_4_gram665_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x91a4619464a9a94191a4a94153a891a454a1a371a941 box17503_4_gram665_run8_eq (box17503_4_gram665_run16_eq))

private def box17503_4_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram665_run16 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram665_left : Option (Grid 11) := box17503_4_gram665_leftRows.map Grid.ofRows
private theorem box17503_4_gram665_left_eq : splitChild? row17503Orientation.signs box17503_4_gram665_run16 0 0 1 8 (121934801418028) false = box17503_4_gram665_left := by decide +kernel

private def box17503_4_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram665_run16 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram665_right : Option (Grid 11) := box17503_4_gram665_rightRows.map Grid.ofRows
private theorem box17503_4_gram665_right_eq : splitChild? row17503Orientation.signs box17503_4_gram665_run16 0 0 1 8 (121934801418028) true = box17503_4_gram665_right := by decide +kernel

private def box17503_4_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram665_left.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a25342533240429643814081927172514251648075a8519895a354a392a384a18491978193814381408186718031))).map Grid.toRows)
private def box17503_4_gram666_run0 : Option (Grid 11) := box17503_4_gram666_run0Rows.map Grid.ofRows
private theorem box17503_4_gram666_run0_eq : (box17503_4_gram665_left.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a25342533240429643814081927172514251648075a8519895a354a392a384a18491978193814381408186718031)) = box17503_4_gram666_run0 := by decide +kernel

private def box17503_4_gram666_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram666_run0.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a25342533240429643814081927172514251648075a8519895a354a392a3))).map Grid.toRows)
private def box17503_4_gram666_run8 : Option (Grid 11) := box17503_4_gram666_run8Rows.map Grid.ofRows
private theorem box17503_4_gram666_run8_eq : (box17503_4_gram666_run0.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a25342533240429643814081927172514251648075a8519895a354a392a3)) = box17503_4_gram666_run8 := by decide +kernel

private def box17503_4_gram666_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram666_run8.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a253425332404296438140819271))).map Grid.toRows)
private def box17503_4_gram666_run16 : Option (Grid 11) := box17503_4_gram666_run16Rows.map Grid.ofRows
private theorem box17503_4_gram666_run16_eq : (box17503_4_gram666_run8.bind (run row17503Orientation.signs 8 0x312032a9a28521a482a3a253425332404296438140819271)) = box17503_4_gram666_run16 := by decide +kernel

private def box17503_4_gram666_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram666_run16.bind (run row17503Orientation.signs 4 0x312032a9a28521a4))).map Grid.toRows)
private def box17503_4_gram666_run24 : Option (Grid 11) := box17503_4_gram666_run24Rows.map Grid.ofRows
private theorem box17503_4_gram666_run24_eq : (box17503_4_gram666_run16.bind (run row17503Orientation.signs 4 0x312032a9a28521a4)) = box17503_4_gram666_run24 := by decide +kernel

private theorem box17503_4_gram666_run : box17503_4_gram665_left.bind (run row17503Orientation.signs 28 0x312032a9a28521a482a3a25342533240429643814081927172514251648075a8519895a354a392a384a18491978193814381408186718031) = box17503_4_gram666_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x312032a9a28521a482a3a25342533240429643814081927172514251648075a8519895a354a392a384a18491978193814381408186718031 box17503_4_gram666_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a9a28521a482a3a25342533240429643814081927172514251648075a8519895a354a392a3 box17503_4_gram666_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a9a28521a482a3a253425332404296438140819271 box17503_4_gram666_run16_eq (box17503_4_gram666_run24_eq)))

def box17503_4_gram666 : Tree 11 := .close 28 0x312032a9a28521a482a3a25342533240429643814081927172514251648075a8519895a354a392a384a18491978193814381408186718031
private theorem box17503_4_gram666_checked : box17503_4_gram666.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram665_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram666_run (by decide +kernel)

private def box17503_4_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram665_right.bind (run row17503Orientation.signs 3 0x91a891a4a981))).map Grid.toRows)
private def box17503_4_gram667_run0 : Option (Grid 11) := box17503_4_gram667_run0Rows.map Grid.ofRows
private theorem box17503_4_gram667_run0_eq : (box17503_4_gram665_right.bind (run row17503Orientation.signs 3 0x91a891a4a981)) = box17503_4_gram667_run0 := by decide +kernel

private theorem box17503_4_gram667_run : box17503_4_gram665_right.bind (run row17503Orientation.signs 3 0x91a891a4a981) = box17503_4_gram667_run0 :=
  box17503_4_gram667_run0_eq

def box17503_4_gram667 : Tree 11 := .close 3 0x91a891a4a981
private theorem box17503_4_gram667_checked : box17503_4_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram665_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram667_run (by decide +kernel)

def box17503_4_gram665 : Tree 11 := .split 19 0x91a4619464a9a94191a4a94153a891a454a1a371a94191a8a28591a451a4718387a184a1a981 1 8 (121934801418028) box17503_4_gram666 box17503_4_gram667
private theorem box17503_4_gram665_checked : box17503_4_gram665.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram664_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram665_run box17503_4_gram665_left_eq box17503_4_gram665_right_eq box17503_4_gram666_checked box17503_4_gram667_checked

private theorem box17503_4_gram668_run : box17503_4_gram664_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram664_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram664_right

private def box17503_4_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram664_right 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram668_left : Option (Grid 11) := box17503_4_gram668_leftRows.map Grid.ofRows
private theorem box17503_4_gram668_left_eq : splitChild? row17503Orientation.signs box17503_4_gram664_right 0 0 1 8 (121934801418028) false = box17503_4_gram668_left := by decide +kernel

private def box17503_4_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram664_right 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram668_right : Option (Grid 11) := box17503_4_gram668_rightRows.map Grid.ofRows
private theorem box17503_4_gram668_right_eq : splitChild? row17503Orientation.signs box17503_4_gram664_right 0 0 1 8 (121934801418028) true = box17503_4_gram668_right := by decide +kernel

private def box17503_4_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram668_left.bind (run row17503Orientation.signs 4 0x51a451a891a48031))).map Grid.toRows)
private def box17503_4_gram669_run0 : Option (Grid 11) := box17503_4_gram669_run0Rows.map Grid.ofRows
private theorem box17503_4_gram669_run0_eq : (box17503_4_gram668_left.bind (run row17503Orientation.signs 4 0x51a451a891a48031)) = box17503_4_gram669_run0 := by decide +kernel

private theorem box17503_4_gram669_run : box17503_4_gram668_left.bind (run row17503Orientation.signs 4 0x51a451a891a48031) = box17503_4_gram669_run0 :=
  box17503_4_gram669_run0_eq

private def box17503_4_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram669_run0 0 0 1 10 (183551131428281) false).map Grid.toRows)
private def box17503_4_gram669_left : Option (Grid 11) := box17503_4_gram669_leftRows.map Grid.ofRows
private theorem box17503_4_gram669_left_eq : splitChild? row17503Orientation.signs box17503_4_gram669_run0 0 0 1 10 (183551131428281) false = box17503_4_gram669_left := by decide +kernel

private def box17503_4_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram669_run0 0 0 1 10 (183551131428281) true).map Grid.toRows)
private def box17503_4_gram669_right : Option (Grid 11) := box17503_4_gram669_rightRows.map Grid.ofRows
private theorem box17503_4_gram669_right_eq : splitChild? row17503Orientation.signs box17503_4_gram669_run0 0 0 1 10 (183551131428281) true = box17503_4_gram669_right := by decide +kernel

private def box17503_4_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram669_left.bind (run row17503Orientation.signs 8 0x91a4504354a1a9814381408153a891a484a1a981a371))).map Grid.toRows)
private def box17503_4_gram670_run0 : Option (Grid 11) := box17503_4_gram670_run0Rows.map Grid.ofRows
private theorem box17503_4_gram670_run0_eq : (box17503_4_gram669_left.bind (run row17503Orientation.signs 8 0x91a4504354a1a9814381408153a891a484a1a981a371)) = box17503_4_gram670_run0 := by decide +kernel

private def box17503_4_gram670_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram670_run0.bind (run row17503Orientation.signs 3 0x91a4504354a1))).map Grid.toRows)
private def box17503_4_gram670_run8 : Option (Grid 11) := box17503_4_gram670_run8Rows.map Grid.ofRows
private theorem box17503_4_gram670_run8_eq : (box17503_4_gram670_run0.bind (run row17503Orientation.signs 3 0x91a4504354a1)) = box17503_4_gram670_run8 := by decide +kernel

private theorem box17503_4_gram670_run : box17503_4_gram669_left.bind (run row17503Orientation.signs 11 0x91a4504354a1a9814381408153a891a484a1a981a371) = box17503_4_gram670_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a4504354a1a9814381408153a891a484a1a981a371 box17503_4_gram670_run0_eq (box17503_4_gram670_run8_eq)

private def box17503_4_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram670_run8 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram670_left : Option (Grid 11) := box17503_4_gram670_leftRows.map Grid.ofRows
private theorem box17503_4_gram670_left_eq : splitChild? row17503Orientation.signs box17503_4_gram670_run8 0 0 8 10 (-106655564436006) false = box17503_4_gram670_left := by decide +kernel

private def box17503_4_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram670_run8 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram670_right : Option (Grid 11) := box17503_4_gram670_rightRows.map Grid.ofRows
private theorem box17503_4_gram670_right_eq : splitChild? row17503Orientation.signs box17503_4_gram670_run8 0 0 8 10 (-106655564436006) true = box17503_4_gram670_right := by decide +kernel

private def box17503_4_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram670_left.bind (run row17503Orientation.signs 8 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a893a891a8a98591a49381a94195a891a8a98591a495439381a94153a891a8a98591a495a354a393814381a371a94153a891a851a891a4718387a184a1a981a381))).map Grid.toRows)
private def box17503_4_gram671_run0 : Option (Grid 11) := box17503_4_gram671_run0Rows.map Grid.ofRows
private theorem box17503_4_gram671_run0_eq : (box17503_4_gram670_left.bind (run row17503Orientation.signs 8 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a893a891a8a98591a49381a94195a891a8a98591a495439381a94153a891a8a98591a495a354a393814381a371a94153a891a851a891a4718387a184a1a981a381)) = box17503_4_gram671_run0 := by decide +kernel

private def box17503_4_gram671_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram671_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a893a891a8a98591a49381a94195a891a8a98591a495439381a94153a891a8a98591a495a354a393814381a371a94153a8))).map Grid.toRows)
private def box17503_4_gram671_run8 : Option (Grid 11) := box17503_4_gram671_run8Rows.map Grid.ofRows
private theorem box17503_4_gram671_run8_eq : (box17503_4_gram671_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a893a891a8a98591a49381a94195a891a8a98591a495439381a94153a891a8a98591a495a354a393814381a371a94153a8)) = box17503_4_gram671_run8 := by decide +kernel

private def box17503_4_gram671_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram671_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a893a891a8a98591a49381a94195a891a8a98591a495439381a94153a891a8a985))).map Grid.toRows)
private def box17503_4_gram671_run16 : Option (Grid 11) := box17503_4_gram671_run16Rows.map Grid.ofRows
private theorem box17503_4_gram671_run16_eq : (box17503_4_gram671_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a893a891a8a98591a49381a94195a891a8a98591a495439381a94153a891a8a985)) = box17503_4_gram671_run16 := by decide +kernel

private def box17503_4_gram671_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram671_run16.bind (run row17503Orientation.signs 8 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a893a891a8a98591a49381a94195a891a8))).map Grid.toRows)
private def box17503_4_gram671_run24 : Option (Grid 11) := box17503_4_gram671_run24Rows.map Grid.ofRows
private theorem box17503_4_gram671_run24_eq : (box17503_4_gram671_run16.bind (run row17503Orientation.signs 8 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a893a891a8a98591a49381a94195a891a8)) = box17503_4_gram671_run24 := by decide +kernel

private def box17503_4_gram671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram671_run24.bind (run row17503Orientation.signs 8 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a8))).map Grid.toRows)
private def box17503_4_gram671_run32 : Option (Grid 11) := box17503_4_gram671_run32Rows.map Grid.ofRows
private theorem box17503_4_gram671_run32_eq : (box17503_4_gram671_run24.bind (run row17503Orientation.signs 8 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a8)) = box17503_4_gram671_run32 := by decide +kernel

private def box17503_4_gram671_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram671_run32.bind (run row17503Orientation.signs 8 0x905292a1a251a9419031213095a893a851985098329591a4))).map Grid.toRows)
private def box17503_4_gram671_run40 : Option (Grid 11) := box17503_4_gram671_run40Rows.map Grid.ofRows
private theorem box17503_4_gram671_run40_eq : (box17503_4_gram671_run32.bind (run row17503Orientation.signs 8 0x905292a1a251a9419031213095a893a851985098329591a4)) = box17503_4_gram671_run40 := by decide +kernel

private def box17503_4_gram671_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram671_run40.bind (run row17503Orientation.signs 4 0x905292a1a251a941))).map Grid.toRows)
private def box17503_4_gram671_run48 : Option (Grid 11) := box17503_4_gram671_run48Rows.map Grid.ofRows
private theorem box17503_4_gram671_run48_eq : (box17503_4_gram671_run40.bind (run row17503Orientation.signs 4 0x905292a1a251a941)) = box17503_4_gram671_run48 := by decide +kernel

private theorem box17503_4_gram671_run : box17503_4_gram670_left.bind (run row17503Orientation.signs 52 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a893a891a8a98591a49381a94195a891a8a98591a495439381a94153a891a8a98591a495a354a393814381a371a94153a891a851a891a4718387a184a1a981a381) = box17503_4_gram671_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a893a891a8a98591a49381a94195a891a8a98591a495439381a94153a891a8a98591a495a354a393814381a371a94153a891a851a891a4718387a184a1a981a381 box17503_4_gram671_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a893a891a8a98591a49381a94195a891a8a98591a495439381a94153a891a8a98591a495a354a393814381a371a94153a8 box17503_4_gram671_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a893a891a8a98591a49381a94195a891a8a98591a495439381a94153a891a8a985 box17503_4_gram671_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a893a891a8a98591a49381a94195a891a8 box17503_4_gram671_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a8 box17503_4_gram671_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a1a251a9419031213095a893a851985098329591a4 box17503_4_gram671_run40_eq (box17503_4_gram671_run48_eq))))))

def box17503_4_gram671 : Tree 11 := .close 52 0x905292a1a251a9419031213095a893a851985098329591a495a39052a391a98193819231903195a893a891a8a98591a49381a94195a891a8a98591a495439381a94153a891a8a98591a495a354a393814381a371a94153a891a851a891a4718387a184a1a981a381
private theorem box17503_4_gram671_checked : box17503_4_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram670_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram671_run (by decide +kernel)

private def box17503_4_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram670_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_4_gram672_run0 : Option (Grid 11) := box17503_4_gram672_run0Rows.map Grid.ofRows
private theorem box17503_4_gram672_run0_eq : (box17503_4_gram670_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_4_gram672_run0 := by decide +kernel

private theorem box17503_4_gram672_run : box17503_4_gram670_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_4_gram672_run0 :=
  box17503_4_gram672_run0_eq

private def box17503_4_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram672_run0 0 0 1 8 (109529425110978) false).map Grid.toRows)
private def box17503_4_gram672_left : Option (Grid 11) := box17503_4_gram672_leftRows.map Grid.ofRows
private theorem box17503_4_gram672_left_eq : splitChild? row17503Orientation.signs box17503_4_gram672_run0 0 0 1 8 (109529425110978) false = box17503_4_gram672_left := by decide +kernel

private def box17503_4_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram672_run0 0 0 1 8 (109529425110978) true).map Grid.toRows)
private def box17503_4_gram672_right : Option (Grid 11) := box17503_4_gram672_rightRows.map Grid.ofRows
private theorem box17503_4_gram672_right_eq : splitChild? row17503Orientation.signs box17503_4_gram672_run0 0 0 1 8 (109529425110978) true = box17503_4_gram672_right := by decide +kernel

private def box17503_4_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram672_left.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a482a0a250215095a851a850a85198a98595a3a943a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram673_run0 : Option (Grid 11) := box17503_4_gram673_run0Rows.map Grid.ofRows
private theorem box17503_4_gram673_run0_eq : (box17503_4_gram672_left.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a482a0a250215095a851a850a85198a98595a3a943a38193814381a0818031)) = box17503_4_gram673_run0 := by decide +kernel

private def box17503_4_gram673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram673_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a482a0a250215095a851a850a85198))).map Grid.toRows)
private def box17503_4_gram673_run8 : Option (Grid 11) := box17503_4_gram673_run8Rows.map Grid.ofRows
private theorem box17503_4_gram673_run8_eq : (box17503_4_gram673_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a482a0a250215095a851a850a85198)) = box17503_4_gram673_run8 := by decide +kernel

private def box17503_4_gram673_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram673_run8.bind (run row17503Orientation.signs 5 0x321032a92198a2859285))).map Grid.toRows)
private def box17503_4_gram673_run16 : Option (Grid 11) := box17503_4_gram673_run16Rows.map Grid.ofRows
private theorem box17503_4_gram673_run16_eq : (box17503_4_gram673_run8.bind (run row17503Orientation.signs 5 0x321032a92198a2859285)) = box17503_4_gram673_run16 := by decide +kernel

private theorem box17503_4_gram673_run : box17503_4_gram672_left.bind (run row17503Orientation.signs 21 0x321032a92198a285928591a482a0a250215095a851a850a85198a98595a3a943a38193814381a0818031) = box17503_4_gram673_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321032a92198a285928591a482a0a250215095a851a850a85198a98595a3a943a38193814381a0818031 box17503_4_gram673_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a92198a285928591a482a0a250215095a851a850a85198 box17503_4_gram673_run8_eq (box17503_4_gram673_run16_eq))

def box17503_4_gram673 : Tree 11 := .close 21 0x321032a92198a285928591a482a0a250215095a851a850a85198a98595a3a943a38193814381a0818031
private theorem box17503_4_gram673_checked : box17503_4_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram672_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram673_run (by decide +kernel)

private def box17503_4_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram672_right.bind (run row17503Orientation.signs 8 0x321032a921a991a4a253a94393814381a25053a891a850a8a98591a495a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram674_run0 : Option (Grid 11) := box17503_4_gram674_run0Rows.map Grid.ofRows
private theorem box17503_4_gram674_run0_eq : (box17503_4_gram672_right.bind (run row17503Orientation.signs 8 0x321032a921a991a4a253a94393814381a25053a891a850a8a98591a495a3a94384a1a38193814381a0818031)) = box17503_4_gram674_run0 := by decide +kernel

private def box17503_4_gram674_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram674_run0.bind (run row17503Orientation.signs 8 0x321032a921a991a4a253a94393814381a25053a891a850a8a98591a4))).map Grid.toRows)
private def box17503_4_gram674_run8 : Option (Grid 11) := box17503_4_gram674_run8Rows.map Grid.ofRows
private theorem box17503_4_gram674_run8_eq : (box17503_4_gram674_run0.bind (run row17503Orientation.signs 8 0x321032a921a991a4a253a94393814381a25053a891a850a8a98591a4)) = box17503_4_gram674_run8 := by decide +kernel

private def box17503_4_gram674_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram674_run8.bind (run row17503Orientation.signs 6 0x321032a921a991a4a253a943))).map Grid.toRows)
private def box17503_4_gram674_run16 : Option (Grid 11) := box17503_4_gram674_run16Rows.map Grid.ofRows
private theorem box17503_4_gram674_run16_eq : (box17503_4_gram674_run8.bind (run row17503Orientation.signs 6 0x321032a921a991a4a253a943)) = box17503_4_gram674_run16 := by decide +kernel

private theorem box17503_4_gram674_run : box17503_4_gram672_right.bind (run row17503Orientation.signs 22 0x321032a921a991a4a253a94393814381a25053a891a850a8a98591a495a3a94384a1a38193814381a0818031) = box17503_4_gram674_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a991a4a253a94393814381a25053a891a850a8a98591a495a3a94384a1a38193814381a0818031 box17503_4_gram674_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a991a4a253a94393814381a25053a891a850a8a98591a4 box17503_4_gram674_run8_eq (box17503_4_gram674_run16_eq))

def box17503_4_gram674 : Tree 11 := .close 22 0x321032a921a991a4a253a94393814381a25053a891a850a8a98591a495a3a94384a1a38193814381a0818031
private theorem box17503_4_gram674_checked : box17503_4_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram672_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram674_run (by decide +kernel)

def box17503_4_gram672 : Tree 11 := .split 1 0x91a8 1 8 (109529425110978) box17503_4_gram673 box17503_4_gram674
private theorem box17503_4_gram672_checked : box17503_4_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram670_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram672_run box17503_4_gram672_left_eq box17503_4_gram672_right_eq box17503_4_gram673_checked box17503_4_gram674_checked

def box17503_4_gram670 : Tree 11 := .split 11 0x91a4504354a1a9814381408153a891a484a1a981a371 8 10 (-106655564436006) box17503_4_gram671 box17503_4_gram672
private theorem box17503_4_gram670_checked : box17503_4_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram669_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram670_run box17503_4_gram670_left_eq box17503_4_gram670_right_eq box17503_4_gram671_checked box17503_4_gram672_checked

private def box17503_4_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram669_right.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a495a3a943938142516480a98591a451a495a354a3a9436052978193814381a37153a891a850a886a791a450a4718387a184a154a140a1a981a381a081a031))).map Grid.toRows)
private def box17503_4_gram675_run0 : Option (Grid 11) := box17503_4_gram675_run0Rows.map Grid.ofRows
private theorem box17503_4_gram675_run0_eq : (box17503_4_gram669_right.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a495a3a943938142516480a98591a451a495a354a3a9436052978193814381a37153a891a850a886a791a450a4718387a184a154a140a1a981a381a081a031)) = box17503_4_gram675_run0 := by decide +kernel

private def box17503_4_gram675_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram675_run0.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a495a3a943938142516480a98591a451a495a354a3a9436052978193814381a37153a891a850a886a791a450a47183))).map Grid.toRows)
private def box17503_4_gram675_run8 : Option (Grid 11) := box17503_4_gram675_run8Rows.map Grid.ofRows
private theorem box17503_4_gram675_run8_eq : (box17503_4_gram675_run0.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a495a3a943938142516480a98591a451a495a354a3a9436052978193814381a37153a891a850a886a791a450a47183)) = box17503_4_gram675_run8 := by decide +kernel

private def box17503_4_gram675_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram675_run8.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a495a3a943938142516480a98591a451a495a354a3a9436052978193814381))).map Grid.toRows)
private def box17503_4_gram675_run16 : Option (Grid 11) := box17503_4_gram675_run16Rows.map Grid.ofRows
private theorem box17503_4_gram675_run16_eq : (box17503_4_gram675_run8.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a495a3a943938142516480a98591a451a495a354a3a9436052978193814381)) = box17503_4_gram675_run16 := by decide +kernel

private def box17503_4_gram675_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram675_run16.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a495a3a943938142516480a98591a4))).map Grid.toRows)
private def box17503_4_gram675_run24 : Option (Grid 11) := box17503_4_gram675_run24Rows.map Grid.ofRows
private theorem box17503_4_gram675_run24_eq : (box17503_4_gram675_run16.bind (run row17503Orientation.signs 8 0x50424296927192312150519891a495a3a943938142516480a98591a4)) = box17503_4_gram675_run24 := by decide +kernel

private def box17503_4_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram675_run24.bind (run row17503Orientation.signs 6 0x504242969271923121505198))).map Grid.toRows)
private def box17503_4_gram675_run32 : Option (Grid 11) := box17503_4_gram675_run32Rows.map Grid.ofRows
private theorem box17503_4_gram675_run32_eq : (box17503_4_gram675_run24.bind (run row17503Orientation.signs 6 0x504242969271923121505198)) = box17503_4_gram675_run32 := by decide +kernel

private theorem box17503_4_gram675_run : box17503_4_gram669_right.bind (run row17503Orientation.signs 38 0x50424296927192312150519891a495a3a943938142516480a98591a451a495a354a3a9436052978193814381a37153a891a850a886a791a450a4718387a184a154a140a1a981a381a081a031) = box17503_4_gram675_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x50424296927192312150519891a495a3a943938142516480a98591a451a495a354a3a9436052978193814381a37153a891a850a886a791a450a4718387a184a154a140a1a981a381a081a031 box17503_4_gram675_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x50424296927192312150519891a495a3a943938142516480a98591a451a495a354a3a9436052978193814381a37153a891a850a886a791a450a47183 box17503_4_gram675_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x50424296927192312150519891a495a3a943938142516480a98591a451a495a354a3a9436052978193814381 box17503_4_gram675_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x50424296927192312150519891a495a3a943938142516480a98591a4 box17503_4_gram675_run24_eq (box17503_4_gram675_run32_eq))))

def box17503_4_gram675 : Tree 11 := .close 38 0x50424296927192312150519891a495a3a943938142516480a98591a451a495a354a3a9436052978193814381a37153a891a850a886a791a450a4718387a184a154a140a1a981a381a081a031
private theorem box17503_4_gram675_checked : box17503_4_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram669_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram675_run (by decide +kernel)

def box17503_4_gram669 : Tree 11 := .split 4 0x51a451a891a48031 1 10 (183551131428281) box17503_4_gram670 box17503_4_gram675
private theorem box17503_4_gram669_checked : box17503_4_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram668_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram669_run box17503_4_gram669_left_eq box17503_4_gram669_right_eq box17503_4_gram670_checked box17503_4_gram675_checked

private def box17503_4_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram668_right.bind (run row17503Orientation.signs 8 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a941923195a850a8619891a4a941503153a891a85198a98591a495a3978193819081a371a9419031703153a891a886a791a4718387a184a140a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram676_run0 : Option (Grid 11) := box17503_4_gram676_run0Rows.map Grid.ofRows
private theorem box17503_4_gram676_run0_eq : (box17503_4_gram668_right.bind (run row17503Orientation.signs 8 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a941923195a850a8619891a4a941503153a891a85198a98591a495a3978193819081a371a9419031703153a891a886a791a4718387a184a140a1a981a3819381a0818031)) = box17503_4_gram676_run0 := by decide +kernel

private def box17503_4_gram676_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram676_run0.bind (run row17503Orientation.signs 8 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a941923195a850a8619891a4a941503153a891a85198a98591a495a3978193819081a371a9419031703153a891a886a791a47183))).map Grid.toRows)
private def box17503_4_gram676_run8 : Option (Grid 11) := box17503_4_gram676_run8Rows.map Grid.ofRows
private theorem box17503_4_gram676_run8_eq : (box17503_4_gram676_run0.bind (run row17503Orientation.signs 8 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a941923195a850a8619891a4a941503153a891a85198a98591a495a3978193819081a371a9419031703153a891a886a791a47183)) = box17503_4_gram676_run8 := by decide +kernel

private def box17503_4_gram676_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram676_run8.bind (run row17503Orientation.signs 8 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a941923195a850a8619891a4a941503153a891a85198a98591a495a3978193819081a371))).map Grid.toRows)
private def box17503_4_gram676_run16 : Option (Grid 11) := box17503_4_gram676_run16Rows.map Grid.ofRows
private theorem box17503_4_gram676_run16_eq : (box17503_4_gram676_run8.bind (run row17503Orientation.signs 8 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a941923195a850a8619891a4a941503153a891a85198a98591a495a3978193819081a371)) = box17503_4_gram676_run16 := by decide +kernel

private def box17503_4_gram676_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram676_run16.bind (run row17503Orientation.signs 8 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a941923195a850a8619891a4a941503153a891a8))).map Grid.toRows)
private def box17503_4_gram676_run24 : Option (Grid 11) := box17503_4_gram676_run24Rows.map Grid.ofRows
private theorem box17503_4_gram676_run24_eq : (box17503_4_gram676_run16.bind (run row17503Orientation.signs 8 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a941923195a850a8619891a4a941503153a891a8)) = box17503_4_gram676_run24 := by decide +kernel

private def box17503_4_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram676_run24.bind (run row17503Orientation.signs 8 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a9419231))).map Grid.toRows)
private def box17503_4_gram676_run32 : Option (Grid 11) := box17503_4_gram676_run32Rows.map Grid.ofRows
private theorem box17503_4_gram676_run32_eq : (box17503_4_gram676_run24.bind (run row17503Orientation.signs 8 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a9419231)) = box17503_4_gram676_run32 := by decide +kernel

private def box17503_4_gram676_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram676_run32.bind (run row17503Orientation.signs 8 0x90766094409360929052605293814381408192319031648021305098329591a495a3))).map Grid.toRows)
private def box17503_4_gram676_run40 : Option (Grid 11) := box17503_4_gram676_run40Rows.map Grid.ofRows
private theorem box17503_4_gram676_run40_eq : (box17503_4_gram676_run32.bind (run row17503Orientation.signs 8 0x90766094409360929052605293814381408192319031648021305098329591a495a3)) = box17503_4_gram676_run40 := by decide +kernel

private def box17503_4_gram676_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram676_run40.bind (run row17503Orientation.signs 8 0x907660944093609290526052938143814081))).map Grid.toRows)
private def box17503_4_gram676_run48 : Option (Grid 11) := box17503_4_gram676_run48Rows.map Grid.ofRows
private theorem box17503_4_gram676_run48_eq : (box17503_4_gram676_run40.bind (run row17503Orientation.signs 8 0x907660944093609290526052938143814081)) = box17503_4_gram676_run48 := by decide +kernel

private def box17503_4_gram676_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram676_run48.bind (run row17503Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17503_4_gram676_run56 : Option (Grid 11) := box17503_4_gram676_run56Rows.map Grid.ofRows
private theorem box17503_4_gram676_run56_eq : (box17503_4_gram676_run48.bind (run row17503Orientation.signs 1 0x9076)) = box17503_4_gram676_run56 := by decide +kernel

private theorem box17503_4_gram676_run : box17503_4_gram668_right.bind (run row17503Orientation.signs 57 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a941923195a850a8619891a4a941503153a891a85198a98591a495a3978193819081a371a9419031703153a891a886a791a4718387a184a140a1a981a3819381a0818031) = box17503_4_gram676_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a941923195a850a8619891a4a941503153a891a85198a98591a495a3978193819081a371a9419031703153a891a886a791a4718387a184a140a1a981a3819381a0818031 box17503_4_gram676_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a941923195a850a8619891a4a941503153a891a85198a98591a495a3978193819081a371a9419031703153a891a886a791a47183 box17503_4_gram676_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a941923195a850a8619891a4a941503153a891a85198a98591a495a3978193819081a371 box17503_4_gram676_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a941923195a850a8619891a4a941503153a891a8 box17503_4_gram676_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a9419231 box17503_4_gram676_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x90766094409360929052605293814381408192319031648021305098329591a495a3 box17503_4_gram676_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x907660944093609290526052938143814081 box17503_4_gram676_run48_eq (box17503_4_gram676_run56_eq)))))))

def box17503_4_gram676 : Tree 11 := .close 57 0x90766094409360929052605293814381408192319031648021305098329591a495a3905260528491938186719271a941923195a850a8619891a4a941503153a891a85198a98591a495a3978193819081a371a9419031703153a891a886a791a4718387a184a140a1a981a3819381a0818031
private theorem box17503_4_gram676_checked : box17503_4_gram676.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram668_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram676_run (by decide +kernel)

def box17503_4_gram668 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram669 box17503_4_gram676
private theorem box17503_4_gram668_checked : box17503_4_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram664_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram668_run box17503_4_gram668_left_eq box17503_4_gram668_right_eq box17503_4_gram669_checked box17503_4_gram676_checked

def box17503_4_gram664 : Tree 11 := .split 0 0x0 8 10 (-119471492268052) box17503_4_gram665 box17503_4_gram668
theorem box17503_4_gram664_checked : box17503_4_gram664.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram622_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram664_run box17503_4_gram664_left_eq box17503_4_gram664_right_eq box17503_4_gram665_checked box17503_4_gram668_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
