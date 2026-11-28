module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1113_right.bind (run row17503Orientation.signs 2 0x51a491a8))).map Grid.toRows)
private def box17503_12_gram1123_run0 : Option (Grid 11) := box17503_12_gram1123_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1123_run0_eq : (box17503_12_gram1113_right.bind (run row17503Orientation.signs 2 0x51a491a8)) = box17503_12_gram1123_run0 := by decide +kernel

private theorem box17503_12_gram1123_run : box17503_12_gram1113_right.bind (run row17503Orientation.signs 2 0x51a491a8) = box17503_12_gram1123_run0 :=
  box17503_12_gram1123_run0_eq

private def box17503_12_gram1123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1123_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1123_left : Option (Grid 11) := box17503_12_gram1123_leftRows.map Grid.ofRows
private theorem box17503_12_gram1123_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1123_run0 0 0 1 8 (127412003606019) false = box17503_12_gram1123_left := by decide +kernel

private def box17503_12_gram1123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1123_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1123_right : Option (Grid 11) := box17503_12_gram1123_rightRows.map Grid.ofRows
private theorem box17503_12_gram1123_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1123_run0 0 0 1 8 (127412003606019) true = box17503_12_gram1123_right := by decide +kernel

private def box17503_12_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1123_left.bind (run row17503Orientation.signs 5 0x903191a4a98193818031))).map Grid.toRows)
private def box17503_12_gram1124_run0 : Option (Grid 11) := box17503_12_gram1124_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1124_run0_eq : (box17503_12_gram1123_left.bind (run row17503Orientation.signs 5 0x903191a4a98193818031)) = box17503_12_gram1124_run0 := by decide +kernel

private theorem box17503_12_gram1124_run : box17503_12_gram1123_left.bind (run row17503Orientation.signs 5 0x903191a4a98193818031) = box17503_12_gram1124_run0 :=
  box17503_12_gram1124_run0_eq

private def box17503_12_gram1124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1124_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram1124_left : Option (Grid 11) := box17503_12_gram1124_leftRows.map Grid.ofRows
private theorem box17503_12_gram1124_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1124_run0 0 0 1 10 (162524551325042) false = box17503_12_gram1124_left := by decide +kernel

private def box17503_12_gram1124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1124_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram1124_right : Option (Grid 11) := box17503_12_gram1124_rightRows.map Grid.ofRows
private theorem box17503_12_gram1124_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1124_run0 0 0 1 10 (162524551325042) true = box17503_12_gram1124_right := by decide +kernel

private def box17503_12_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1124_left.bind (run row17503Orientation.signs 8 0x504354a14381408153a851a884a1a371a031))).map Grid.toRows)
private def box17503_12_gram1125_run0 : Option (Grid 11) := box17503_12_gram1125_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1125_run0_eq : (box17503_12_gram1124_left.bind (run row17503Orientation.signs 8 0x504354a14381408153a851a884a1a371a031)) = box17503_12_gram1125_run0 := by decide +kernel

private def box17503_12_gram1125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1125_run0.bind (run row17503Orientation.signs 1 0x5043))).map Grid.toRows)
private def box17503_12_gram1125_run8 : Option (Grid 11) := box17503_12_gram1125_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1125_run8_eq : (box17503_12_gram1125_run0.bind (run row17503Orientation.signs 1 0x5043)) = box17503_12_gram1125_run8 := by decide +kernel

private theorem box17503_12_gram1125_run : box17503_12_gram1124_left.bind (run row17503Orientation.signs 9 0x504354a14381408153a851a884a1a371a031) = box17503_12_gram1125_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x504354a14381408153a851a884a1a371a031 box17503_12_gram1125_run0_eq (box17503_12_gram1125_run8_eq)

private def box17503_12_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1125_run8 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram1125_left : Option (Grid 11) := box17503_12_gram1125_leftRows.map Grid.ofRows
private theorem box17503_12_gram1125_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1125_run8 0 0 8 10 (-112815980040714) false = box17503_12_gram1125_left := by decide +kernel

private def box17503_12_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1125_run8 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram1125_right : Option (Grid 11) := box17503_12_gram1125_rightRows.map Grid.ofRows
private theorem box17503_12_gram1125_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1125_run8 0 0 8 10 (-112815980040714) true = box17503_12_gram1125_right := by decide +kernel

private theorem box17503_12_gram1126_run : box17503_12_gram1125_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1125_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1125_left

private def box17503_12_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1125_left 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1126_left : Option (Grid 11) := box17503_12_gram1126_leftRows.map Grid.ofRows
private theorem box17503_12_gram1126_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1125_left 0 0 1 8 (115346340908974) false = box17503_12_gram1126_left := by decide +kernel

private def box17503_12_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1125_left 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1126_right : Option (Grid 11) := box17503_12_gram1126_rightRows.map Grid.ofRows
private theorem box17503_12_gram1126_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1125_left 0 0 1 8 (115346340908974) true = box17503_12_gram1126_right := by decide +kernel

private def box17503_12_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1126_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a190819180a920a285905292a182a021a0a28591a482a0a9809580a25050a8a08190818031))).map Grid.toRows)
private def box17503_12_gram1127_run0 : Option (Grid 11) := box17503_12_gram1127_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1127_run0_eq : (box17503_12_gram1126_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a190819180a920a285905292a182a021a0a28591a482a0a9809580a25050a8a08190818031)) = box17503_12_gram1127_run0 := by decide +kernel

private def box17503_12_gram1127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1127_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a190819180a920a285905292a182a021a0a28591a4))).map Grid.toRows)
private def box17503_12_gram1127_run8 : Option (Grid 11) := box17503_12_gram1127_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1127_run8_eq : (box17503_12_gram1127_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a190819180a920a285905292a182a021a0a28591a4)) = box17503_12_gram1127_run8 := by decide +kernel

private def box17503_12_gram1127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1127_run8.bind (run row17503Orientation.signs 6 0x90a2a092905292a190819180))).map Grid.toRows)
private def box17503_12_gram1127_run16 : Option (Grid 11) := box17503_12_gram1127_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1127_run16_eq : (box17503_12_gram1127_run8.bind (run row17503Orientation.signs 6 0x90a2a092905292a190819180)) = box17503_12_gram1127_run16 := by decide +kernel

private theorem box17503_12_gram1127_run : box17503_12_gram1126_left.bind (run row17503Orientation.signs 22 0x90a2a092905292a190819180a920a285905292a182a021a0a28591a482a0a9809580a25050a8a08190818031) = box17503_12_gram1127_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90a2a092905292a190819180a920a285905292a182a021a0a28591a482a0a9809580a25050a8a08190818031 box17503_12_gram1127_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90a2a092905292a190819180a920a285905292a182a021a0a28591a4 box17503_12_gram1127_run8_eq (box17503_12_gram1127_run16_eq))

def box17503_12_gram1127 : Tree 11 := .close 22 0x90a2a092905292a190819180a920a285905292a182a021a0a28591a482a0a9809580a25050a8a08190818031
private theorem box17503_12_gram1127_checked : box17503_12_gram1127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1126_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1127_run (by decide +kernel)

private def box17503_12_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1126_right.bind (run row17503Orientation.signs 8 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480215050a86194a9436052a0819081a251a0416480519895435043605254a193814381408153a891a851a850a886a791a451a4718387a184a1a981a381a0818031))).map Grid.toRows)
private def box17503_12_gram1128_run0 : Option (Grid 11) := box17503_12_gram1128_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1128_run0_eq : (box17503_12_gram1126_right.bind (run row17503Orientation.signs 8 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480215050a86194a9436052a0819081a251a0416480519895435043605254a193814381408153a891a851a850a886a791a451a4718387a184a1a981a381a0818031)) = box17503_12_gram1128_run0 := by decide +kernel

private def box17503_12_gram1128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1128_run0.bind (run row17503Orientation.signs 8 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480215050a86194a9436052a0819081a251a0416480519895435043605254a193814381408153a891a851a850a886a791a4))).map Grid.toRows)
private def box17503_12_gram1128_run8 : Option (Grid 11) := box17503_12_gram1128_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1128_run8_eq : (box17503_12_gram1128_run0.bind (run row17503Orientation.signs 8 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480215050a86194a9436052a0819081a251a0416480519895435043605254a193814381408153a891a851a850a886a791a4)) = box17503_12_gram1128_run8 := by decide +kernel

private def box17503_12_gram1128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1128_run8.bind (run row17503Orientation.signs 8 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480215050a86194a9436052a0819081a251a0416480519895435043605254a19381))).map Grid.toRows)
private def box17503_12_gram1128_run16 : Option (Grid 11) := box17503_12_gram1128_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1128_run16_eq : (box17503_12_gram1128_run8.bind (run row17503Orientation.signs 8 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480215050a86194a9436052a0819081a251a0416480519895435043605254a19381)) = box17503_12_gram1128_run16 := by decide +kernel

private def box17503_12_gram1128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1128_run16.bind (run row17503Orientation.signs 8 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480215050a86194a9436052a0819081a251))).map Grid.toRows)
private def box17503_12_gram1128_run24 : Option (Grid 11) := box17503_12_gram1128_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1128_run24_eq : (box17503_12_gram1128_run16.bind (run row17503Orientation.signs 8 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480215050a86194a9436052a0819081a251)) = box17503_12_gram1128_run24 := by decide +kernel

private def box17503_12_gram1128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1128_run24.bind (run row17503Orientation.signs 8 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480))).map Grid.toRows)
private def box17503_12_gram1128_run32 : Option (Grid 11) := box17503_12_gram1128_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1128_run32_eq : (box17503_12_gram1128_run24.bind (run row17503Orientation.signs 8 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480)) = box17503_12_gram1128_run32 := by decide +kernel

private def box17503_12_gram1128_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1128_run32.bind (run row17503Orientation.signs 8 0x906292a06094a2539062605292a164803240652032104296))).map Grid.toRows)
private def box17503_12_gram1128_run40 : Option (Grid 11) := box17503_12_gram1128_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1128_run40_eq : (box17503_12_gram1128_run32.bind (run row17503Orientation.signs 8 0x906292a06094a2539062605292a164803240652032104296)) = box17503_12_gram1128_run40 := by decide +kernel

private def box17503_12_gram1128_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1128_run40.bind (run row17503Orientation.signs 4 0x906292a06094a253))).map Grid.toRows)
private def box17503_12_gram1128_run48 : Option (Grid 11) := box17503_12_gram1128_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1128_run48_eq : (box17503_12_gram1128_run40.bind (run row17503Orientation.signs 4 0x906292a06094a253)) = box17503_12_gram1128_run48 := by decide +kernel

private theorem box17503_12_gram1128_run : box17503_12_gram1126_right.bind (run row17503Orientation.signs 52 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480215050a86194a9436052a0819081a251a0416480519895435043605254a193814381408153a891a851a850a886a791a451a4718387a184a1a981a381a0818031) = box17503_12_gram1128_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480215050a86194a9436052a0819081a251a0416480519895435043605254a193814381408153a891a851a850a886a791a451a4718387a184a1a981a381a0818031 box17503_12_gram1128_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480215050a86194a9436052a0819081a251a0416480519895435043605254a193814381408153a891a851a850a886a791a4 box17503_12_gram1128_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480215050a86194a9436052a0819081a251a0416480519895435043605254a19381 box17503_12_gram1128_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480215050a86194a9436052a0819081a251 box17503_12_gram1128_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480 box17503_12_gram1128_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x906292a06094a2539062605292a164803240652032104296 box17503_12_gram1128_run40_eq (box17503_12_gram1128_run48_eq))))))

def box17503_12_gram1128 : Tree 11 := .close 52 0x906292a06094a2539062605292a164803240652032104296a285608492a18671a251425182a06480215050a86194a9436052a0819081a251a0416480519895435043605254a193814381408153a891a851a850a886a791a451a4718387a184a1a981a381a0818031
private theorem box17503_12_gram1128_checked : box17503_12_gram1128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1126_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1128_run (by decide +kernel)

def box17503_12_gram1126 : Tree 11 := .split 0 0x0 1 8 (115346340908974) box17503_12_gram1127 box17503_12_gram1128
private theorem box17503_12_gram1126_checked : box17503_12_gram1126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1125_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1126_run box17503_12_gram1126_left_eq box17503_12_gram1126_right_eq box17503_12_gram1127_checked box17503_12_gram1128_checked

private theorem box17503_12_gram1129_run : box17503_12_gram1125_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1125_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1125_right

private def box17503_12_gram1129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1125_right 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1129_left : Option (Grid 11) := box17503_12_gram1129_leftRows.map Grid.ofRows
private theorem box17503_12_gram1129_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1125_right 0 0 1 8 (115346340908974) false = box17503_12_gram1129_left := by decide +kernel

private def box17503_12_gram1129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1125_right 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1129_right : Option (Grid 11) := box17503_12_gram1129_rightRows.map Grid.ofRows
private theorem box17503_12_gram1129_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1125_right 0 0 1 8 (115346340908974) true = box17503_12_gram1129_right := by decide +kernel

private def box17503_12_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1129_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a920a285928582a0a28582a0a980958090a850a8a08190818031))).map Grid.toRows)
private def box17503_12_gram1130_run0 : Option (Grid 11) := box17503_12_gram1130_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1130_run0_eq : (box17503_12_gram1129_left.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a920a285928582a0a28582a0a980958090a850a8a08190818031)) = box17503_12_gram1130_run0 := by decide +kernel

private def box17503_12_gram1130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1130_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a920a285928582a0a285))).map Grid.toRows)
private def box17503_12_gram1130_run8 : Option (Grid 11) := box17503_12_gram1130_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1130_run8_eq : (box17503_12_gram1130_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a121a0a920a285928582a0a285)) = box17503_12_gram1130_run8 := by decide +kernel

private def box17503_12_gram1130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1130_run8.bind (run row17503Orientation.signs 2 0x90a2a092))).map Grid.toRows)
private def box17503_12_gram1130_run16 : Option (Grid 11) := box17503_12_gram1130_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1130_run16_eq : (box17503_12_gram1130_run8.bind (run row17503Orientation.signs 2 0x90a2a092)) = box17503_12_gram1130_run16 := by decide +kernel

private theorem box17503_12_gram1130_run : box17503_12_gram1129_left.bind (run row17503Orientation.signs 18 0x90a2a092905292a121a0a920a285928582a0a28582a0a980958090a850a8a08190818031) = box17503_12_gram1130_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90a2a092905292a121a0a920a285928582a0a28582a0a980958090a850a8a08190818031 box17503_12_gram1130_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90a2a092905292a121a0a920a285928582a0a285 box17503_12_gram1130_run8_eq (box17503_12_gram1130_run16_eq))

def box17503_12_gram1130 : Tree 11 := .close 18 0x90a2a092905292a121a0a920a285928582a0a28582a0a980958090a850a8a08190818031
private theorem box17503_12_gram1130_checked : box17503_12_gram1130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1129_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1130_run (by decide +kernel)

private def box17503_12_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1129_right.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a121a0a920a2859285905292a1908182a021a095a8a28591a4a943954354a19381438182a091a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1131_run0 : Option (Grid 11) := box17503_12_gram1131_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1131_run0_eq : (box17503_12_gram1129_right.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a121a0a920a2859285905292a1908182a021a095a8a28591a4a943954354a19381438182a091a851a850a884a1a381a0818031)) = box17503_12_gram1131_run0 := by decide +kernel

private def box17503_12_gram1131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1131_run0.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a121a0a920a2859285905292a1908182a021a095a8a28591a4a943954354a193814381))).map Grid.toRows)
private def box17503_12_gram1131_run8 : Option (Grid 11) := box17503_12_gram1131_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1131_run8_eq : (box17503_12_gram1131_run0.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a121a0a920a2859285905292a1908182a021a095a8a28591a4a943954354a193814381)) = box17503_12_gram1131_run8 := by decide +kernel

private def box17503_12_gram1131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1131_run8.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a121a0a920a2859285905292a1908182a021a0))).map Grid.toRows)
private def box17503_12_gram1131_run16 : Option (Grid 11) := box17503_12_gram1131_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1131_run16_eq : (box17503_12_gram1131_run8.bind (run row17503Orientation.signs 8 0x109891a491a290a2905292a121a0a920a2859285905292a1908182a021a0)) = box17503_12_gram1131_run16 := by decide +kernel

private def box17503_12_gram1131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1131_run16.bind (run row17503Orientation.signs 7 0x109891a491a290a2905292a121a0))).map Grid.toRows)
private def box17503_12_gram1131_run24 : Option (Grid 11) := box17503_12_gram1131_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1131_run24_eq : (box17503_12_gram1131_run16.bind (run row17503Orientation.signs 7 0x109891a491a290a2905292a121a0)) = box17503_12_gram1131_run24 := by decide +kernel

private theorem box17503_12_gram1131_run : box17503_12_gram1129_right.bind (run row17503Orientation.signs 31 0x109891a491a290a2905292a121a0a920a2859285905292a1908182a021a095a8a28591a4a943954354a19381438182a091a851a850a884a1a381a0818031) = box17503_12_gram1131_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x109891a491a290a2905292a121a0a920a2859285905292a1908182a021a095a8a28591a4a943954354a19381438182a091a851a850a884a1a381a0818031 box17503_12_gram1131_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x109891a491a290a2905292a121a0a920a2859285905292a1908182a021a095a8a28591a4a943954354a193814381 box17503_12_gram1131_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x109891a491a290a2905292a121a0a920a2859285905292a1908182a021a0 box17503_12_gram1131_run16_eq (box17503_12_gram1131_run24_eq)))

def box17503_12_gram1131 : Tree 11 := .close 31 0x109891a491a290a2905292a121a0a920a2859285905292a1908182a021a095a8a28591a4a943954354a19381438182a091a851a850a884a1a381a0818031
private theorem box17503_12_gram1131_checked : box17503_12_gram1131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1129_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1131_run (by decide +kernel)

def box17503_12_gram1129 : Tree 11 := .split 0 0x0 1 8 (115346340908974) box17503_12_gram1130 box17503_12_gram1131
private theorem box17503_12_gram1129_checked : box17503_12_gram1129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1125_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1129_run box17503_12_gram1129_left_eq box17503_12_gram1129_right_eq box17503_12_gram1130_checked box17503_12_gram1131_checked

def box17503_12_gram1125 : Tree 11 := .split 9 0x504354a14381408153a851a884a1a371a031 8 10 (-112815980040714) box17503_12_gram1126 box17503_12_gram1129
private theorem box17503_12_gram1125_checked : box17503_12_gram1125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1124_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1125_run box17503_12_gram1125_left_eq box17503_12_gram1125_right_eq box17503_12_gram1126_checked box17503_12_gram1129_checked

private def box17503_12_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1124_right.bind (run row17503Orientation.signs 8 0x504354a14381408153a851a887a184a1a341a031))).map Grid.toRows)
private def box17503_12_gram1132_run0 : Option (Grid 11) := box17503_12_gram1132_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1132_run0_eq : (box17503_12_gram1124_right.bind (run row17503Orientation.signs 8 0x504354a14381408153a851a887a184a1a341a031)) = box17503_12_gram1132_run0 := by decide +kernel

private def box17503_12_gram1132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1132_run0.bind (run row17503Orientation.signs 2 0x504354a1))).map Grid.toRows)
private def box17503_12_gram1132_run8 : Option (Grid 11) := box17503_12_gram1132_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1132_run8_eq : (box17503_12_gram1132_run0.bind (run row17503Orientation.signs 2 0x504354a1)) = box17503_12_gram1132_run8 := by decide +kernel

private theorem box17503_12_gram1132_run : box17503_12_gram1124_right.bind (run row17503Orientation.signs 10 0x504354a14381408153a851a887a184a1a341a031) = box17503_12_gram1132_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x504354a14381408153a851a887a184a1a341a031 box17503_12_gram1132_run0_eq (box17503_12_gram1132_run8_eq)

private def box17503_12_gram1132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1132_run8 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram1132_left : Option (Grid 11) := box17503_12_gram1132_leftRows.map Grid.ofRows
private theorem box17503_12_gram1132_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1132_run8 0 0 8 10 (-112815980040714) false = box17503_12_gram1132_left := by decide +kernel

private def box17503_12_gram1132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1132_run8 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram1132_right : Option (Grid 11) := box17503_12_gram1132_rightRows.map Grid.ofRows
private theorem box17503_12_gram1132_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1132_run8 0 0 8 10 (-112815980040714) true = box17503_12_gram1132_right := by decide +kernel

private def box17503_12_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1132_left.bind (run row17503Orientation.signs 8 0x95a86194a9418490648091a495a3605293819081a371a94191a850a886a782a591a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_12_gram1133_run0 : Option (Grid 11) := box17503_12_gram1133_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1133_run0_eq : (box17503_12_gram1132_left.bind (run row17503Orientation.signs 8 0x95a86194a9418490648091a495a3605293819081a371a94191a850a886a782a591a4718387a184a140a1a981a081)) = box17503_12_gram1133_run0 := by decide +kernel

private def box17503_12_gram1133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1133_run0.bind (run row17503Orientation.signs 8 0x95a86194a9418490648091a495a3605293819081a371a94191a850a886a7))).map Grid.toRows)
private def box17503_12_gram1133_run8 : Option (Grid 11) := box17503_12_gram1133_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1133_run8_eq : (box17503_12_gram1133_run0.bind (run row17503Orientation.signs 8 0x95a86194a9418490648091a495a3605293819081a371a94191a850a886a7)) = box17503_12_gram1133_run8 := by decide +kernel

private def box17503_12_gram1133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1133_run8.bind (run row17503Orientation.signs 7 0x95a86194a9418490648091a495a3))).map Grid.toRows)
private def box17503_12_gram1133_run16 : Option (Grid 11) := box17503_12_gram1133_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1133_run16_eq : (box17503_12_gram1133_run8.bind (run row17503Orientation.signs 7 0x95a86194a9418490648091a495a3)) = box17503_12_gram1133_run16 := by decide +kernel

private theorem box17503_12_gram1133_run : box17503_12_gram1132_left.bind (run row17503Orientation.signs 23 0x95a86194a9418490648091a495a3605293819081a371a94191a850a886a782a591a4718387a184a140a1a981a081) = box17503_12_gram1133_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x95a86194a9418490648091a495a3605293819081a371a94191a850a886a782a591a4718387a184a140a1a981a081 box17503_12_gram1133_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x95a86194a9418490648091a495a3605293819081a371a94191a850a886a7 box17503_12_gram1133_run8_eq (box17503_12_gram1133_run16_eq))

private def box17503_12_gram1133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1133_run16 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1133_left : Option (Grid 11) := box17503_12_gram1133_leftRows.map Grid.ofRows
private theorem box17503_12_gram1133_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1133_run16 0 0 1 8 (115346340908974) false = box17503_12_gram1133_left := by decide +kernel

private def box17503_12_gram1133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1133_run16 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1133_right : Option (Grid 11) := box17503_12_gram1133_rightRows.map Grid.ofRows
private theorem box17503_12_gram1133_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1133_run16 0 0 1 8 (115346340908974) true = box17503_12_gram1133_right := by decide +kernel

private def box17503_12_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1133_left.bind (run row17503Orientation.signs 8 0x9271976172619180618021808240214084104296409691a46094a94390626052438140818671927142518490648021506520612051a850a85198608454a384a19781a38193814381a0819081408186718031))).map Grid.toRows)
private def box17503_12_gram1134_run0 : Option (Grid 11) := box17503_12_gram1134_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1134_run0_eq : (box17503_12_gram1133_left.bind (run row17503Orientation.signs 8 0x9271976172619180618021808240214084104296409691a46094a94390626052438140818671927142518490648021506520612051a850a85198608454a384a19781a38193814381a0819081408186718031)) = box17503_12_gram1134_run0 := by decide +kernel

private def box17503_12_gram1134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1134_run0.bind (run row17503Orientation.signs 8 0x9271976172619180618021808240214084104296409691a46094a94390626052438140818671927142518490648021506520612051a850a85198608454a384a19781))).map Grid.toRows)
private def box17503_12_gram1134_run8 : Option (Grid 11) := box17503_12_gram1134_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1134_run8_eq : (box17503_12_gram1134_run0.bind (run row17503Orientation.signs 8 0x9271976172619180618021808240214084104296409691a46094a94390626052438140818671927142518490648021506520612051a850a85198608454a384a19781)) = box17503_12_gram1134_run8 := by decide +kernel

private def box17503_12_gram1134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1134_run8.bind (run row17503Orientation.signs 8 0x9271976172619180618021808240214084104296409691a46094a94390626052438140818671927142518490648021506520))).map Grid.toRows)
private def box17503_12_gram1134_run16 : Option (Grid 11) := box17503_12_gram1134_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1134_run16_eq : (box17503_12_gram1134_run8.bind (run row17503Orientation.signs 8 0x9271976172619180618021808240214084104296409691a46094a94390626052438140818671927142518490648021506520)) = box17503_12_gram1134_run16 := by decide +kernel

private def box17503_12_gram1134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1134_run16.bind (run row17503Orientation.signs 8 0x9271976172619180618021808240214084104296409691a46094a943906260524381))).map Grid.toRows)
private def box17503_12_gram1134_run24 : Option (Grid 11) := box17503_12_gram1134_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1134_run24_eq : (box17503_12_gram1134_run16.bind (run row17503Orientation.signs 8 0x9271976172619180618021808240214084104296409691a46094a943906260524381)) = box17503_12_gram1134_run24 := by decide +kernel

private def box17503_12_gram1134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1134_run24.bind (run row17503Orientation.signs 8 0x927197617261918061802180824021408410))).map Grid.toRows)
private def box17503_12_gram1134_run32 : Option (Grid 11) := box17503_12_gram1134_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1134_run32_eq : (box17503_12_gram1134_run24.bind (run row17503Orientation.signs 8 0x927197617261918061802180824021408410)) = box17503_12_gram1134_run32 := by decide +kernel

private def box17503_12_gram1134_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1134_run32.bind (run row17503Orientation.signs 1 0x9271))).map Grid.toRows)
private def box17503_12_gram1134_run40 : Option (Grid 11) := box17503_12_gram1134_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1134_run40_eq : (box17503_12_gram1134_run32.bind (run row17503Orientation.signs 1 0x9271)) = box17503_12_gram1134_run40 := by decide +kernel

private theorem box17503_12_gram1134_run : box17503_12_gram1133_left.bind (run row17503Orientation.signs 41 0x9271976172619180618021808240214084104296409691a46094a94390626052438140818671927142518490648021506520612051a850a85198608454a384a19781a38193814381a0819081408186718031) = box17503_12_gram1134_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x9271976172619180618021808240214084104296409691a46094a94390626052438140818671927142518490648021506520612051a850a85198608454a384a19781a38193814381a0819081408186718031 box17503_12_gram1134_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x9271976172619180618021808240214084104296409691a46094a94390626052438140818671927142518490648021506520612051a850a85198608454a384a19781 box17503_12_gram1134_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x9271976172619180618021808240214084104296409691a46094a94390626052438140818671927142518490648021506520 box17503_12_gram1134_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x9271976172619180618021808240214084104296409691a46094a943906260524381 box17503_12_gram1134_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x927197617261918061802180824021408410 box17503_12_gram1134_run32_eq (box17503_12_gram1134_run40_eq)))))

def box17503_12_gram1134 : Tree 11 := .close 41 0x9271976172619180618021808240214084104296409691a46094a94390626052438140818671927142518490648021506520612051a850a85198608454a384a19781a38193814381a0819081408186718031
private theorem box17503_12_gram1134_checked : box17503_12_gram1134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1133_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1134_run (by decide +kernel)

private def box17503_12_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1133_right.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a392a3a2539062605293814381908140819271a2517251a941849064802150652075a853a891a851a850a8519886a791a46084718387a184a1a9819781a381a0819081408186718031))).map Grid.toRows)
private def box17503_12_gram1135_run0 : Option (Grid 11) := box17503_12_gram1135_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1135_run0_eq : (box17503_12_gram1133_right.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a392a3a2539062605293814381908140819271a2517251a941849064802150652075a853a891a851a850a8519886a791a46084718387a184a1a9819781a381a0819081408186718031)) = box17503_12_gram1135_run0 := by decide +kernel

private def box17503_12_gram1135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1135_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a392a3a2539062605293814381908140819271a2517251a941849064802150652075a853a891a851a850a8519886a791a46084718387a184a1))).map Grid.toRows)
private def box17503_12_gram1135_run8 : Option (Grid 11) := box17503_12_gram1135_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1135_run8_eq : (box17503_12_gram1135_run0.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a392a3a2539062605293814381908140819271a2517251a941849064802150652075a853a891a851a850a8519886a791a46084718387a184a1)) = box17503_12_gram1135_run8 := by decide +kernel

private def box17503_12_gram1135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1135_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a392a3a2539062605293814381908140819271a2517251a941849064802150652075a853a891a851a8))).map Grid.toRows)
private def box17503_12_gram1135_run16 : Option (Grid 11) := box17503_12_gram1135_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1135_run16_eq : (box17503_12_gram1135_run8.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a392a3a2539062605293814381908140819271a2517251a941849064802150652075a853a891a851a8)) = box17503_12_gram1135_run16 := by decide +kernel

private def box17503_12_gram1135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1135_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a392a3a2539062605293814381908140819271a2517251a941))).map Grid.toRows)
private def box17503_12_gram1135_run24 : Option (Grid 11) := box17503_12_gram1135_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1135_run24_eq : (box17503_12_gram1135_run16.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a392a3a2539062605293814381908140819271a2517251a941)) = box17503_12_gram1135_run24 := by decide +kernel

private def box17503_12_gram1135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1135_run24.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a392a3a25390626052))).map Grid.toRows)
private def box17503_12_gram1135_run32 : Option (Grid 11) := box17503_12_gram1135_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1135_run32_eq : (box17503_12_gram1135_run24.bind (run row17503Orientation.signs 8 0x5420509842964096609495a354a392a3a25390626052)) = box17503_12_gram1135_run32 := by decide +kernel

private def box17503_12_gram1135_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1135_run32.bind (run row17503Orientation.signs 3 0x542050984296))).map Grid.toRows)
private def box17503_12_gram1135_run40 : Option (Grid 11) := box17503_12_gram1135_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1135_run40_eq : (box17503_12_gram1135_run32.bind (run row17503Orientation.signs 3 0x542050984296)) = box17503_12_gram1135_run40 := by decide +kernel

private theorem box17503_12_gram1135_run : box17503_12_gram1133_right.bind (run row17503Orientation.signs 43 0x5420509842964096609495a354a392a3a2539062605293814381908140819271a2517251a941849064802150652075a853a891a851a850a8519886a791a46084718387a184a1a9819781a381a0819081408186718031) = box17503_12_gram1135_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x5420509842964096609495a354a392a3a2539062605293814381908140819271a2517251a941849064802150652075a853a891a851a850a8519886a791a46084718387a184a1a9819781a381a0819081408186718031 box17503_12_gram1135_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x5420509842964096609495a354a392a3a2539062605293814381908140819271a2517251a941849064802150652075a853a891a851a850a8519886a791a46084718387a184a1 box17503_12_gram1135_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x5420509842964096609495a354a392a3a2539062605293814381908140819271a2517251a941849064802150652075a853a891a851a8 box17503_12_gram1135_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x5420509842964096609495a354a392a3a2539062605293814381908140819271a2517251a941 box17503_12_gram1135_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x5420509842964096609495a354a392a3a25390626052 box17503_12_gram1135_run32_eq (box17503_12_gram1135_run40_eq)))))

def box17503_12_gram1135 : Tree 11 := .close 43 0x5420509842964096609495a354a392a3a2539062605293814381908140819271a2517251a941849064802150652075a853a891a851a850a8519886a791a46084718387a184a1a9819781a381a0819081408186718031
private theorem box17503_12_gram1135_checked : box17503_12_gram1135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1133_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1135_run (by decide +kernel)

def box17503_12_gram1133 : Tree 11 := .split 23 0x95a86194a9418490648091a495a3605293819081a371a94191a850a886a782a591a4718387a184a140a1a981a081 1 8 (115346340908974) box17503_12_gram1134 box17503_12_gram1135
private theorem box17503_12_gram1133_checked : box17503_12_gram1133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1132_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1133_run box17503_12_gram1133_left_eq box17503_12_gram1133_right_eq box17503_12_gram1134_checked box17503_12_gram1135_checked

private def box17503_12_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1132_right.bind (run row17503Orientation.signs 3 0x91a886a784a1))).map Grid.toRows)
private def box17503_12_gram1136_run0 : Option (Grid 11) := box17503_12_gram1136_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1136_run0_eq : (box17503_12_gram1132_right.bind (run row17503Orientation.signs 3 0x91a886a784a1)) = box17503_12_gram1136_run0 := by decide +kernel

private theorem box17503_12_gram1136_run : box17503_12_gram1132_right.bind (run row17503Orientation.signs 3 0x91a886a784a1) = box17503_12_gram1136_run0 :=
  box17503_12_gram1136_run0_eq

private def box17503_12_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1136_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram1136_left : Option (Grid 11) := box17503_12_gram1136_leftRows.map Grid.ofRows
private theorem box17503_12_gram1136_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1136_run0 0 0 1 8 (115346340908974) false = box17503_12_gram1136_left := by decide +kernel

private def box17503_12_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1136_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram1136_right : Option (Grid 11) := box17503_12_gram1136_rightRows.map Grid.ofRows
private theorem box17503_12_gram1136_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1136_run0 0 0 1 8 (115346340908974) true = box17503_12_gram1136_right := by decide +kernel

private def box17503_12_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1136_left.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285a94392a1938182a042a021a06480a28591a454a3a943605293814381408182a0a25053a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram1137_run0 : Option (Grid 11) := box17503_12_gram1137_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1137_run0_eq : (box17503_12_gram1136_left.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285a94392a1938182a042a021a06480a28591a454a3a943605293814381408182a0a25053a850a884a1a381a0818031)) = box17503_12_gram1137_run0 := by decide +kernel

private def box17503_12_gram1137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1137_run0.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285a94392a1938182a042a021a06480a28591a454a3a9436052938143814081))).map Grid.toRows)
private def box17503_12_gram1137_run8 : Option (Grid 11) := box17503_12_gram1137_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1137_run8_eq : (box17503_12_gram1137_run0.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285a94392a1938182a042a021a06480a28591a454a3a9436052938143814081)) = box17503_12_gram1137_run8 := by decide +kernel

private def box17503_12_gram1137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1137_run8.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285a94392a1938182a042a021a06480))).map Grid.toRows)
private def box17503_12_gram1137_run16 : Option (Grid 11) := box17503_12_gram1137_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1137_run16_eq : (box17503_12_gram1137_run8.bind (run row17503Orientation.signs 8 0x54323240432032a94296a285a94392a1938182a042a021a06480)) = box17503_12_gram1137_run16 := by decide +kernel

private def box17503_12_gram1137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1137_run16.bind (run row17503Orientation.signs 5 0x54323240432032a94296))).map Grid.toRows)
private def box17503_12_gram1137_run24 : Option (Grid 11) := box17503_12_gram1137_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1137_run24_eq : (box17503_12_gram1137_run16.bind (run row17503Orientation.signs 5 0x54323240432032a94296)) = box17503_12_gram1137_run24 := by decide +kernel

private theorem box17503_12_gram1137_run : box17503_12_gram1136_left.bind (run row17503Orientation.signs 29 0x54323240432032a94296a285a94392a1938182a042a021a06480a28591a454a3a943605293814381408182a0a25053a850a884a1a381a0818031) = box17503_12_gram1137_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x54323240432032a94296a285a94392a1938182a042a021a06480a28591a454a3a943605293814381408182a0a25053a850a884a1a381a0818031 box17503_12_gram1137_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x54323240432032a94296a285a94392a1938182a042a021a06480a28591a454a3a9436052938143814081 box17503_12_gram1137_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x54323240432032a94296a285a94392a1938182a042a021a06480 box17503_12_gram1137_run16_eq (box17503_12_gram1137_run24_eq)))

def box17503_12_gram1137 : Tree 11 := .close 29 0x54323240432032a94296a285a94392a1938182a042a021a06480a28591a454a3a943605293814381408182a0a25053a850a884a1a381a0818031
private theorem box17503_12_gram1137_checked : box17503_12_gram1137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1136_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1137_run (by decide +kernel)

private def box17503_12_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1136_right.bind (run row17503Orientation.signs 8 0x906292717261618061306194609460849062605290818671927164806380215065206120519891a461946084a94360529781938143814081648091a851a850a886a791a495a37183a94387a184a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1138_run0 : Option (Grid 11) := box17503_12_gram1138_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1138_run0_eq : (box17503_12_gram1136_right.bind (run row17503Orientation.signs 8 0x906292717261618061306194609460849062605290818671927164806380215065206120519891a461946084a94360529781938143814081648091a851a850a886a791a495a37183a94387a184a140a1a38193814381a0818031)) = box17503_12_gram1138_run0 := by decide +kernel

private def box17503_12_gram1138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1138_run0.bind (run row17503Orientation.signs 8 0x906292717261618061306194609460849062605290818671927164806380215065206120519891a461946084a94360529781938143814081648091a851a850a886a791a495a37183a943))).map Grid.toRows)
private def box17503_12_gram1138_run8 : Option (Grid 11) := box17503_12_gram1138_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1138_run8_eq : (box17503_12_gram1138_run0.bind (run row17503Orientation.signs 8 0x906292717261618061306194609460849062605290818671927164806380215065206120519891a461946084a94360529781938143814081648091a851a850a886a791a495a37183a943)) = box17503_12_gram1138_run8 := by decide +kernel

private def box17503_12_gram1138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1138_run8.bind (run row17503Orientation.signs 8 0x906292717261618061306194609460849062605290818671927164806380215065206120519891a461946084a943605297819381438140816480))).map Grid.toRows)
private def box17503_12_gram1138_run16 : Option (Grid 11) := box17503_12_gram1138_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1138_run16_eq : (box17503_12_gram1138_run8.bind (run row17503Orientation.signs 8 0x906292717261618061306194609460849062605290818671927164806380215065206120519891a461946084a943605297819381438140816480)) = box17503_12_gram1138_run16 := by decide +kernel

private def box17503_12_gram1138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1138_run16.bind (run row17503Orientation.signs 8 0x906292717261618061306194609460849062605290818671927164806380215065206120519891a46194))).map Grid.toRows)
private def box17503_12_gram1138_run24 : Option (Grid 11) := box17503_12_gram1138_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1138_run24_eq : (box17503_12_gram1138_run16.bind (run row17503Orientation.signs 8 0x906292717261618061306194609460849062605290818671927164806380215065206120519891a46194)) = box17503_12_gram1138_run24 := by decide +kernel

private def box17503_12_gram1138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1138_run24.bind (run row17503Orientation.signs 8 0x9062927172616180613061946094608490626052908186719271))).map Grid.toRows)
private def box17503_12_gram1138_run32 : Option (Grid 11) := box17503_12_gram1138_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1138_run32_eq : (box17503_12_gram1138_run24.bind (run row17503Orientation.signs 8 0x9062927172616180613061946094608490626052908186719271)) = box17503_12_gram1138_run32 := by decide +kernel

private def box17503_12_gram1138_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1138_run32.bind (run row17503Orientation.signs 5 0x90629271726161806130))).map Grid.toRows)
private def box17503_12_gram1138_run40 : Option (Grid 11) := box17503_12_gram1138_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1138_run40_eq : (box17503_12_gram1138_run32.bind (run row17503Orientation.signs 5 0x90629271726161806130)) = box17503_12_gram1138_run40 := by decide +kernel

private theorem box17503_12_gram1138_run : box17503_12_gram1136_right.bind (run row17503Orientation.signs 45 0x906292717261618061306194609460849062605290818671927164806380215065206120519891a461946084a94360529781938143814081648091a851a850a886a791a495a37183a94387a184a140a1a38193814381a0818031) = box17503_12_gram1138_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x906292717261618061306194609460849062605290818671927164806380215065206120519891a461946084a94360529781938143814081648091a851a850a886a791a495a37183a94387a184a140a1a38193814381a0818031 box17503_12_gram1138_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x906292717261618061306194609460849062605290818671927164806380215065206120519891a461946084a94360529781938143814081648091a851a850a886a791a495a37183a943 box17503_12_gram1138_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x906292717261618061306194609460849062605290818671927164806380215065206120519891a461946084a943605297819381438140816480 box17503_12_gram1138_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x906292717261618061306194609460849062605290818671927164806380215065206120519891a46194 box17503_12_gram1138_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x9062927172616180613061946094608490626052908186719271 box17503_12_gram1138_run32_eq (box17503_12_gram1138_run40_eq)))))

def box17503_12_gram1138 : Tree 11 := .close 45 0x906292717261618061306194609460849062605290818671927164806380215065206120519891a461946084a94360529781938143814081648091a851a850a886a791a495a37183a94387a184a140a1a38193814381a0818031
private theorem box17503_12_gram1138_checked : box17503_12_gram1138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1136_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1138_run (by decide +kernel)

def box17503_12_gram1136 : Tree 11 := .split 3 0x91a886a784a1 1 8 (115346340908974) box17503_12_gram1137 box17503_12_gram1138
private theorem box17503_12_gram1136_checked : box17503_12_gram1136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1132_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1136_run box17503_12_gram1136_left_eq box17503_12_gram1136_right_eq box17503_12_gram1137_checked box17503_12_gram1138_checked

def box17503_12_gram1132 : Tree 11 := .split 10 0x504354a14381408153a851a887a184a1a341a031 8 10 (-112815980040714) box17503_12_gram1133 box17503_12_gram1136
private theorem box17503_12_gram1132_checked : box17503_12_gram1132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1124_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1132_run box17503_12_gram1132_left_eq box17503_12_gram1132_right_eq box17503_12_gram1133_checked box17503_12_gram1136_checked

def box17503_12_gram1124 : Tree 11 := .split 5 0x903191a4a98193818031 1 10 (162524551325042) box17503_12_gram1125 box17503_12_gram1132
private theorem box17503_12_gram1124_checked : box17503_12_gram1124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1123_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1124_run box17503_12_gram1124_left_eq box17503_12_gram1124_right_eq box17503_12_gram1125_checked box17503_12_gram1132_checked

private def box17503_12_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1123_right.bind (run row17503Orientation.signs 8 0x84904381908153a891a454a1a371a941903191a851a891a4718387a184a1a9819381a0818031))).map Grid.toRows)
private def box17503_12_gram1139_run0 : Option (Grid 11) := box17503_12_gram1139_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1139_run0_eq : (box17503_12_gram1123_right.bind (run row17503Orientation.signs 8 0x84904381908153a891a454a1a371a941903191a851a891a4718387a184a1a9819381a0818031)) = box17503_12_gram1139_run0 := by decide +kernel

private def box17503_12_gram1139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1139_run0.bind (run row17503Orientation.signs 8 0x84904381908153a891a454a1a371a941903191a851a8))).map Grid.toRows)
private def box17503_12_gram1139_run8 : Option (Grid 11) := box17503_12_gram1139_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1139_run8_eq : (box17503_12_gram1139_run0.bind (run row17503Orientation.signs 8 0x84904381908153a891a454a1a371a941903191a851a8)) = box17503_12_gram1139_run8 := by decide +kernel

private def box17503_12_gram1139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1139_run8.bind (run row17503Orientation.signs 3 0x849043819081))).map Grid.toRows)
private def box17503_12_gram1139_run16 : Option (Grid 11) := box17503_12_gram1139_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1139_run16_eq : (box17503_12_gram1139_run8.bind (run row17503Orientation.signs 3 0x849043819081)) = box17503_12_gram1139_run16 := by decide +kernel

private theorem box17503_12_gram1139_run : box17503_12_gram1123_right.bind (run row17503Orientation.signs 19 0x84904381908153a891a454a1a371a941903191a851a891a4718387a184a1a9819381a0818031) = box17503_12_gram1139_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x84904381908153a891a454a1a371a941903191a851a891a4718387a184a1a9819381a0818031 box17503_12_gram1139_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x84904381908153a891a454a1a371a941903191a851a8 box17503_12_gram1139_run8_eq (box17503_12_gram1139_run16_eq))

private def box17503_12_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1139_run16 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram1139_left : Option (Grid 11) := box17503_12_gram1139_leftRows.map Grid.ofRows
private theorem box17503_12_gram1139_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1139_run16 0 0 1 10 (162524551325042) false = box17503_12_gram1139_left := by decide +kernel

private def box17503_12_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1139_run16 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram1139_right : Option (Grid 11) := box17503_12_gram1139_rightRows.map Grid.ofRows
private theorem box17503_12_gram1139_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1139_run16 0 0 1 10 (162524551325042) true = box17503_12_gram1139_right := by decide +kernel

private def box17503_12_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1139_left.bind (run row17503Orientation.signs 7 0x95a39381504340a1a371a941a031))).map Grid.toRows)
private def box17503_12_gram1140_run0 : Option (Grid 11) := box17503_12_gram1140_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1140_run0_eq : (box17503_12_gram1139_left.bind (run row17503Orientation.signs 7 0x95a39381504340a1a371a941a031)) = box17503_12_gram1140_run0 := by decide +kernel

private theorem box17503_12_gram1140_run : box17503_12_gram1139_left.bind (run row17503Orientation.signs 7 0x95a39381504340a1a371a941a031) = box17503_12_gram1140_run0 :=
  box17503_12_gram1140_run0_eq

private def box17503_12_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1140_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram1140_left : Option (Grid 11) := box17503_12_gram1140_leftRows.map Grid.ofRows
private theorem box17503_12_gram1140_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1140_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram1140_left := by decide +kernel

private def box17503_12_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1140_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram1140_right : Option (Grid 11) := box17503_12_gram1140_rightRows.map Grid.ofRows
private theorem box17503_12_gram1140_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1140_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram1140_right := by decide +kernel

private def box17503_12_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1140_left.bind (run row17503Orientation.signs 8 0x91a46194648095a8605275a891a850a886a787a184a1a981a081))).map Grid.toRows)
private def box17503_12_gram1141_run0 : Option (Grid 11) := box17503_12_gram1141_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1141_run0_eq : (box17503_12_gram1140_left.bind (run row17503Orientation.signs 8 0x91a46194648095a8605275a891a850a886a787a184a1a981a081)) = box17503_12_gram1141_run0 := by decide +kernel

private def box17503_12_gram1141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1141_run0.bind (run row17503Orientation.signs 5 0x91a46194648095a86052))).map Grid.toRows)
private def box17503_12_gram1141_run8 : Option (Grid 11) := box17503_12_gram1141_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1141_run8_eq : (box17503_12_gram1141_run0.bind (run row17503Orientation.signs 5 0x91a46194648095a86052)) = box17503_12_gram1141_run8 := by decide +kernel

private theorem box17503_12_gram1141_run : box17503_12_gram1140_left.bind (run row17503Orientation.signs 13 0x91a46194648095a8605275a891a850a886a787a184a1a981a081) = box17503_12_gram1141_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91a46194648095a8605275a891a850a886a787a184a1a981a081 box17503_12_gram1141_run0_eq (box17503_12_gram1141_run8_eq)

private def box17503_12_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1141_run8 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1141_left : Option (Grid 11) := box17503_12_gram1141_leftRows.map Grid.ofRows
private theorem box17503_12_gram1141_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1141_run8 0 0 1 8 (139477666303064) false = box17503_12_gram1141_left := by decide +kernel

private def box17503_12_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1141_run8 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1141_right : Option (Grid 11) := box17503_12_gram1141_rightRows.map Grid.ofRows
private theorem box17503_12_gram1141_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1141_run8 0 0 1 8 (139477666303064) true = box17503_12_gram1141_right := by decide +kernel

private def box17503_12_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1141_left.bind (run row17503Orientation.signs 8 0x90626052608165718690612061949062605275a192a1a2516480215050a851986084718384a18491a081908186718031))).map Grid.toRows)
private def box17503_12_gram1142_run0 : Option (Grid 11) := box17503_12_gram1142_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1142_run0_eq : (box17503_12_gram1141_left.bind (run row17503Orientation.signs 8 0x90626052608165718690612061949062605275a192a1a2516480215050a851986084718384a18491a081908186718031)) = box17503_12_gram1142_run0 := by decide +kernel

private def box17503_12_gram1142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1142_run0.bind (run row17503Orientation.signs 8 0x90626052608165718690612061949062605275a192a1a2516480215050a85198))).map Grid.toRows)
private def box17503_12_gram1142_run8 : Option (Grid 11) := box17503_12_gram1142_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1142_run8_eq : (box17503_12_gram1142_run0.bind (run row17503Orientation.signs 8 0x90626052608165718690612061949062605275a192a1a2516480215050a85198)) = box17503_12_gram1142_run8 := by decide +kernel

private def box17503_12_gram1142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1142_run8.bind (run row17503Orientation.signs 8 0x90626052608165718690612061949062))).map Grid.toRows)
private def box17503_12_gram1142_run16 : Option (Grid 11) := box17503_12_gram1142_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1142_run16_eq : (box17503_12_gram1142_run8.bind (run row17503Orientation.signs 8 0x90626052608165718690612061949062)) = box17503_12_gram1142_run16 := by decide +kernel

private theorem box17503_12_gram1142_run : box17503_12_gram1141_left.bind (run row17503Orientation.signs 24 0x90626052608165718690612061949062605275a192a1a2516480215050a851986084718384a18491a081908186718031) = box17503_12_gram1142_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x90626052608165718690612061949062605275a192a1a2516480215050a851986084718384a18491a081908186718031 box17503_12_gram1142_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x90626052608165718690612061949062605275a192a1a2516480215050a85198 box17503_12_gram1142_run8_eq (box17503_12_gram1142_run16_eq))

def box17503_12_gram1142 : Tree 11 := .close 24 0x90626052608165718690612061949062605275a192a1a2516480215050a851986084718384a18491a081908186718031
private theorem box17503_12_gram1142_checked : box17503_12_gram1142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1141_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1142_run (by decide +kernel)

private def box17503_12_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1141_right.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652061a851a850a85198a0986194608484a18491a081908186718031))).map Grid.toRows)
private def box17503_12_gram1143_run0 : Option (Grid 11) := box17503_12_gram1143_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1143_run0_eq : (box17503_12_gram1141_right.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652061a851a850a85198a0986194608484a18491a081908186718031)) = box17503_12_gram1143_run0 := by decide +kernel

private def box17503_12_gram1143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1143_run0.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652061a851a850a85198a098))).map Grid.toRows)
private def box17503_12_gram1143_run8 : Option (Grid 11) := box17503_12_gram1143_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1143_run8_eq : (box17503_12_gram1143_run0.bind (run row17503Orientation.signs 8 0x9062605292a16571a2512150652061a851a850a85198a098)) = box17503_12_gram1143_run8 := by decide +kernel

private def box17503_12_gram1143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1143_run8.bind (run row17503Orientation.signs 4 0x9062605292a16571))).map Grid.toRows)
private def box17503_12_gram1143_run16 : Option (Grid 11) := box17503_12_gram1143_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1143_run16_eq : (box17503_12_gram1143_run8.bind (run row17503Orientation.signs 4 0x9062605292a16571)) = box17503_12_gram1143_run16 := by decide +kernel

private theorem box17503_12_gram1143_run : box17503_12_gram1141_right.bind (run row17503Orientation.signs 20 0x9062605292a16571a2512150652061a851a850a85198a0986194608484a18491a081908186718031) = box17503_12_gram1143_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9062605292a16571a2512150652061a851a850a85198a0986194608484a18491a081908186718031 box17503_12_gram1143_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9062605292a16571a2512150652061a851a850a85198a098 box17503_12_gram1143_run8_eq (box17503_12_gram1143_run16_eq))

def box17503_12_gram1143 : Tree 11 := .close 20 0x9062605292a16571a2512150652061a851a850a85198a0986194608484a18491a081908186718031
private theorem box17503_12_gram1143_checked : box17503_12_gram1143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1141_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1143_run (by decide +kernel)

def box17503_12_gram1141 : Tree 11 := .split 13 0x91a46194648095a8605275a891a850a886a787a184a1a981a081 1 8 (139477666303064) box17503_12_gram1142 box17503_12_gram1143
private theorem box17503_12_gram1141_checked : box17503_12_gram1141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1140_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1141_run box17503_12_gram1141_left_eq box17503_12_gram1141_right_eq box17503_12_gram1142_checked box17503_12_gram1143_checked

private def box17503_12_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1140_right.bind (run row17503Orientation.signs 7 0x95a891a4605253a891a850a886a7))).map Grid.toRows)
private def box17503_12_gram1144_run0 : Option (Grid 11) := box17503_12_gram1144_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1144_run0_eq : (box17503_12_gram1140_right.bind (run row17503Orientation.signs 7 0x95a891a4605253a891a850a886a7)) = box17503_12_gram1144_run0 := by decide +kernel

private theorem box17503_12_gram1144_run : box17503_12_gram1140_right.bind (run row17503Orientation.signs 7 0x95a891a4605253a891a850a886a7) = box17503_12_gram1144_run0 :=
  box17503_12_gram1144_run0_eq

private def box17503_12_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1144_run0 0 0 1 8 (139477666303064) false).map Grid.toRows)
private def box17503_12_gram1144_left : Option (Grid 11) := box17503_12_gram1144_leftRows.map Grid.ofRows
private theorem box17503_12_gram1144_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1144_run0 0 0 1 8 (139477666303064) false = box17503_12_gram1144_left := by decide +kernel

private def box17503_12_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1144_run0 0 0 1 8 (139477666303064) true).map Grid.toRows)
private def box17503_12_gram1144_right : Option (Grid 11) := box17503_12_gram1144_rightRows.map Grid.ofRows
private theorem box17503_12_gram1144_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1144_run0 0 0 1 8 (139477666303064) true = box17503_12_gram1144_right := by decide +kernel

private def box17503_12_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1144_left.bind (run row17503Orientation.signs 8 0xa241213032a94296a285928564808240324042964253a943924393818671425032404296619492a1a251425164802150519891a454a3a94360524381408150a884a19381a0818031))).map Grid.toRows)
private def box17503_12_gram1145_run0 : Option (Grid 11) := box17503_12_gram1145_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1145_run0_eq : (box17503_12_gram1144_left.bind (run row17503Orientation.signs 8 0xa241213032a94296a285928564808240324042964253a943924393818671425032404296619492a1a251425164802150519891a454a3a94360524381408150a884a19381a0818031)) = box17503_12_gram1145_run0 := by decide +kernel

private def box17503_12_gram1145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1145_run0.bind (run row17503Orientation.signs 8 0xa241213032a94296a285928564808240324042964253a943924393818671425032404296619492a1a251425164802150519891a454a3a943))).map Grid.toRows)
private def box17503_12_gram1145_run8 : Option (Grid 11) := box17503_12_gram1145_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1145_run8_eq : (box17503_12_gram1145_run0.bind (run row17503Orientation.signs 8 0xa241213032a94296a285928564808240324042964253a943924393818671425032404296619492a1a251425164802150519891a454a3a943)) = box17503_12_gram1145_run8 := by decide +kernel

private def box17503_12_gram1145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1145_run8.bind (run row17503Orientation.signs 8 0xa241213032a94296a285928564808240324042964253a943924393818671425032404296619492a1))).map Grid.toRows)
private def box17503_12_gram1145_run16 : Option (Grid 11) := box17503_12_gram1145_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1145_run16_eq : (box17503_12_gram1145_run8.bind (run row17503Orientation.signs 8 0xa241213032a94296a285928564808240324042964253a943924393818671425032404296619492a1)) = box17503_12_gram1145_run16 := by decide +kernel

private def box17503_12_gram1145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1145_run16.bind (run row17503Orientation.signs 8 0xa241213032a94296a285928564808240324042964253a943))).map Grid.toRows)
private def box17503_12_gram1145_run24 : Option (Grid 11) := box17503_12_gram1145_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1145_run24_eq : (box17503_12_gram1145_run16.bind (run row17503Orientation.signs 8 0xa241213032a94296a285928564808240324042964253a943)) = box17503_12_gram1145_run24 := by decide +kernel

private def box17503_12_gram1145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1145_run24.bind (run row17503Orientation.signs 4 0xa241213032a94296))).map Grid.toRows)
private def box17503_12_gram1145_run32 : Option (Grid 11) := box17503_12_gram1145_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1145_run32_eq : (box17503_12_gram1145_run24.bind (run row17503Orientation.signs 4 0xa241213032a94296)) = box17503_12_gram1145_run32 := by decide +kernel

private theorem box17503_12_gram1145_run : box17503_12_gram1144_left.bind (run row17503Orientation.signs 36 0xa241213032a94296a285928564808240324042964253a943924393818671425032404296619492a1a251425164802150519891a454a3a94360524381408150a884a19381a0818031) = box17503_12_gram1145_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa241213032a94296a285928564808240324042964253a943924393818671425032404296619492a1a251425164802150519891a454a3a94360524381408150a884a19381a0818031 box17503_12_gram1145_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa241213032a94296a285928564808240324042964253a943924393818671425032404296619492a1a251425164802150519891a454a3a943 box17503_12_gram1145_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa241213032a94296a285928564808240324042964253a943924393818671425032404296619492a1 box17503_12_gram1145_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa241213032a94296a285928564808240324042964253a943 box17503_12_gram1145_run24_eq (box17503_12_gram1145_run32_eq))))

def box17503_12_gram1145 : Tree 11 := .close 36 0xa241213032a94296a285928564808240324042964253a943924393818671425032404296619492a1a251425164802150519891a454a3a94360524381408150a884a19381a0818031
private theorem box17503_12_gram1145_checked : box17503_12_gram1145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1144_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1145_run (by decide +kernel)

private def box17503_12_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1144_right.bind (run row17503Orientation.signs 8 0x72617251618021808240613021306310429682956394619460946084325492439062605293814381657142518690648061203210429661946084905275a154a192a190818671a2516480215095a8519891a461946052a941648091a850a886a7718387a184a18491a0818031))).map Grid.toRows)
private def box17503_12_gram1146_run0 : Option (Grid 11) := box17503_12_gram1146_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1146_run0_eq : (box17503_12_gram1144_right.bind (run row17503Orientation.signs 8 0x72617251618021808240613021306310429682956394619460946084325492439062605293814381657142518690648061203210429661946084905275a154a192a190818671a2516480215095a8519891a461946052a941648091a850a886a7718387a184a18491a0818031)) = box17503_12_gram1146_run0 := by decide +kernel

private def box17503_12_gram1146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1146_run0.bind (run row17503Orientation.signs 8 0x72617251618021808240613021306310429682956394619460946084325492439062605293814381657142518690648061203210429661946084905275a154a192a190818671a2516480215095a8519891a461946052a941648091a8))).map Grid.toRows)
private def box17503_12_gram1146_run8 : Option (Grid 11) := box17503_12_gram1146_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1146_run8_eq : (box17503_12_gram1146_run0.bind (run row17503Orientation.signs 8 0x72617251618021808240613021306310429682956394619460946084325492439062605293814381657142518690648061203210429661946084905275a154a192a190818671a2516480215095a8519891a461946052a941648091a8)) = box17503_12_gram1146_run8 := by decide +kernel

private def box17503_12_gram1146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1146_run8.bind (run row17503Orientation.signs 8 0x72617251618021808240613021306310429682956394619460946084325492439062605293814381657142518690648061203210429661946084905275a154a192a190818671a25164802150))).map Grid.toRows)
private def box17503_12_gram1146_run16 : Option (Grid 11) := box17503_12_gram1146_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1146_run16_eq : (box17503_12_gram1146_run8.bind (run row17503Orientation.signs 8 0x72617251618021808240613021306310429682956394619460946084325492439062605293814381657142518690648061203210429661946084905275a154a192a190818671a25164802150)) = box17503_12_gram1146_run16 := by decide +kernel

private def box17503_12_gram1146_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1146_run16.bind (run row17503Orientation.signs 8 0x726172516180218082406130213063104296829563946194609460843254924390626052938143816571425186906480612032104296619460849052))).map Grid.toRows)
private def box17503_12_gram1146_run24 : Option (Grid 11) := box17503_12_gram1146_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1146_run24_eq : (box17503_12_gram1146_run16.bind (run row17503Orientation.signs 8 0x726172516180218082406130213063104296829563946194609460843254924390626052938143816571425186906480612032104296619460849052)) = box17503_12_gram1146_run24 := by decide +kernel

private def box17503_12_gram1146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1146_run24.bind (run row17503Orientation.signs 8 0x7261725161802180824061302130631042968295639461946094608432549243906260529381438165714251))).map Grid.toRows)
private def box17503_12_gram1146_run32 : Option (Grid 11) := box17503_12_gram1146_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1146_run32_eq : (box17503_12_gram1146_run24.bind (run row17503Orientation.signs 8 0x7261725161802180824061302130631042968295639461946094608432549243906260529381438165714251)) = box17503_12_gram1146_run32 := by decide +kernel

private def box17503_12_gram1146_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1146_run32.bind (run row17503Orientation.signs 8 0x72617251618021808240613021306310429682956394619460946084))).map Grid.toRows)
private def box17503_12_gram1146_run40 : Option (Grid 11) := box17503_12_gram1146_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1146_run40_eq : (box17503_12_gram1146_run32.bind (run row17503Orientation.signs 8 0x72617251618021808240613021306310429682956394619460946084)) = box17503_12_gram1146_run40 := by decide +kernel

private def box17503_12_gram1146_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1146_run40.bind (run row17503Orientation.signs 6 0x726172516180218082406130))).map Grid.toRows)
private def box17503_12_gram1146_run48 : Option (Grid 11) := box17503_12_gram1146_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1146_run48_eq : (box17503_12_gram1146_run40.bind (run row17503Orientation.signs 6 0x726172516180218082406130)) = box17503_12_gram1146_run48 := by decide +kernel

private theorem box17503_12_gram1146_run : box17503_12_gram1144_right.bind (run row17503Orientation.signs 54 0x72617251618021808240613021306310429682956394619460946084325492439062605293814381657142518690648061203210429661946084905275a154a192a190818671a2516480215095a8519891a461946052a941648091a850a886a7718387a184a18491a0818031) = box17503_12_gram1146_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x72617251618021808240613021306310429682956394619460946084325492439062605293814381657142518690648061203210429661946084905275a154a192a190818671a2516480215095a8519891a461946052a941648091a850a886a7718387a184a18491a0818031 box17503_12_gram1146_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x72617251618021808240613021306310429682956394619460946084325492439062605293814381657142518690648061203210429661946084905275a154a192a190818671a2516480215095a8519891a461946052a941648091a8 box17503_12_gram1146_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x72617251618021808240613021306310429682956394619460946084325492439062605293814381657142518690648061203210429661946084905275a154a192a190818671a25164802150 box17503_12_gram1146_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x726172516180218082406130213063104296829563946194609460843254924390626052938143816571425186906480612032104296619460849052 box17503_12_gram1146_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x7261725161802180824061302130631042968295639461946094608432549243906260529381438165714251 box17503_12_gram1146_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x72617251618021808240613021306310429682956394619460946084 box17503_12_gram1146_run40_eq (box17503_12_gram1146_run48_eq))))))

def box17503_12_gram1146 : Tree 11 := .close 54 0x72617251618021808240613021306310429682956394619460946084325492439062605293814381657142518690648061203210429661946084905275a154a192a190818671a2516480215095a8519891a461946052a941648091a850a886a7718387a184a18491a0818031
private theorem box17503_12_gram1146_checked : box17503_12_gram1146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1144_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1146_run (by decide +kernel)

def box17503_12_gram1144 : Tree 11 := .split 7 0x95a891a4605253a891a850a886a7 1 8 (139477666303064) box17503_12_gram1145 box17503_12_gram1146
private theorem box17503_12_gram1144_checked : box17503_12_gram1144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1140_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1144_run box17503_12_gram1144_left_eq box17503_12_gram1144_right_eq box17503_12_gram1145_checked box17503_12_gram1146_checked

def box17503_12_gram1140 : Tree 11 := .split 7 0x95a39381504340a1a371a941a031 8 10 (-112815980040714) box17503_12_gram1141 box17503_12_gram1144
private theorem box17503_12_gram1140_checked : box17503_12_gram1140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1139_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1140_run box17503_12_gram1140_left_eq box17503_12_gram1140_right_eq box17503_12_gram1141_checked box17503_12_gram1144_checked

private def box17503_12_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1139_right.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324095a84296927142516480519891a4608454a384919781938143818671a94195a853a891a4619495a36052a941648091a861a850a886a791a47183504387a184a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_12_gram1147_run0 : Option (Grid 11) := box17503_12_gram1147_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1147_run0_eq : (box17503_12_gram1139_right.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324095a84296927142516480519891a4608454a384919781938143818671a94195a853a891a4619495a36052a941648091a861a850a886a791a47183504387a184a140a1a981a081a371a031)) = box17503_12_gram1147_run0 := by decide +kernel

private def box17503_12_gram1147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1147_run0.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324095a84296927142516480519891a4608454a384919781938143818671a94195a853a891a4619495a36052a941648091a861a850a886a791a47183))).map Grid.toRows)
private def box17503_12_gram1147_run8 : Option (Grid 11) := box17503_12_gram1147_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1147_run8_eq : (box17503_12_gram1147_run0.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324095a84296927142516480519891a4608454a384919781938143818671a94195a853a891a4619495a36052a941648091a861a850a886a791a47183)) = box17503_12_gram1147_run8 := by decide +kernel

private def box17503_12_gram1147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1147_run8.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324095a84296927142516480519891a4608454a384919781938143818671a94195a853a891a4619495a36052))).map Grid.toRows)
private def box17503_12_gram1147_run16 : Option (Grid 11) := box17503_12_gram1147_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1147_run16_eq : (box17503_12_gram1147_run8.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324095a84296927142516480519891a4608454a384919781938143818671a94195a853a891a4619495a36052)) = box17503_12_gram1147_run16 := by decide +kernel

private def box17503_12_gram1147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1147_run16.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324095a84296927142516480519891a4608454a38491978193814381))).map Grid.toRows)
private def box17503_12_gram1147_run24 : Option (Grid 11) := box17503_12_gram1147_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1147_run24_eq : (box17503_12_gram1147_run16.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324095a84296927142516480519891a4608454a38491978193814381)) = box17503_12_gram1147_run24 := by decide +kernel

private def box17503_12_gram1147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1147_run24.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324095a84296927142516480))).map Grid.toRows)
private def box17503_12_gram1147_run32 : Option (Grid 11) := box17503_12_gram1147_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1147_run32_eq : (box17503_12_gram1147_run24.bind (run row17503Orientation.signs 8 0xa142213032a94296a28592858240324095a84296927142516480)) = box17503_12_gram1147_run32 := by decide +kernel

private def box17503_12_gram1147_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1147_run32.bind (run row17503Orientation.signs 5 0xa142213032a94296a285))).map Grid.toRows)
private def box17503_12_gram1147_run40 : Option (Grid 11) := box17503_12_gram1147_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1147_run40_eq : (box17503_12_gram1147_run32.bind (run row17503Orientation.signs 5 0xa142213032a94296a285)) = box17503_12_gram1147_run40 := by decide +kernel

private theorem box17503_12_gram1147_run : box17503_12_gram1139_right.bind (run row17503Orientation.signs 45 0xa142213032a94296a28592858240324095a84296927142516480519891a4608454a384919781938143818671a94195a853a891a4619495a36052a941648091a861a850a886a791a47183504387a184a140a1a981a081a371a031) = box17503_12_gram1147_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa142213032a94296a28592858240324095a84296927142516480519891a4608454a384919781938143818671a94195a853a891a4619495a36052a941648091a861a850a886a791a47183504387a184a140a1a981a081a371a031 box17503_12_gram1147_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa142213032a94296a28592858240324095a84296927142516480519891a4608454a384919781938143818671a94195a853a891a4619495a36052a941648091a861a850a886a791a47183 box17503_12_gram1147_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa142213032a94296a28592858240324095a84296927142516480519891a4608454a384919781938143818671a94195a853a891a4619495a36052 box17503_12_gram1147_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa142213032a94296a28592858240324095a84296927142516480519891a4608454a38491978193814381 box17503_12_gram1147_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa142213032a94296a28592858240324095a84296927142516480 box17503_12_gram1147_run32_eq (box17503_12_gram1147_run40_eq)))))

def box17503_12_gram1147 : Tree 11 := .close 45 0xa142213032a94296a28592858240324095a84296927142516480519891a4608454a384919781938143818671a94195a853a891a4619495a36052a941648091a861a850a886a791a47183504387a184a140a1a981a081a371a031
private theorem box17503_12_gram1147_checked : box17503_12_gram1147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1139_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1147_run (by decide +kernel)

def box17503_12_gram1139 : Tree 11 := .split 19 0x84904381908153a891a454a1a371a941903191a851a891a4718387a184a1a9819381a0818031 1 10 (162524551325042) box17503_12_gram1140 box17503_12_gram1147
private theorem box17503_12_gram1139_checked : box17503_12_gram1139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1123_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1139_run box17503_12_gram1139_left_eq box17503_12_gram1139_right_eq box17503_12_gram1140_checked box17503_12_gram1147_checked

def box17503_12_gram1123 : Tree 11 := .split 2 0x51a491a8 1 8 (127412003606019) box17503_12_gram1124 box17503_12_gram1139
theorem box17503_12_gram1123_checked : box17503_12_gram1123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1113_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1123_run box17503_12_gram1123_left_eq box17503_12_gram1123_right_eq box17503_12_gram1124_checked box17503_12_gram1139_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
