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
private theorem box17503_12_gram572_run : box17503_12_gram532_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram532_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram532_right

private def box17503_12_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram532_right 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram572_left : Option (Grid 11) := box17503_12_gram572_leftRows.map Grid.ofRows
private theorem box17503_12_gram572_left_eq : splitChild? row17503Orientation.signs box17503_12_gram532_right 0 0 1 8 (175674654394200) false = box17503_12_gram572_left := by decide +kernel

private def box17503_12_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram532_right 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram572_right : Option (Grid 11) := box17503_12_gram572_rightRows.map Grid.ofRows
private theorem box17503_12_gram572_right_eq : splitChild? row17503Orientation.signs box17503_12_gram532_right 0 0 1 8 (175674654394200) true = box17503_12_gram572_right := by decide +kernel

private def box17503_12_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram572_left.bind (run row17503Orientation.signs 8 0x5183a081403153a8a083a38143818031))).map Grid.toRows)
private def box17503_12_gram573_run0 : Option (Grid 11) := box17503_12_gram573_run0Rows.map Grid.ofRows
private theorem box17503_12_gram573_run0_eq : (box17503_12_gram572_left.bind (run row17503Orientation.signs 8 0x5183a081403153a8a083a38143818031)) = box17503_12_gram573_run0 := by decide +kernel

private theorem box17503_12_gram573_run : box17503_12_gram572_left.bind (run row17503Orientation.signs 8 0x5183a081403153a8a083a38143818031) = box17503_12_gram573_run0 :=
  box17503_12_gram573_run0_eq

private def box17503_12_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram573_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram573_left : Option (Grid 11) := box17503_12_gram573_leftRows.map Grid.ofRows
private theorem box17503_12_gram573_left_eq : splitChild? row17503Orientation.signs box17503_12_gram573_run0 0 0 1 10 (87961694398547) false = box17503_12_gram573_left := by decide +kernel

private def box17503_12_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram573_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram573_right : Option (Grid 11) := box17503_12_gram573_rightRows.map Grid.ofRows
private theorem box17503_12_gram573_right_eq : splitChild? row17503Orientation.signs box17503_12_gram573_run0 0 0 1 10 (87961694398547) true = box17503_12_gram573_right := by decide +kernel

private def box17503_12_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram573_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a28572859184a97475a174a1978184a082a0748071a85187a0879183708387a175a193814081a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_12_gram574_run0 : Option (Grid 11) := box17503_12_gram574_run0Rows.map Grid.ofRows
private theorem box17503_12_gram574_run0_eq : (box17503_12_gram573_left.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a28572859184a97475a174a1978184a082a0748071a85187a0879183708387a175a193814081a25151a8918487a384a1a381a081)) = box17503_12_gram574_run0 := by decide +kernel

private def box17503_12_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram574_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a28572859184a97475a174a1978184a082a0748071a85187a0879183708387a175a19381))).map Grid.toRows)
private def box17503_12_gram574_run8 : Option (Grid 11) := box17503_12_gram574_run8Rows.map Grid.ofRows
private theorem box17503_12_gram574_run8_eq : (box17503_12_gram574_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a28572859184a97475a174a1978184a082a0748071a85187a0879183708387a175a19381)) = box17503_12_gram574_run8 := by decide +kernel

private def box17503_12_gram574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram574_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a28572859184a97475a174a1978184a082a07480))).map Grid.toRows)
private def box17503_12_gram574_run16 : Option (Grid 11) := box17503_12_gram574_run16Rows.map Grid.ofRows
private theorem box17503_12_gram574_run16_eq : (box17503_12_gram574_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a28572859184a97475a174a1978184a082a07480)) = box17503_12_gram574_run16 := by decide +kernel

private def box17503_12_gram574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram574_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a2857285))).map Grid.toRows)
private def box17503_12_gram574_run24 : Option (Grid 11) := box17503_12_gram574_run24Rows.map Grid.ofRows
private theorem box17503_12_gram574_run24_eq : (box17503_12_gram574_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a950879276a2857285)) = box17503_12_gram574_run24 := by decide +kernel

private def box17503_12_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram574_run24.bind (run row17503Orientation.signs 1 0xa521))).map Grid.toRows)
private def box17503_12_gram574_run32 : Option (Grid 11) := box17503_12_gram574_run32Rows.map Grid.ofRows
private theorem box17503_12_gram574_run32_eq : (box17503_12_gram574_run24.bind (run row17503Orientation.signs 1 0xa521)) = box17503_12_gram574_run32 := by decide +kernel

private theorem box17503_12_gram574_run : box17503_12_gram573_left.bind (run row17503Orientation.signs 33 0xa52121a05120a21021a950879276a28572859184a97475a174a1978184a082a0748071a85187a0879183708387a175a193814081a25151a8918487a384a1a381a081) = box17503_12_gram574_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa52121a05120a21021a950879276a28572859184a97475a174a1978184a082a0748071a85187a0879183708387a175a193814081a25151a8918487a384a1a381a081 box17503_12_gram574_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa52121a05120a21021a950879276a28572859184a97475a174a1978184a082a0748071a85187a0879183708387a175a19381 box17503_12_gram574_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa52121a05120a21021a950879276a28572859184a97475a174a1978184a082a07480 box17503_12_gram574_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa52121a05120a21021a950879276a2857285 box17503_12_gram574_run24_eq (box17503_12_gram574_run32_eq))))

def box17503_12_gram574 : Tree 11 := .close 33 0xa52121a05120a21021a950879276a28572859184a97475a174a1978184a082a0748071a85187a0879183708387a175a193814081a25151a8918487a384a1a381a081
private theorem box17503_12_gram574_checked : box17503_12_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram573_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram574_run (by decide +kernel)

private def box17503_12_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram573_right.bind (run row17503Orientation.signs 8 0xa28582a0a285978182a0a285918382a0a285938182a0a0879183708387a140a1938174514251a08787a5918375a154a19381a251904151a8518353a870a8918487a384a1a381a371))).map Grid.toRows)
private def box17503_12_gram575_run0 : Option (Grid 11) := box17503_12_gram575_run0Rows.map Grid.ofRows
private theorem box17503_12_gram575_run0_eq : (box17503_12_gram573_right.bind (run row17503Orientation.signs 8 0xa28582a0a285978182a0a285918382a0a285938182a0a0879183708387a140a1938174514251a08787a5918375a154a19381a251904151a8518353a870a8918487a384a1a381a371)) = box17503_12_gram575_run0 := by decide +kernel

private def box17503_12_gram575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram575_run0.bind (run row17503Orientation.signs 8 0xa28582a0a285978182a0a285918382a0a285938182a0a0879183708387a140a1938174514251a08787a5918375a154a19381a251904151a8))).map Grid.toRows)
private def box17503_12_gram575_run8 : Option (Grid 11) := box17503_12_gram575_run8Rows.map Grid.ofRows
private theorem box17503_12_gram575_run8_eq : (box17503_12_gram575_run0.bind (run row17503Orientation.signs 8 0xa28582a0a285978182a0a285918382a0a285938182a0a0879183708387a140a1938174514251a08787a5918375a154a19381a251904151a8)) = box17503_12_gram575_run8 := by decide +kernel

private def box17503_12_gram575_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram575_run8.bind (run row17503Orientation.signs 8 0xa28582a0a285978182a0a285918382a0a285938182a0a0879183708387a140a1938174514251a087))).map Grid.toRows)
private def box17503_12_gram575_run16 : Option (Grid 11) := box17503_12_gram575_run16Rows.map Grid.ofRows
private theorem box17503_12_gram575_run16_eq : (box17503_12_gram575_run8.bind (run row17503Orientation.signs 8 0xa28582a0a285978182a0a285918382a0a285938182a0a0879183708387a140a1938174514251a087)) = box17503_12_gram575_run16 := by decide +kernel

private def box17503_12_gram575_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram575_run16.bind (run row17503Orientation.signs 8 0xa28582a0a285978182a0a285918382a0a285938182a0a087))).map Grid.toRows)
private def box17503_12_gram575_run24 : Option (Grid 11) := box17503_12_gram575_run24Rows.map Grid.ofRows
private theorem box17503_12_gram575_run24_eq : (box17503_12_gram575_run16.bind (run row17503Orientation.signs 8 0xa28582a0a285978182a0a285918382a0a285938182a0a087)) = box17503_12_gram575_run24 := by decide +kernel

private def box17503_12_gram575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram575_run24.bind (run row17503Orientation.signs 4 0xa28582a0a2859781))).map Grid.toRows)
private def box17503_12_gram575_run32 : Option (Grid 11) := box17503_12_gram575_run32Rows.map Grid.ofRows
private theorem box17503_12_gram575_run32_eq : (box17503_12_gram575_run24.bind (run row17503Orientation.signs 4 0xa28582a0a2859781)) = box17503_12_gram575_run32 := by decide +kernel

private theorem box17503_12_gram575_run : box17503_12_gram573_right.bind (run row17503Orientation.signs 36 0xa28582a0a285978182a0a285918382a0a285938182a0a0879183708387a140a1938174514251a08787a5918375a154a19381a251904151a8518353a870a8918487a384a1a381a371) = box17503_12_gram575_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa28582a0a285978182a0a285918382a0a285938182a0a0879183708387a140a1938174514251a08787a5918375a154a19381a251904151a8518353a870a8918487a384a1a381a371 box17503_12_gram575_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa28582a0a285978182a0a285918382a0a285938182a0a0879183708387a140a1938174514251a08787a5918375a154a19381a251904151a8 box17503_12_gram575_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa28582a0a285978182a0a285918382a0a285938182a0a0879183708387a140a1938174514251a087 box17503_12_gram575_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a0a285978182a0a285918382a0a285938182a0a087 box17503_12_gram575_run24_eq (box17503_12_gram575_run32_eq))))

private def box17503_12_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram575_run32 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram575_left : Option (Grid 11) := box17503_12_gram575_leftRows.map Grid.ofRows
private theorem box17503_12_gram575_left_eq : splitChild? row17503Orientation.signs box17503_12_gram575_run32 0 0 8 10 (-63107408756384) false = box17503_12_gram575_left := by decide +kernel

private def box17503_12_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram575_run32 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram575_right : Option (Grid 11) := box17503_12_gram575_rightRows.map Grid.ofRows
private theorem box17503_12_gram575_right_eq : splitChild? row17503Orientation.signs box17503_12_gram575_run32 0 0 8 10 (-63107408756384) true = box17503_12_gram575_right := by decide +kernel

private def box17503_12_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram575_left.bind (run row17503Orientation.signs 8 0x9183934242a1938121a032404298a0879276a285918392a172a142a1a9819781938182a021a070a8a2859184438184a082a0))).map Grid.toRows)
private def box17503_12_gram576_run0 : Option (Grid 11) := box17503_12_gram576_run0Rows.map Grid.ofRows
private theorem box17503_12_gram576_run0_eq : (box17503_12_gram575_left.bind (run row17503Orientation.signs 8 0x9183934242a1938121a032404298a0879276a285918392a172a142a1a9819781938182a021a070a8a2859184438184a082a0)) = box17503_12_gram576_run0 := by decide +kernel

private def box17503_12_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram576_run0.bind (run row17503Orientation.signs 8 0x9183934242a1938121a032404298a0879276a285918392a172a142a1a98197819381))).map Grid.toRows)
private def box17503_12_gram576_run8 : Option (Grid 11) := box17503_12_gram576_run8Rows.map Grid.ofRows
private theorem box17503_12_gram576_run8_eq : (box17503_12_gram576_run0.bind (run row17503Orientation.signs 8 0x9183934242a1938121a032404298a0879276a285918392a172a142a1a98197819381)) = box17503_12_gram576_run8 := by decide +kernel

private def box17503_12_gram576_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram576_run8.bind (run row17503Orientation.signs 8 0x9183934242a1938121a032404298a0879276))).map Grid.toRows)
private def box17503_12_gram576_run16 : Option (Grid 11) := box17503_12_gram576_run16Rows.map Grid.ofRows
private theorem box17503_12_gram576_run16_eq : (box17503_12_gram576_run8.bind (run row17503Orientation.signs 8 0x9183934242a1938121a032404298a0879276)) = box17503_12_gram576_run16 := by decide +kernel

private def box17503_12_gram576_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram576_run16.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_12_gram576_run24 : Option (Grid 11) := box17503_12_gram576_run24Rows.map Grid.ofRows
private theorem box17503_12_gram576_run24_eq : (box17503_12_gram576_run16.bind (run row17503Orientation.signs 1 0x9183)) = box17503_12_gram576_run24 := by decide +kernel

private theorem box17503_12_gram576_run : box17503_12_gram575_left.bind (run row17503Orientation.signs 25 0x9183934242a1938121a032404298a0879276a285918392a172a142a1a9819781938182a021a070a8a2859184438184a082a0) = box17503_12_gram576_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9183934242a1938121a032404298a0879276a285918392a172a142a1a9819781938182a021a070a8a2859184438184a082a0 box17503_12_gram576_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9183934242a1938121a032404298a0879276a285918392a172a142a1a98197819381 box17503_12_gram576_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9183934242a1938121a032404298a0879276 box17503_12_gram576_run16_eq (box17503_12_gram576_run24_eq)))

def box17503_12_gram576 : Tree 11 := .close 25 0x9183934242a1938121a032404298a0879276a285918392a172a142a1a9819781938182a021a070a8a2859184438184a082a0
private theorem box17503_12_gram576_checked : box17503_12_gram576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram575_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram576_run (by decide +kernel)

private def box17503_12_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram575_right.bind (run row17503Orientation.signs 8 0x927697a4976274a192a17251a92121a051a8a0879276a2857285918487a184a1a08182a0a980))).map Grid.toRows)
private def box17503_12_gram577_run0 : Option (Grid 11) := box17503_12_gram577_run0Rows.map Grid.ofRows
private theorem box17503_12_gram577_run0_eq : (box17503_12_gram575_right.bind (run row17503Orientation.signs 8 0x927697a4976274a192a17251a92121a051a8a0879276a2857285918487a184a1a08182a0a980)) = box17503_12_gram577_run0 := by decide +kernel

private def box17503_12_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram577_run0.bind (run row17503Orientation.signs 8 0x927697a4976274a192a17251a92121a051a8a0879276))).map Grid.toRows)
private def box17503_12_gram577_run8 : Option (Grid 11) := box17503_12_gram577_run8Rows.map Grid.ofRows
private theorem box17503_12_gram577_run8_eq : (box17503_12_gram577_run0.bind (run row17503Orientation.signs 8 0x927697a4976274a192a17251a92121a051a8a0879276)) = box17503_12_gram577_run8 := by decide +kernel

private def box17503_12_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram577_run8.bind (run row17503Orientation.signs 3 0x927697a49762))).map Grid.toRows)
private def box17503_12_gram577_run16 : Option (Grid 11) := box17503_12_gram577_run16Rows.map Grid.ofRows
private theorem box17503_12_gram577_run16_eq : (box17503_12_gram577_run8.bind (run row17503Orientation.signs 3 0x927697a49762)) = box17503_12_gram577_run16 := by decide +kernel

private theorem box17503_12_gram577_run : box17503_12_gram575_right.bind (run row17503Orientation.signs 19 0x927697a4976274a192a17251a92121a051a8a0879276a2857285918487a184a1a08182a0a980) = box17503_12_gram577_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x927697a4976274a192a17251a92121a051a8a0879276a2857285918487a184a1a08182a0a980 box17503_12_gram577_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x927697a4976274a192a17251a92121a051a8a0879276 box17503_12_gram577_run8_eq (box17503_12_gram577_run16_eq))

def box17503_12_gram577 : Tree 11 := .close 19 0x927697a4976274a192a17251a92121a051a8a0879276a2857285918487a184a1a08182a0a980
private theorem box17503_12_gram577_checked : box17503_12_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram575_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram577_run (by decide +kernel)

def box17503_12_gram575 : Tree 11 := .split 36 0xa28582a0a285978182a0a285918382a0a285938182a0a0879183708387a140a1938174514251a08787a5918375a154a19381a251904151a8518353a870a8918487a384a1a381a371 8 10 (-63107408756384) box17503_12_gram576 box17503_12_gram577
private theorem box17503_12_gram575_checked : box17503_12_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram573_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram575_run box17503_12_gram575_left_eq box17503_12_gram575_right_eq box17503_12_gram576_checked box17503_12_gram577_checked

def box17503_12_gram573 : Tree 11 := .split 8 0x5183a081403153a8a083a38143818031 1 10 (87961694398547) box17503_12_gram574 box17503_12_gram575
private theorem box17503_12_gram573_checked : box17503_12_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram572_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram573_run box17503_12_gram573_left_eq box17503_12_gram573_right_eq box17503_12_gram574_checked box17503_12_gram575_checked

private def box17503_12_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram572_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_12_gram578_run0 : Option (Grid 11) := box17503_12_gram578_run0Rows.map Grid.ofRows
private theorem box17503_12_gram578_run0_eq : (box17503_12_gram572_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_12_gram578_run0 := by decide +kernel

private theorem box17503_12_gram578_run : box17503_12_gram572_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_12_gram578_run0 :=
  box17503_12_gram578_run0_eq

private def box17503_12_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram578_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram578_left : Option (Grid 11) := box17503_12_gram578_leftRows.map Grid.ofRows
private theorem box17503_12_gram578_left_eq : splitChild? row17503Orientation.signs box17503_12_gram578_run0 0 0 1 10 (87961694398547) false = box17503_12_gram578_left := by decide +kernel

private def box17503_12_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram578_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram578_right : Option (Grid 11) := box17503_12_gram578_rightRows.map Grid.ofRows
private theorem box17503_12_gram578_right_eq : splitChild? row17503Orientation.signs box17503_12_gram578_run0 0 0 1 10 (87961694398547) true = box17503_12_gram578_right := by decide +kernel

private theorem box17503_12_gram579_run : box17503_12_gram578_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram578_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram578_left

private def box17503_12_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram578_left 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram579_left : Option (Grid 11) := box17503_12_gram579_leftRows.map Grid.ofRows
private theorem box17503_12_gram579_left_eq : splitChild? row17503Orientation.signs box17503_12_gram578_left 0 0 8 10 (-63107408756384) false = box17503_12_gram579_left := by decide +kernel

private def box17503_12_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram578_left 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram579_right : Option (Grid 11) := box17503_12_gram579_rightRows.map Grid.ofRows
private theorem box17503_12_gram579_right_eq : splitChild? row17503Orientation.signs box17503_12_gram578_left 0 0 8 10 (-63107408756384) true = box17503_12_gram579_right := by decide +kernel

private def box17503_12_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram579_left.bind (run row17503Orientation.signs 8 0x75a8a0879183708387a187a575a1a25151a8))).map Grid.toRows)
private def box17503_12_gram580_run0 : Option (Grid 11) := box17503_12_gram580_run0Rows.map Grid.ofRows
private theorem box17503_12_gram580_run0_eq : (box17503_12_gram579_left.bind (run row17503Orientation.signs 8 0x75a8a0879183708387a187a575a1a25151a8)) = box17503_12_gram580_run0 := by decide +kernel

private def box17503_12_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram580_run0.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_12_gram580_run8 : Option (Grid 11) := box17503_12_gram580_run8Rows.map Grid.ofRows
private theorem box17503_12_gram580_run8_eq : (box17503_12_gram580_run0.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_12_gram580_run8 := by decide +kernel

private theorem box17503_12_gram580_run : box17503_12_gram579_left.bind (run row17503Orientation.signs 9 0x75a8a0879183708387a187a575a1a25151a8) = box17503_12_gram580_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a8a0879183708387a187a575a1a25151a8 box17503_12_gram580_run0_eq (box17503_12_gram580_run8_eq)

private def box17503_12_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram580_run8 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram580_left : Option (Grid 11) := box17503_12_gram580_leftRows.map Grid.ofRows
private theorem box17503_12_gram580_left_eq : splitChild? row17503Orientation.signs box17503_12_gram580_run8 0 0 1 8 (187740317091245) false = box17503_12_gram580_left := by decide +kernel

private def box17503_12_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram580_run8 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram580_right : Option (Grid 11) := box17503_12_gram580_rightRows.map Grid.ofRows
private theorem box17503_12_gram580_right_eq : splitChild? row17503Orientation.signs box17503_12_gram580_run8 0 0 1 8 (187740317091245) true = box17503_12_gram580_right := by decide +kernel

private def box17503_12_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram580_left.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121305120321021a992769183954397a154a192a1a981978193814381a2517251215075a851a850a8a0879184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_12_gram581_run0 : Option (Grid 11) := box17503_12_gram581_run0Rows.map Grid.ofRows
private theorem box17503_12_gram581_run0_eq : (box17503_12_gram580_left.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121305120321021a992769183954397a154a192a1a981978193814381a2517251215075a851a850a8a0879184918387a184a19381a0818031)) = box17503_12_gram581_run0 := by decide +kernel

private def box17503_12_gram581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram581_run0.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121305120321021a992769183954397a154a192a1a981978193814381a2517251215075a851a850a8))).map Grid.toRows)
private def box17503_12_gram581_run8 : Option (Grid 11) := box17503_12_gram581_run8Rows.map Grid.ofRows
private theorem box17503_12_gram581_run8_eq : (box17503_12_gram581_run0.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121305120321021a992769183954397a154a192a1a981978193814381a2517251215075a851a850a8)) = box17503_12_gram581_run8 := by decide +kernel

private def box17503_12_gram581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram581_run8.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121305120321021a992769183954397a154a192a1a9819781))).map Grid.toRows)
private def box17503_12_gram581_run16 : Option (Grid 11) := box17503_12_gram581_run16Rows.map Grid.ofRows
private theorem box17503_12_gram581_run16_eq : (box17503_12_gram581_run8.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121305120321021a992769183954397a154a192a1a9819781)) = box17503_12_gram581_run16 := by decide +kernel

private def box17503_12_gram581_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram581_run16.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121305120321021a9))).map Grid.toRows)
private def box17503_12_gram581_run24 : Option (Grid 11) := box17503_12_gram581_run24Rows.map Grid.ofRows
private theorem box17503_12_gram581_run24_eq : (box17503_12_gram581_run16.bind (run row17503Orientation.signs 8 0xa291a951a251a921952121305120321021a9)) = box17503_12_gram581_run24 := by decide +kernel

private def box17503_12_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram581_run24.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_12_gram581_run32 : Option (Grid 11) := box17503_12_gram581_run32Rows.map Grid.ofRows
private theorem box17503_12_gram581_run32_eq : (box17503_12_gram581_run24.bind (run row17503Orientation.signs 1 0xa291)) = box17503_12_gram581_run32 := by decide +kernel

private theorem box17503_12_gram581_run : box17503_12_gram580_left.bind (run row17503Orientation.signs 33 0xa291a951a251a921952121305120321021a992769183954397a154a192a1a981978193814381a2517251215075a851a850a8a0879184918387a184a19381a0818031) = box17503_12_gram581_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa291a951a251a921952121305120321021a992769183954397a154a192a1a981978193814381a2517251215075a851a850a8a0879184918387a184a19381a0818031 box17503_12_gram581_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa291a951a251a921952121305120321021a992769183954397a154a192a1a981978193814381a2517251215075a851a850a8 box17503_12_gram581_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a951a251a921952121305120321021a992769183954397a154a192a1a9819781 box17503_12_gram581_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a951a251a921952121305120321021a9 box17503_12_gram581_run24_eq (box17503_12_gram581_run32_eq))))

def box17503_12_gram581 : Tree 11 := .close 33 0xa291a951a251a921952121305120321021a992769183954397a154a192a1a981978193814381a2517251215075a851a850a8a0879184918387a184a19381a0818031
private theorem box17503_12_gram581_checked : box17503_12_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram580_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram581_run (by decide +kernel)

private def box17503_12_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram580_right.bind (run row17503Orientation.signs 8 0x9184849391839342324042989276978542a19571725182a021a072969785a2859543976292a1725182a021a053a89276a2857251a32182a021a0a285425182a0a285a94182a0a285918382a0a285938475a154a14381408182a051a8918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram582_run0 : Option (Grid 11) := box17503_12_gram582_run0Rows.map Grid.ofRows
private theorem box17503_12_gram582_run0_eq : (box17503_12_gram580_right.bind (run row17503Orientation.signs 8 0x9184849391839342324042989276978542a19571725182a021a072969785a2859543976292a1725182a021a053a89276a2857251a32182a021a0a285425182a0a285a94182a0a285918382a0a285938475a154a14381408182a051a8918484a1a0818031)) = box17503_12_gram582_run0 := by decide +kernel

private def box17503_12_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram582_run0.bind (run row17503Orientation.signs 8 0x9184849391839342324042989276978542a19571725182a021a072969785a2859543976292a1725182a021a053a89276a2857251a32182a021a0a285425182a0a285a94182a0a285918382a0a285938475a154a1))).map Grid.toRows)
private def box17503_12_gram582_run8 : Option (Grid 11) := box17503_12_gram582_run8Rows.map Grid.ofRows
private theorem box17503_12_gram582_run8_eq : (box17503_12_gram582_run0.bind (run row17503Orientation.signs 8 0x9184849391839342324042989276978542a19571725182a021a072969785a2859543976292a1725182a021a053a89276a2857251a32182a021a0a285425182a0a285a94182a0a285918382a0a285938475a154a1)) = box17503_12_gram582_run8 := by decide +kernel

private def box17503_12_gram582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram582_run8.bind (run row17503Orientation.signs 8 0x9184849391839342324042989276978542a19571725182a021a072969785a2859543976292a1725182a021a053a89276a2857251a32182a021a0a285425182a0a285a941))).map Grid.toRows)
private def box17503_12_gram582_run16 : Option (Grid 11) := box17503_12_gram582_run16Rows.map Grid.ofRows
private theorem box17503_12_gram582_run16_eq : (box17503_12_gram582_run8.bind (run row17503Orientation.signs 8 0x9184849391839342324042989276978542a19571725182a021a072969785a2859543976292a1725182a021a053a89276a2857251a32182a021a0a285425182a0a285a941)) = box17503_12_gram582_run16 := by decide +kernel

private def box17503_12_gram582_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram582_run16.bind (run row17503Orientation.signs 8 0x9184849391839342324042989276978542a19571725182a021a072969785a2859543976292a1725182a021a053a89276a2857251))).map Grid.toRows)
private def box17503_12_gram582_run24 : Option (Grid 11) := box17503_12_gram582_run24Rows.map Grid.ofRows
private theorem box17503_12_gram582_run24_eq : (box17503_12_gram582_run16.bind (run row17503Orientation.signs 8 0x9184849391839342324042989276978542a19571725182a021a072969785a2859543976292a1725182a021a053a89276a2857251)) = box17503_12_gram582_run24 := by decide +kernel

private def box17503_12_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram582_run24.bind (run row17503Orientation.signs 8 0x9184849391839342324042989276978542a19571725182a021a072969785a28595439762))).map Grid.toRows)
private def box17503_12_gram582_run32 : Option (Grid 11) := box17503_12_gram582_run32Rows.map Grid.ofRows
private theorem box17503_12_gram582_run32_eq : (box17503_12_gram582_run24.bind (run row17503Orientation.signs 8 0x9184849391839342324042989276978542a19571725182a021a072969785a28595439762)) = box17503_12_gram582_run32 := by decide +kernel

private def box17503_12_gram582_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram582_run32.bind (run row17503Orientation.signs 8 0x9184849391839342324042989276978542a19571))).map Grid.toRows)
private def box17503_12_gram582_run40 : Option (Grid 11) := box17503_12_gram582_run40Rows.map Grid.ofRows
private theorem box17503_12_gram582_run40_eq : (box17503_12_gram582_run32.bind (run row17503Orientation.signs 8 0x9184849391839342324042989276978542a19571)) = box17503_12_gram582_run40 := by decide +kernel

private def box17503_12_gram582_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram582_run40.bind (run row17503Orientation.signs 2 0x91848493))).map Grid.toRows)
private def box17503_12_gram582_run48 : Option (Grid 11) := box17503_12_gram582_run48Rows.map Grid.ofRows
private theorem box17503_12_gram582_run48_eq : (box17503_12_gram582_run40.bind (run row17503Orientation.signs 2 0x91848493)) = box17503_12_gram582_run48 := by decide +kernel

private theorem box17503_12_gram582_run : box17503_12_gram580_right.bind (run row17503Orientation.signs 50 0x9184849391839342324042989276978542a19571725182a021a072969785a2859543976292a1725182a021a053a89276a2857251a32182a021a0a285425182a0a285a94182a0a285918382a0a285938475a154a14381408182a051a8918484a1a0818031) = box17503_12_gram582_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x9184849391839342324042989276978542a19571725182a021a072969785a2859543976292a1725182a021a053a89276a2857251a32182a021a0a285425182a0a285a94182a0a285918382a0a285938475a154a14381408182a051a8918484a1a0818031 box17503_12_gram582_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x9184849391839342324042989276978542a19571725182a021a072969785a2859543976292a1725182a021a053a89276a2857251a32182a021a0a285425182a0a285a94182a0a285918382a0a285938475a154a1 box17503_12_gram582_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x9184849391839342324042989276978542a19571725182a021a072969785a2859543976292a1725182a021a053a89276a2857251a32182a021a0a285425182a0a285a941 box17503_12_gram582_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x9184849391839342324042989276978542a19571725182a021a072969785a2859543976292a1725182a021a053a89276a2857251 box17503_12_gram582_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x9184849391839342324042989276978542a19571725182a021a072969785a28595439762 box17503_12_gram582_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x9184849391839342324042989276978542a19571 box17503_12_gram582_run40_eq (box17503_12_gram582_run48_eq))))))

def box17503_12_gram582 : Tree 11 := .close 50 0x9184849391839342324042989276978542a19571725182a021a072969785a2859543976292a1725182a021a053a89276a2857251a32182a021a0a285425182a0a285a94182a0a285918382a0a285938475a154a14381408182a051a8918484a1a0818031
private theorem box17503_12_gram582_checked : box17503_12_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram580_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram582_run (by decide +kernel)

def box17503_12_gram580 : Tree 11 := .split 9 0x75a8a0879183708387a187a575a1a25151a8 1 8 (187740317091245) box17503_12_gram581 box17503_12_gram582
private theorem box17503_12_gram580_checked : box17503_12_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram579_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram580_run box17503_12_gram580_left_eq box17503_12_gram580_right_eq box17503_12_gram581_checked box17503_12_gram582_checked

private def box17503_12_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram579_right.bind (run row17503Orientation.signs 8 0xa0879183708387a187a575a151a8918484a1a081))).map Grid.toRows)
private def box17503_12_gram583_run0 : Option (Grid 11) := box17503_12_gram583_run0Rows.map Grid.ofRows
private theorem box17503_12_gram583_run0_eq : (box17503_12_gram579_right.bind (run row17503Orientation.signs 8 0xa0879183708387a187a575a151a8918484a1a081)) = box17503_12_gram583_run0 := by decide +kernel

private def box17503_12_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram583_run0.bind (run row17503Orientation.signs 2 0xa0879183))).map Grid.toRows)
private def box17503_12_gram583_run8 : Option (Grid 11) := box17503_12_gram583_run8Rows.map Grid.ofRows
private theorem box17503_12_gram583_run8_eq : (box17503_12_gram583_run0.bind (run row17503Orientation.signs 2 0xa0879183)) = box17503_12_gram583_run8 := by decide +kernel

private theorem box17503_12_gram583_run : box17503_12_gram579_right.bind (run row17503Orientation.signs 10 0xa0879183708387a187a575a151a8918484a1a081) = box17503_12_gram583_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa0879183708387a187a575a151a8918484a1a081 box17503_12_gram583_run0_eq (box17503_12_gram583_run8_eq)

private def box17503_12_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram583_run8 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram583_left : Option (Grid 11) := box17503_12_gram583_leftRows.map Grid.ofRows
private theorem box17503_12_gram583_left_eq : splitChild? row17503Orientation.signs box17503_12_gram583_run8 0 0 1 8 (187740317091245) false = box17503_12_gram583_left := by decide +kernel

private def box17503_12_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram583_run8 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram583_right : Option (Grid 11) := box17503_12_gram583_rightRows.map Grid.ofRows
private theorem box17503_12_gram583_right_eq : splitChild? row17503Orientation.signs box17503_12_gram583_run8 0 0 1 8 (187740317091245) true = box17503_12_gram583_right := by decide +kernel

private def box17503_12_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram583_left.bind (run row17503Orientation.signs 8 0x21a921a77296927692a1a9819781a2517251215071a851a850a8a0879184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_12_gram584_run0 : Option (Grid 11) := box17503_12_gram584_run0Rows.map Grid.ofRows
private theorem box17503_12_gram584_run0_eq : (box17503_12_gram583_left.bind (run row17503Orientation.signs 8 0x21a921a77296927692a1a9819781a2517251215071a851a850a8a0879184918387a184a19381a0818031)) = box17503_12_gram584_run0 := by decide +kernel

private def box17503_12_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram584_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927692a1a9819781a2517251215071a851a850a8))).map Grid.toRows)
private def box17503_12_gram584_run8 : Option (Grid 11) := box17503_12_gram584_run8Rows.map Grid.ofRows
private theorem box17503_12_gram584_run8_eq : (box17503_12_gram584_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927692a1a9819781a2517251215071a851a850a8)) = box17503_12_gram584_run8 := by decide +kernel

private def box17503_12_gram584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram584_run8.bind (run row17503Orientation.signs 5 0x21a921a77296927692a1))).map Grid.toRows)
private def box17503_12_gram584_run16 : Option (Grid 11) := box17503_12_gram584_run16Rows.map Grid.ofRows
private theorem box17503_12_gram584_run16_eq : (box17503_12_gram584_run8.bind (run row17503Orientation.signs 5 0x21a921a77296927692a1)) = box17503_12_gram584_run16 := by decide +kernel

private theorem box17503_12_gram584_run : box17503_12_gram583_left.bind (run row17503Orientation.signs 21 0x21a921a77296927692a1a9819781a2517251215071a851a850a8a0879184918387a184a19381a0818031) = box17503_12_gram584_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a921a77296927692a1a9819781a2517251215071a851a850a8a0879184918387a184a19381a0818031 box17503_12_gram584_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a921a77296927692a1a9819781a2517251215071a851a850a8 box17503_12_gram584_run8_eq (box17503_12_gram584_run16_eq))

def box17503_12_gram584 : Tree 11 := .close 21 0x21a921a77296927692a1a9819781a2517251215071a851a850a8a0879184918387a184a19381a0818031
private theorem box17503_12_gram584_checked : box17503_12_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram583_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram584_run (by decide +kernel)

private def box17503_12_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram583_right.bind (run row17503Orientation.signs 8 0x8051502121a0512021a99276a285728597a19781a94182a0918375a19381a251215051a850a89184918384a19381a0818031))).map Grid.toRows)
private def box17503_12_gram585_run0 : Option (Grid 11) := box17503_12_gram585_run0Rows.map Grid.ofRows
private theorem box17503_12_gram585_run0_eq : (box17503_12_gram583_right.bind (run row17503Orientation.signs 8 0x8051502121a0512021a99276a285728597a19781a94182a0918375a19381a251215051a850a89184918384a19381a0818031)) = box17503_12_gram585_run0 := by decide +kernel

private def box17503_12_gram585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram585_run0.bind (run row17503Orientation.signs 8 0x8051502121a0512021a99276a285728597a19781a94182a0918375a19381a2512150))).map Grid.toRows)
private def box17503_12_gram585_run8 : Option (Grid 11) := box17503_12_gram585_run8Rows.map Grid.ofRows
private theorem box17503_12_gram585_run8_eq : (box17503_12_gram585_run0.bind (run row17503Orientation.signs 8 0x8051502121a0512021a99276a285728597a19781a94182a0918375a19381a2512150)) = box17503_12_gram585_run8 := by decide +kernel

private def box17503_12_gram585_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram585_run8.bind (run row17503Orientation.signs 8 0x8051502121a0512021a99276a285728597a1))).map Grid.toRows)
private def box17503_12_gram585_run16 : Option (Grid 11) := box17503_12_gram585_run16Rows.map Grid.ofRows
private theorem box17503_12_gram585_run16_eq : (box17503_12_gram585_run8.bind (run row17503Orientation.signs 8 0x8051502121a0512021a99276a285728597a1)) = box17503_12_gram585_run16 := by decide +kernel

private def box17503_12_gram585_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram585_run16.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_12_gram585_run24 : Option (Grid 11) := box17503_12_gram585_run24Rows.map Grid.ofRows
private theorem box17503_12_gram585_run24_eq : (box17503_12_gram585_run16.bind (run row17503Orientation.signs 1 0x8051)) = box17503_12_gram585_run24 := by decide +kernel

private theorem box17503_12_gram585_run : box17503_12_gram583_right.bind (run row17503Orientation.signs 25 0x8051502121a0512021a99276a285728597a19781a94182a0918375a19381a251215051a850a89184918384a19381a0818031) = box17503_12_gram585_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8051502121a0512021a99276a285728597a19781a94182a0918375a19381a251215051a850a89184918384a19381a0818031 box17503_12_gram585_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8051502121a0512021a99276a285728597a19781a94182a0918375a19381a2512150 box17503_12_gram585_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8051502121a0512021a99276a285728597a1 box17503_12_gram585_run16_eq (box17503_12_gram585_run24_eq)))

def box17503_12_gram585 : Tree 11 := .close 25 0x8051502121a0512021a99276a285728597a19781a94182a0918375a19381a251215051a850a89184918384a19381a0818031
private theorem box17503_12_gram585_checked : box17503_12_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram583_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram585_run (by decide +kernel)

def box17503_12_gram583 : Tree 11 := .split 10 0xa0879183708387a187a575a151a8918484a1a081 1 8 (187740317091245) box17503_12_gram584 box17503_12_gram585
private theorem box17503_12_gram583_checked : box17503_12_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram579_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram583_run box17503_12_gram583_left_eq box17503_12_gram583_right_eq box17503_12_gram584_checked box17503_12_gram585_checked

def box17503_12_gram579 : Tree 11 := .split 0 0x0 8 10 (-63107408756384) box17503_12_gram580 box17503_12_gram583
private theorem box17503_12_gram579_checked : box17503_12_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram578_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram579_run box17503_12_gram579_left_eq box17503_12_gram579_right_eq box17503_12_gram580_checked box17503_12_gram583_checked

private def box17503_12_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram578_right.bind (run row17503Orientation.signs 3 0x51a4a083a381))).map Grid.toRows)
private def box17503_12_gram586_run0 : Option (Grid 11) := box17503_12_gram586_run0Rows.map Grid.ofRows
private theorem box17503_12_gram586_run0_eq : (box17503_12_gram578_right.bind (run row17503Orientation.signs 3 0x51a4a083a381)) = box17503_12_gram586_run0 := by decide +kernel

private theorem box17503_12_gram586_run : box17503_12_gram578_right.bind (run row17503Orientation.signs 3 0x51a4a083a381) = box17503_12_gram586_run0 :=
  box17503_12_gram586_run0_eq

private def box17503_12_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram586_run0 0 0 8 10 (-63107408756384) false).map Grid.toRows)
private def box17503_12_gram586_left : Option (Grid 11) := box17503_12_gram586_leftRows.map Grid.ofRows
private theorem box17503_12_gram586_left_eq : splitChild? row17503Orientation.signs box17503_12_gram586_run0 0 0 8 10 (-63107408756384) false = box17503_12_gram586_left := by decide +kernel

private def box17503_12_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram586_run0 0 0 8 10 (-63107408756384) true).map Grid.toRows)
private def box17503_12_gram586_right : Option (Grid 11) := box17503_12_gram586_rightRows.map Grid.ofRows
private theorem box17503_12_gram586_right_eq : splitChild? row17503Orientation.signs box17503_12_gram586_run0 0 0 8 10 (-63107408756384) true = box17503_12_gram586_right := by decide +kernel

private def box17503_12_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram586_left.bind (run row17503Orientation.signs 4 0x87a575a191a851a8))).map Grid.toRows)
private def box17503_12_gram587_run0 : Option (Grid 11) := box17503_12_gram587_run0Rows.map Grid.ofRows
private theorem box17503_12_gram587_run0_eq : (box17503_12_gram586_left.bind (run row17503Orientation.signs 4 0x87a575a191a851a8)) = box17503_12_gram587_run0 := by decide +kernel

private theorem box17503_12_gram587_run : box17503_12_gram586_left.bind (run row17503Orientation.signs 4 0x87a575a191a851a8) = box17503_12_gram587_run0 :=
  box17503_12_gram587_run0_eq

private def box17503_12_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram587_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram587_left : Option (Grid 11) := box17503_12_gram587_leftRows.map Grid.ofRows
private theorem box17503_12_gram587_left_eq : splitChild? row17503Orientation.signs box17503_12_gram587_run0 0 0 1 8 (187740317091245) false = box17503_12_gram587_left := by decide +kernel

private def box17503_12_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram587_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram587_right : Option (Grid 11) := box17503_12_gram587_rightRows.map Grid.ofRows
private theorem box17503_12_gram587_right_eq : splitChild? row17503Orientation.signs box17503_12_gram587_run0 0 0 1 8 (187740317091245) true = box17503_12_gram587_right := by decide +kernel

private def box17503_12_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram587_left.bind (run row17503Orientation.signs 8 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a28592859183954397819381725182a021a0a2859183938182a09084918375a154a1a981938143814081a2519031215053a851a870a850a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram588_run0 : Option (Grid 11) := box17503_12_gram588_run0Rows.map Grid.ofRows
private theorem box17503_12_gram588_run0_eq : (box17503_12_gram587_left.bind (run row17503Orientation.signs 8 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a28592859183954397819381725182a021a0a2859183938182a09084918375a154a1a981938143814081a2519031215053a851a870a850a89184918387a184a1a3819381a0818031)) = box17503_12_gram588_run0 := by decide +kernel

private def box17503_12_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram588_run0.bind (run row17503Orientation.signs 8 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a28592859183954397819381725182a021a0a2859183938182a09084918375a154a1a981938143814081a2519031215053a851a870a850a8))).map Grid.toRows)
private def box17503_12_gram588_run8 : Option (Grid 11) := box17503_12_gram588_run8Rows.map Grid.ofRows
private theorem box17503_12_gram588_run8_eq : (box17503_12_gram588_run0.bind (run row17503Orientation.signs 8 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a28592859183954397819381725182a021a0a2859183938182a09084918375a154a1a981938143814081a2519031215053a851a870a850a8)) = box17503_12_gram588_run8 := by decide +kernel

private def box17503_12_gram588_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram588_run8.bind (run row17503Orientation.signs 8 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a28592859183954397819381725182a021a0a2859183938182a09084918375a154a1a98193814381))).map Grid.toRows)
private def box17503_12_gram588_run16 : Option (Grid 11) := box17503_12_gram588_run16Rows.map Grid.ofRows
private theorem box17503_12_gram588_run16_eq : (box17503_12_gram588_run8.bind (run row17503Orientation.signs 8 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a28592859183954397819381725182a021a0a2859183938182a09084918375a154a1a98193814381)) = box17503_12_gram588_run16 := by decide +kernel

private def box17503_12_gram588_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram588_run16.bind (run row17503Orientation.signs 8 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a28592859183954397819381725182a021a0a28591839381))).map Grid.toRows)
private def box17503_12_gram588_run24 : Option (Grid 11) := box17503_12_gram588_run24Rows.map Grid.ofRows
private theorem box17503_12_gram588_run24_eq : (box17503_12_gram588_run16.bind (run row17503Orientation.signs 8 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a28592859183954397819381725182a021a0a28591839381)) = box17503_12_gram588_run24 := by decide +kernel

private def box17503_12_gram588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram588_run24.bind (run row17503Orientation.signs 8 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a285928591839543))).map Grid.toRows)
private def box17503_12_gram588_run32 : Option (Grid 11) := box17503_12_gram588_run32Rows.map Grid.ofRows
private theorem box17503_12_gram588_run32_eq : (box17503_12_gram588_run24.bind (run row17503Orientation.signs 8 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a285928591839543)) = box17503_12_gram588_run32 := by decide +kernel

private def box17503_12_gram588_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram588_run32.bind (run row17503Orientation.signs 8 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a1978172514251))).map Grid.toRows)
private def box17503_12_gram588_run40 : Option (Grid 11) := box17503_12_gram588_run40Rows.map Grid.ofRows
private theorem box17503_12_gram588_run40_eq : (box17503_12_gram588_run32.bind (run row17503Orientation.signs 8 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a1978172514251)) = box17503_12_gram588_run40 := by decide +kernel

private def box17503_12_gram588_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram588_run40.bind (run row17503Orientation.signs 8 0x9052504292a190a1a291a971957121a09780a940a92042989276))).map Grid.toRows)
private def box17503_12_gram588_run48 : Option (Grid 11) := box17503_12_gram588_run48Rows.map Grid.ofRows
private theorem box17503_12_gram588_run48_eq : (box17503_12_gram588_run40.bind (run row17503Orientation.signs 8 0x9052504292a190a1a291a971957121a09780a940a92042989276)) = box17503_12_gram588_run48 := by decide +kernel

private def box17503_12_gram588_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram588_run48.bind (run row17503Orientation.signs 5 0x9052504292a190a1a291))).map Grid.toRows)
private def box17503_12_gram588_run56 : Option (Grid 11) := box17503_12_gram588_run56Rows.map Grid.ofRows
private theorem box17503_12_gram588_run56_eq : (box17503_12_gram588_run48.bind (run row17503Orientation.signs 5 0x9052504292a190a1a291)) = box17503_12_gram588_run56 := by decide +kernel

private theorem box17503_12_gram588_run : box17503_12_gram587_left.bind (run row17503Orientation.signs 61 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a28592859183954397819381725182a021a0a2859183938182a09084918375a154a1a981938143814081a2519031215053a851a870a850a89184918387a184a1a3819381a0818031) = box17503_12_gram588_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a28592859183954397819381725182a021a0a2859183938182a09084918375a154a1a981938143814081a2519031215053a851a870a850a89184918387a184a1a3819381a0818031 box17503_12_gram588_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a28592859183954397819381725182a021a0a2859183938182a09084918375a154a1a981938143814081a2519031215053a851a870a850a8 box17503_12_gram588_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a28592859183954397819381725182a021a0a2859183938182a09084918375a154a1a98193814381 box17503_12_gram588_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a28592859183954397819381725182a021a0a28591839381 box17503_12_gram588_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a285928591839543 box17503_12_gram588_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a1978172514251 box17503_12_gram588_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x9052504292a190a1a291a971957121a09780a940a92042989276 box17503_12_gram588_run48_eq (box17503_12_gram588_run56_eq)))))))

def box17503_12_gram588 : Tree 11 := .close 61 0x9052504292a190a1a291a971957121a09780a940a92042989276a28591729762905292a197817251425182a021a072969276a28592859183954397819381725182a021a0a2859183938182a09084918375a154a1a981938143814081a2519031215053a851a870a850a89184918387a184a1a3819381a0818031
private theorem box17503_12_gram588_checked : box17503_12_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram587_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram588_run (by decide +kernel)

private def box17503_12_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram587_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251215091a851a850a8a0818031))).map Grid.toRows)
private def box17503_12_gram589_run0 : Option (Grid 11) := box17503_12_gram589_run0Rows.map Grid.ofRows
private theorem box17503_12_gram589_run0_eq : (box17503_12_gram587_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a251215091a851a850a8a0818031)) = box17503_12_gram589_run0 := by decide +kernel

private def box17503_12_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram589_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram589_run8 : Option (Grid 11) := box17503_12_gram589_run8Rows.map Grid.ofRows
private theorem box17503_12_gram589_run8_eq : (box17503_12_gram589_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_12_gram589_run8 := by decide +kernel

private theorem box17503_12_gram589_run : box17503_12_gram587_right.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a0a28582a0a251215091a851a850a8a0818031) = box17503_12_gram589_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a0a251215091a851a850a8a0818031 box17503_12_gram589_run0_eq (box17503_12_gram589_run8_eq)

private def box17503_12_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram589_run8 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram589_left : Option (Grid 11) := box17503_12_gram589_leftRows.map Grid.ofRows
private theorem box17503_12_gram589_left_eq : splitChild? row17503Orientation.signs box17503_12_gram589_run8 0 0 1 10 (94175265809088) false = box17503_12_gram589_left := by decide +kernel

private def box17503_12_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram589_run8 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram589_right : Option (Grid 11) := box17503_12_gram589_rightRows.map Grid.ofRows
private theorem box17503_12_gram589_right_eq : splitChild? row17503Orientation.signs box17503_12_gram589_run8 0 0 1 10 (94175265809088) true = box17503_12_gram589_right := by decide +kernel

private def box17503_12_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram589_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a051a8918475a184a1))).map Grid.toRows)
private def box17503_12_gram590_run0 : Option (Grid 11) := box17503_12_gram590_run0Rows.map Grid.ofRows
private theorem box17503_12_gram590_run0_eq : (box17503_12_gram589_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2517251a94121a051a8918475a184a1)) = box17503_12_gram590_run0 := by decide +kernel

private def box17503_12_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram590_run0.bind (run row17503Orientation.signs 3 0x927697a192a1))).map Grid.toRows)
private def box17503_12_gram590_run8 : Option (Grid 11) := box17503_12_gram590_run8Rows.map Grid.ofRows
private theorem box17503_12_gram590_run8_eq : (box17503_12_gram590_run0.bind (run row17503Orientation.signs 3 0x927697a192a1)) = box17503_12_gram590_run8 := by decide +kernel

private theorem box17503_12_gram590_run : box17503_12_gram589_left.bind (run row17503Orientation.signs 11 0x927697a192a1a2517251a94121a051a8918475a184a1) = box17503_12_gram590_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927697a192a1a2517251a94121a051a8918475a184a1 box17503_12_gram590_run0_eq (box17503_12_gram590_run8_eq)

def box17503_12_gram590 : Tree 11 := .close 11 0x927697a192a1a2517251a94121a051a8918475a184a1
private theorem box17503_12_gram590_checked : box17503_12_gram590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram589_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram590_run (by decide +kernel)

private def box17503_12_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram589_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a851a8a285918475a184a1a08182a0))).map Grid.toRows)
private def box17503_12_gram591_run0 : Option (Grid 11) := box17503_12_gram591_run0Rows.map Grid.ofRows
private theorem box17503_12_gram591_run0_eq : (box17503_12_gram589_right.bind (run row17503Orientation.signs 8 0x927697a192a17251a94121a091a851a8a285918475a184a1a08182a0)) = box17503_12_gram591_run0 := by decide +kernel

private def box17503_12_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram591_run0.bind (run row17503Orientation.signs 6 0x927697a192a17251a94121a0))).map Grid.toRows)
private def box17503_12_gram591_run8 : Option (Grid 11) := box17503_12_gram591_run8Rows.map Grid.ofRows
private theorem box17503_12_gram591_run8_eq : (box17503_12_gram591_run0.bind (run row17503Orientation.signs 6 0x927697a192a17251a94121a0)) = box17503_12_gram591_run8 := by decide +kernel

private theorem box17503_12_gram591_run : box17503_12_gram589_right.bind (run row17503Orientation.signs 14 0x927697a192a17251a94121a091a851a8a285918475a184a1a08182a0) = box17503_12_gram591_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a17251a94121a091a851a8a285918475a184a1a08182a0 box17503_12_gram591_run0_eq (box17503_12_gram591_run8_eq)

def box17503_12_gram591 : Tree 11 := .close 14 0x927697a192a17251a94121a091a851a8a285918475a184a1a08182a0
private theorem box17503_12_gram591_checked : box17503_12_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram589_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram591_run (by decide +kernel)

def box17503_12_gram589 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a0a28582a0a251215091a851a850a8a0818031 1 10 (94175265809088) box17503_12_gram590 box17503_12_gram591
private theorem box17503_12_gram589_checked : box17503_12_gram589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram587_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram589_run box17503_12_gram589_left_eq box17503_12_gram589_right_eq box17503_12_gram590_checked box17503_12_gram591_checked

def box17503_12_gram587 : Tree 11 := .split 4 0x87a575a191a851a8 1 8 (187740317091245) box17503_12_gram588 box17503_12_gram589
private theorem box17503_12_gram587_checked : box17503_12_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram586_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram587_run box17503_12_gram587_left_eq box17503_12_gram587_right_eq box17503_12_gram588_checked box17503_12_gram589_checked

private def box17503_12_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram586_right.bind (run row17503Orientation.signs 8 0x745187a575a154a151a89184918384a1))).map Grid.toRows)
private def box17503_12_gram592_run0 : Option (Grid 11) := box17503_12_gram592_run0Rows.map Grid.ofRows
private theorem box17503_12_gram592_run0_eq : (box17503_12_gram586_right.bind (run row17503Orientation.signs 8 0x745187a575a154a151a89184918384a1)) = box17503_12_gram592_run0 := by decide +kernel

private theorem box17503_12_gram592_run : box17503_12_gram586_right.bind (run row17503Orientation.signs 8 0x745187a575a154a151a89184918384a1) = box17503_12_gram592_run0 :=
  box17503_12_gram592_run0_eq

private def box17503_12_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram592_run0 0 0 1 8 (187740317091245) false).map Grid.toRows)
private def box17503_12_gram592_left : Option (Grid 11) := box17503_12_gram592_leftRows.map Grid.ofRows
private theorem box17503_12_gram592_left_eq : splitChild? row17503Orientation.signs box17503_12_gram592_run0 0 0 1 8 (187740317091245) false = box17503_12_gram592_left := by decide +kernel

private def box17503_12_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram592_run0 0 0 1 8 (187740317091245) true).map Grid.toRows)
private def box17503_12_gram592_right : Option (Grid 11) := box17503_12_gram592_rightRows.map Grid.ofRows
private theorem box17503_12_gram592_right_eq : splitChild? row17503Orientation.signs box17503_12_gram592_run0 0 0 1 8 (187740317091245) true = box17503_12_gram592_right := by decide +kernel

private def box17503_12_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram592_left.bind (run row17503Orientation.signs 8 0x8051502121305120321021a99276a285728597a19781a94182a0918375a19381a251215075a851a850a8a08791849183708387a184a19381a0818031))).map Grid.toRows)
private def box17503_12_gram593_run0 : Option (Grid 11) := box17503_12_gram593_run0Rows.map Grid.ofRows
private theorem box17503_12_gram593_run0_eq : (box17503_12_gram592_left.bind (run row17503Orientation.signs 8 0x8051502121305120321021a99276a285728597a19781a94182a0918375a19381a251215075a851a850a8a08791849183708387a184a19381a0818031)) = box17503_12_gram593_run0 := by decide +kernel

private def box17503_12_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram593_run0.bind (run row17503Orientation.signs 8 0x8051502121305120321021a99276a285728597a19781a94182a0918375a19381a251215075a851a850a8a087))).map Grid.toRows)
private def box17503_12_gram593_run8 : Option (Grid 11) := box17503_12_gram593_run8Rows.map Grid.ofRows
private theorem box17503_12_gram593_run8_eq : (box17503_12_gram593_run0.bind (run row17503Orientation.signs 8 0x8051502121305120321021a99276a285728597a19781a94182a0918375a19381a251215075a851a850a8a087)) = box17503_12_gram593_run8 := by decide +kernel

private def box17503_12_gram593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram593_run8.bind (run row17503Orientation.signs 8 0x8051502121305120321021a99276a285728597a19781a94182a09183))).map Grid.toRows)
private def box17503_12_gram593_run16 : Option (Grid 11) := box17503_12_gram593_run16Rows.map Grid.ofRows
private theorem box17503_12_gram593_run16_eq : (box17503_12_gram593_run8.bind (run row17503Orientation.signs 8 0x8051502121305120321021a99276a285728597a19781a94182a09183)) = box17503_12_gram593_run16 := by decide +kernel

private def box17503_12_gram593_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram593_run16.bind (run row17503Orientation.signs 6 0x8051502121305120321021a9))).map Grid.toRows)
private def box17503_12_gram593_run24 : Option (Grid 11) := box17503_12_gram593_run24Rows.map Grid.ofRows
private theorem box17503_12_gram593_run24_eq : (box17503_12_gram593_run16.bind (run row17503Orientation.signs 6 0x8051502121305120321021a9)) = box17503_12_gram593_run24 := by decide +kernel

private theorem box17503_12_gram593_run : box17503_12_gram592_left.bind (run row17503Orientation.signs 30 0x8051502121305120321021a99276a285728597a19781a94182a0918375a19381a251215075a851a850a8a08791849183708387a184a19381a0818031) = box17503_12_gram593_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8051502121305120321021a99276a285728597a19781a94182a0918375a19381a251215075a851a850a8a08791849183708387a184a19381a0818031 box17503_12_gram593_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8051502121305120321021a99276a285728597a19781a94182a0918375a19381a251215075a851a850a8a087 box17503_12_gram593_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8051502121305120321021a99276a285728597a19781a94182a09183 box17503_12_gram593_run16_eq (box17503_12_gram593_run24_eq)))

def box17503_12_gram593 : Tree 11 := .close 30 0x8051502121305120321021a99276a285728597a19781a94182a0918375a19381a251215075a851a850a8a08791849183708387a184a19381a0818031
private theorem box17503_12_gram593_checked : box17503_12_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram592_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram593_run (by decide +kernel)

private def box17503_12_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram592_right.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a28582a0a285918382a0938475a14381a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_12_gram594_run0 : Option (Grid 11) := box17503_12_gram594_run0Rows.map Grid.ofRows
private theorem box17503_12_gram594_run0_eq : (box17503_12_gram592_right.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a28582a0a285918382a0938475a14381a251215051a850a8918484a1a0818031)) = box17503_12_gram594_run0 := by decide +kernel

private def box17503_12_gram594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram594_run0.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a28582a0a285918382a0938475a14381))).map Grid.toRows)
private def box17503_12_gram594_run8 : Option (Grid 11) := box17503_12_gram594_run8Rows.map Grid.ofRows
private theorem box17503_12_gram594_run8_eq : (box17503_12_gram594_run0.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a28582a0a285918382a0938475a14381)) = box17503_12_gram594_run8 := by decide +kernel

private def box17503_12_gram594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram594_run8.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0))).map Grid.toRows)
private def box17503_12_gram594_run16 : Option (Grid 11) := box17503_12_gram594_run16Rows.map Grid.ofRows
private theorem box17503_12_gram594_run16_eq : (box17503_12_gram594_run8.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0)) = box17503_12_gram594_run16 := by decide +kernel

private def box17503_12_gram594_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram594_run16.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183))).map Grid.toRows)
private def box17503_12_gram594_run24 : Option (Grid 11) := box17503_12_gram594_run24Rows.map Grid.ofRows
private theorem box17503_12_gram594_run24_eq : (box17503_12_gram594_run16.bind (run row17503Orientation.signs 8 0xa2859183938182a0a2859183938182a0a2859183)) = box17503_12_gram594_run24 := by decide +kernel

private def box17503_12_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram594_run24.bind (run row17503Orientation.signs 2 0xa2859183))).map Grid.toRows)
private def box17503_12_gram594_run32 : Option (Grid 11) := box17503_12_gram594_run32Rows.map Grid.ofRows
private theorem box17503_12_gram594_run32_eq : (box17503_12_gram594_run24.bind (run row17503Orientation.signs 2 0xa2859183)) = box17503_12_gram594_run32 := by decide +kernel

private theorem box17503_12_gram594_run : box17503_12_gram592_right.bind (run row17503Orientation.signs 34 0xa2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a28582a0a285918382a0938475a14381a251215051a850a8918484a1a0818031) = box17503_12_gram594_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a28582a0a285918382a0938475a14381a251215051a850a8918484a1a0818031 box17503_12_gram594_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a28582a0a285918382a0938475a14381 box17503_12_gram594_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0 box17503_12_gram594_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa2859183938182a0a2859183938182a0a2859183 box17503_12_gram594_run24_eq (box17503_12_gram594_run32_eq))))

private def box17503_12_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram594_run32 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram594_left : Option (Grid 11) := box17503_12_gram594_leftRows.map Grid.ofRows
private theorem box17503_12_gram594_left_eq : splitChild? row17503Orientation.signs box17503_12_gram594_run32 0 0 1 10 (94175265809088) false = box17503_12_gram594_left := by decide +kernel

private def box17503_12_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram594_run32 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram594_right : Option (Grid 11) := box17503_12_gram594_rightRows.map Grid.ofRows
private theorem box17503_12_gram594_right_eq : splitChild? row17503Orientation.signs box17503_12_gram594_run32 0 0 1 10 (94175265809088) true = box17503_12_gram594_right := by decide +kernel

private def box17503_12_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram594_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276728597a187a175a184a174a192a14251a94121a0))).map Grid.toRows)
private def box17503_12_gram595_run0 : Option (Grid 11) := box17503_12_gram595_run0Rows.map Grid.ofRows
private theorem box17503_12_gram595_run0_eq : (box17503_12_gram594_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276728597a187a175a184a174a192a14251a94121a0)) = box17503_12_gram595_run0 := by decide +kernel

private def box17503_12_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram595_run0.bind (run row17503Orientation.signs 7 0x429882a742a772969276728597a1))).map Grid.toRows)
private def box17503_12_gram595_run8 : Option (Grid 11) := box17503_12_gram595_run8Rows.map Grid.ofRows
private theorem box17503_12_gram595_run8_eq : (box17503_12_gram595_run0.bind (run row17503Orientation.signs 7 0x429882a742a772969276728597a1)) = box17503_12_gram595_run8 := by decide +kernel

private theorem box17503_12_gram595_run : box17503_12_gram594_left.bind (run row17503Orientation.signs 15 0x429882a742a772969276728597a187a175a184a174a192a14251a94121a0) = box17503_12_gram595_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x429882a742a772969276728597a187a175a184a174a192a14251a94121a0 box17503_12_gram595_run0_eq (box17503_12_gram595_run8_eq)

def box17503_12_gram595 : Tree 11 := .close 15 0x429882a742a772969276728597a187a175a184a174a192a14251a94121a0
private theorem box17503_12_gram595_checked : box17503_12_gram595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram594_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram595_run (by decide +kernel)

private def box17503_12_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram594_right.bind (run row17503Orientation.signs 8 0x512021a951a850a89276a285918497a184a1a0817251a94182a021a0))).map Grid.toRows)
private def box17503_12_gram596_run0 : Option (Grid 11) := box17503_12_gram596_run0Rows.map Grid.ofRows
private theorem box17503_12_gram596_run0_eq : (box17503_12_gram594_right.bind (run row17503Orientation.signs 8 0x512021a951a850a89276a285918497a184a1a0817251a94182a021a0)) = box17503_12_gram596_run0 := by decide +kernel

private def box17503_12_gram596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram596_run0.bind (run row17503Orientation.signs 6 0x512021a951a850a89276a285))).map Grid.toRows)
private def box17503_12_gram596_run8 : Option (Grid 11) := box17503_12_gram596_run8Rows.map Grid.ofRows
private theorem box17503_12_gram596_run8_eq : (box17503_12_gram596_run0.bind (run row17503Orientation.signs 6 0x512021a951a850a89276a285)) = box17503_12_gram596_run8 := by decide +kernel

private theorem box17503_12_gram596_run : box17503_12_gram594_right.bind (run row17503Orientation.signs 14 0x512021a951a850a89276a285918497a184a1a0817251a94182a021a0) = box17503_12_gram596_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x512021a951a850a89276a285918497a184a1a0817251a94182a021a0 box17503_12_gram596_run0_eq (box17503_12_gram596_run8_eq)

def box17503_12_gram596 : Tree 11 := .close 14 0x512021a951a850a89276a285918497a184a1a0817251a94182a021a0
private theorem box17503_12_gram596_checked : box17503_12_gram596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram594_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram596_run (by decide +kernel)

def box17503_12_gram594 : Tree 11 := .split 34 0xa2859183938182a0a2859183938182a0a2859183938182a0a28582a0a2859183938182a0a28582a0a285918382a0938475a14381a251215051a850a8918484a1a0818031 1 10 (94175265809088) box17503_12_gram595 box17503_12_gram596
private theorem box17503_12_gram594_checked : box17503_12_gram594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram592_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram594_run box17503_12_gram594_left_eq box17503_12_gram594_right_eq box17503_12_gram595_checked box17503_12_gram596_checked

def box17503_12_gram592 : Tree 11 := .split 8 0x745187a575a154a151a89184918384a1 1 8 (187740317091245) box17503_12_gram593 box17503_12_gram594
private theorem box17503_12_gram592_checked : box17503_12_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram586_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram592_run box17503_12_gram592_left_eq box17503_12_gram592_right_eq box17503_12_gram593_checked box17503_12_gram594_checked

def box17503_12_gram586 : Tree 11 := .split 3 0x51a4a083a381 8 10 (-63107408756384) box17503_12_gram587 box17503_12_gram592
private theorem box17503_12_gram586_checked : box17503_12_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram578_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram586_run box17503_12_gram586_left_eq box17503_12_gram586_right_eq box17503_12_gram587_checked box17503_12_gram592_checked

def box17503_12_gram578 : Tree 11 := .split 1 0x8431 1 10 (87961694398547) box17503_12_gram579 box17503_12_gram586
private theorem box17503_12_gram578_checked : box17503_12_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram572_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram578_run box17503_12_gram578_left_eq box17503_12_gram578_right_eq box17503_12_gram579_checked box17503_12_gram586_checked

def box17503_12_gram572 : Tree 11 := .split 0 0x0 1 8 (175674654394200) box17503_12_gram573 box17503_12_gram578
theorem box17503_12_gram572_checked : box17503_12_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram532_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram572_run box17503_12_gram572_left_eq box17503_12_gram572_right_eq box17503_12_gram573_checked box17503_12_gram578_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
