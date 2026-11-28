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
private def box17503_12_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1112_right.bind (run row17503Orientation.signs 8 0x54a1519851a495a354a153a8519891a451a495a354a19381a371a94153a891a8519891a451a4718387a184a1a981a371a031))).map Grid.toRows)
private def box17503_12_gram1148_run0 : Option (Grid 11) := box17503_12_gram1148_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1148_run0_eq : (box17503_12_gram1112_right.bind (run row17503Orientation.signs 8 0x54a1519851a495a354a153a8519891a451a495a354a19381a371a94153a891a8519891a451a4718387a184a1a981a371a031)) = box17503_12_gram1148_run0 := by decide +kernel

private def box17503_12_gram1148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1148_run0.bind (run row17503Orientation.signs 8 0x54a1519851a495a354a153a8519891a451a495a354a19381a371a94153a891a85198))).map Grid.toRows)
private def box17503_12_gram1148_run8 : Option (Grid 11) := box17503_12_gram1148_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1148_run8_eq : (box17503_12_gram1148_run0.bind (run row17503Orientation.signs 8 0x54a1519851a495a354a153a8519891a451a495a354a19381a371a94153a891a85198)) = box17503_12_gram1148_run8 := by decide +kernel

private def box17503_12_gram1148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1148_run8.bind (run row17503Orientation.signs 8 0x54a1519851a495a354a153a8519891a451a4))).map Grid.toRows)
private def box17503_12_gram1148_run16 : Option (Grid 11) := box17503_12_gram1148_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1148_run16_eq : (box17503_12_gram1148_run8.bind (run row17503Orientation.signs 8 0x54a1519851a495a354a153a8519891a451a4)) = box17503_12_gram1148_run16 := by decide +kernel

private def box17503_12_gram1148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1148_run16.bind (run row17503Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box17503_12_gram1148_run24 : Option (Grid 11) := box17503_12_gram1148_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1148_run24_eq : (box17503_12_gram1148_run16.bind (run row17503Orientation.signs 1 0x54a1)) = box17503_12_gram1148_run24 := by decide +kernel

private theorem box17503_12_gram1148_run : box17503_12_gram1112_right.bind (run row17503Orientation.signs 25 0x54a1519851a495a354a153a8519891a451a495a354a19381a371a94153a891a8519891a451a4718387a184a1a981a371a031) = box17503_12_gram1148_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x54a1519851a495a354a153a8519891a451a495a354a19381a371a94153a891a8519891a451a4718387a184a1a981a371a031 box17503_12_gram1148_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x54a1519851a495a354a153a8519891a451a495a354a19381a371a94153a891a85198 box17503_12_gram1148_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x54a1519851a495a354a153a8519891a451a4 box17503_12_gram1148_run16_eq (box17503_12_gram1148_run24_eq)))

private def box17503_12_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1148_run24 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram1148_left : Option (Grid 11) := box17503_12_gram1148_leftRows.map Grid.ofRows
private theorem box17503_12_gram1148_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1148_run24 0 0 8 10 (-125243122861796) false = box17503_12_gram1148_left := by decide +kernel

private def box17503_12_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1148_run24 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram1148_right : Option (Grid 11) := box17503_12_gram1148_rightRows.map Grid.ofRows
private theorem box17503_12_gram1148_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1148_run24 0 0 8 10 (-125243122861796) true = box17503_12_gram1148_right := by decide +kernel

private def box17503_12_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1148_left.bind (run row17503Orientation.signs 8 0x312032a921868295619495a392a3a253a3919381a941648081a953a891a886a76187a28591a487a140a1a981a081))).map Grid.toRows)
private def box17503_12_gram1149_run0 : Option (Grid 11) := box17503_12_gram1149_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1149_run0_eq : (box17503_12_gram1148_left.bind (run row17503Orientation.signs 8 0x312032a921868295619495a392a3a253a3919381a941648081a953a891a886a76187a28591a487a140a1a981a081)) = box17503_12_gram1149_run0 := by decide +kernel

private def box17503_12_gram1149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1149_run0.bind (run row17503Orientation.signs 8 0x312032a921868295619495a392a3a253a3919381a941648081a953a891a8))).map Grid.toRows)
private def box17503_12_gram1149_run8 : Option (Grid 11) := box17503_12_gram1149_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1149_run8_eq : (box17503_12_gram1149_run0.bind (run row17503Orientation.signs 8 0x312032a921868295619495a392a3a253a3919381a941648081a953a891a8)) = box17503_12_gram1149_run8 := by decide +kernel

private def box17503_12_gram1149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1149_run8.bind (run row17503Orientation.signs 7 0x312032a921868295619495a392a3))).map Grid.toRows)
private def box17503_12_gram1149_run16 : Option (Grid 11) := box17503_12_gram1149_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1149_run16_eq : (box17503_12_gram1149_run8.bind (run row17503Orientation.signs 7 0x312032a921868295619495a392a3)) = box17503_12_gram1149_run16 := by decide +kernel

private theorem box17503_12_gram1149_run : box17503_12_gram1148_left.bind (run row17503Orientation.signs 23 0x312032a921868295619495a392a3a253a3919381a941648081a953a891a886a76187a28591a487a140a1a981a081) = box17503_12_gram1149_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312032a921868295619495a392a3a253a3919381a941648081a953a891a886a76187a28591a487a140a1a981a081 box17503_12_gram1149_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921868295619495a392a3a253a3919381a941648081a953a891a8 box17503_12_gram1149_run8_eq (box17503_12_gram1149_run16_eq))

def box17503_12_gram1149 : Tree 11 := .close 23 0x312032a921868295619495a392a3a253a3919381a941648081a953a891a886a76187a28591a487a140a1a981a081
private theorem box17503_12_gram1149_checked : box17503_12_gram1149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1148_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1149_run (by decide +kernel)

private def box17503_12_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1148_right.bind (run row17503Orientation.signs 8 0x54a343818490903191a49381a94191a4a94193a853a891a886a7))).map Grid.toRows)
private def box17503_12_gram1150_run0 : Option (Grid 11) := box17503_12_gram1150_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1150_run0_eq : (box17503_12_gram1148_right.bind (run row17503Orientation.signs 8 0x54a343818490903191a49381a94191a4a94193a853a891a886a7)) = box17503_12_gram1150_run0 := by decide +kernel

private def box17503_12_gram1150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1150_run0.bind (run row17503Orientation.signs 5 0x54a343818490903191a4))).map Grid.toRows)
private def box17503_12_gram1150_run8 : Option (Grid 11) := box17503_12_gram1150_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1150_run8_eq : (box17503_12_gram1150_run0.bind (run row17503Orientation.signs 5 0x54a343818490903191a4)) = box17503_12_gram1150_run8 := by decide +kernel

private theorem box17503_12_gram1150_run : box17503_12_gram1148_right.bind (run row17503Orientation.signs 13 0x54a343818490903191a49381a94191a4a94193a853a891a886a7) = box17503_12_gram1150_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x54a343818490903191a49381a94191a4a94193a853a891a886a7 box17503_12_gram1150_run0_eq (box17503_12_gram1150_run8_eq)

private def box17503_12_gram1150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1150_run8 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram1150_left : Option (Grid 11) := box17503_12_gram1150_leftRows.map Grid.ofRows
private theorem box17503_12_gram1150_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1150_run8 0 0 1 8 (127412003606019) false = box17503_12_gram1150_left := by decide +kernel

private def box17503_12_gram1150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1150_run8 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram1150_right : Option (Grid 11) := box17503_12_gram1150_rightRows.map Grid.ofRows
private theorem box17503_12_gram1150_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1150_run8 0 0 1 8 (127412003606019) true = box17503_12_gram1150_right := by decide +kernel

private def box17503_12_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1150_left.bind (run row17503Orientation.signs 8 0x42966480867161944251648054a36052438140819271849050a8504384a19781a081908140818031))).map Grid.toRows)
private def box17503_12_gram1151_run0 : Option (Grid 11) := box17503_12_gram1151_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1151_run0_eq : (box17503_12_gram1150_left.bind (run row17503Orientation.signs 8 0x42966480867161944251648054a36052438140819271849050a8504384a19781a081908140818031)) = box17503_12_gram1151_run0 := by decide +kernel

private def box17503_12_gram1151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1151_run0.bind (run row17503Orientation.signs 8 0x42966480867161944251648054a360524381408192718490))).map Grid.toRows)
private def box17503_12_gram1151_run8 : Option (Grid 11) := box17503_12_gram1151_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1151_run8_eq : (box17503_12_gram1151_run0.bind (run row17503Orientation.signs 8 0x42966480867161944251648054a360524381408192718490)) = box17503_12_gram1151_run8 := by decide +kernel

private def box17503_12_gram1151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1151_run8.bind (run row17503Orientation.signs 4 0x4296648086716194))).map Grid.toRows)
private def box17503_12_gram1151_run16 : Option (Grid 11) := box17503_12_gram1151_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1151_run16_eq : (box17503_12_gram1151_run8.bind (run row17503Orientation.signs 4 0x4296648086716194)) = box17503_12_gram1151_run16 := by decide +kernel

private theorem box17503_12_gram1151_run : box17503_12_gram1150_left.bind (run row17503Orientation.signs 20 0x42966480867161944251648054a36052438140819271849050a8504384a19781a081908140818031) = box17503_12_gram1151_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x42966480867161944251648054a36052438140819271849050a8504384a19781a081908140818031 box17503_12_gram1151_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x42966480867161944251648054a360524381408192718490 box17503_12_gram1151_run8_eq (box17503_12_gram1151_run16_eq))

private def box17503_12_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1151_run16 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram1151_left : Option (Grid 11) := box17503_12_gram1151_leftRows.map Grid.ofRows
private theorem box17503_12_gram1151_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1151_run16 0 0 1 10 (187378836967208) false = box17503_12_gram1151_left := by decide +kernel

private def box17503_12_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1151_run16 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram1151_right : Option (Grid 11) := box17503_12_gram1151_rightRows.map Grid.ofRows
private theorem box17503_12_gram1151_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1151_run16 0 0 1 10 (187378836967208) true = box17503_12_gram1151_right := by decide +kernel

private def box17503_12_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1151_left.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a253a9416480918032404296906260529381438192714251648050a8519891a4608495a384a140a1a941a031))).map Grid.toRows)
private def box17503_12_gram1152_run0 : Option (Grid 11) := box17503_12_gram1152_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1152_run0_eq : (box17503_12_gram1151_left.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a253a9416480918032404296906260529381438192714251648050a8519891a4608495a384a140a1a941a031)) = box17503_12_gram1152_run0 := by decide +kernel

private def box17503_12_gram1152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1152_run0.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a253a9416480918032404296906260529381438192714251648050a8))).map Grid.toRows)
private def box17503_12_gram1152_run8 : Option (Grid 11) := box17503_12_gram1152_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1152_run8_eq : (box17503_12_gram1152_run0.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a253a9416480918032404296906260529381438192714251648050a8)) = box17503_12_gram1152_run8 := by decide +kernel

private def box17503_12_gram1152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1152_run8.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a253a9416480918032404296))).map Grid.toRows)
private def box17503_12_gram1152_run16 : Option (Grid 11) := box17503_12_gram1152_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1152_run16_eq : (box17503_12_gram1152_run8.bind (run row17503Orientation.signs 8 0xa421213032a94296a28592a382a3a253a9416480918032404296)) = box17503_12_gram1152_run16 := by decide +kernel

private def box17503_12_gram1152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1152_run16.bind (run row17503Orientation.signs 5 0xa421213032a94296a285))).map Grid.toRows)
private def box17503_12_gram1152_run24 : Option (Grid 11) := box17503_12_gram1152_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1152_run24_eq : (box17503_12_gram1152_run16.bind (run row17503Orientation.signs 5 0xa421213032a94296a285)) = box17503_12_gram1152_run24 := by decide +kernel

private theorem box17503_12_gram1152_run : box17503_12_gram1151_left.bind (run row17503Orientation.signs 29 0xa421213032a94296a28592a382a3a253a9416480918032404296906260529381438192714251648050a8519891a4608495a384a140a1a941a031) = box17503_12_gram1152_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa421213032a94296a28592a382a3a253a9416480918032404296906260529381438192714251648050a8519891a4608495a384a140a1a941a031 box17503_12_gram1152_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa421213032a94296a28592a382a3a253a9416480918032404296906260529381438192714251648050a8 box17503_12_gram1152_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa421213032a94296a28592a382a3a253a9416480918032404296 box17503_12_gram1152_run16_eq (box17503_12_gram1152_run24_eq)))

def box17503_12_gram1152 : Tree 11 := .close 29 0xa421213032a94296a28592a382a3a253a9416480918032404296906260529381438192714251648050a8519891a4608495a384a140a1a941a031
private theorem box17503_12_gram1152_checked : box17503_12_gram1152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1151_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1152_run (by decide +kernel)

private def box17503_12_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1151_right.bind (run row17503Orientation.signs 8 0x9052504290819271976172616180215050a8519886a7618791a495a354a37183504287a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_12_gram1153_run0 : Option (Grid 11) := box17503_12_gram1153_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1153_run0_eq : (box17503_12_gram1151_right.bind (run row17503Orientation.signs 8 0x9052504290819271976172616180215050a8519886a7618791a495a354a37183504287a140a1a981a081a371a031)) = box17503_12_gram1153_run0 := by decide +kernel

private def box17503_12_gram1153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1153_run0.bind (run row17503Orientation.signs 8 0x9052504290819271976172616180215050a8519886a7618791a495a354a3))).map Grid.toRows)
private def box17503_12_gram1153_run8 : Option (Grid 11) := box17503_12_gram1153_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1153_run8_eq : (box17503_12_gram1153_run0.bind (run row17503Orientation.signs 8 0x9052504290819271976172616180215050a8519886a7618791a495a354a3)) = box17503_12_gram1153_run8 := by decide +kernel

private def box17503_12_gram1153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1153_run8.bind (run row17503Orientation.signs 7 0x9052504290819271976172616180))).map Grid.toRows)
private def box17503_12_gram1153_run16 : Option (Grid 11) := box17503_12_gram1153_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1153_run16_eq : (box17503_12_gram1153_run8.bind (run row17503Orientation.signs 7 0x9052504290819271976172616180)) = box17503_12_gram1153_run16 := by decide +kernel

private theorem box17503_12_gram1153_run : box17503_12_gram1151_right.bind (run row17503Orientation.signs 23 0x9052504290819271976172616180215050a8519886a7618791a495a354a37183504287a140a1a981a081a371a031) = box17503_12_gram1153_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9052504290819271976172616180215050a8519886a7618791a495a354a37183504287a140a1a981a081a371a031 box17503_12_gram1153_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9052504290819271976172616180215050a8519886a7618791a495a354a3 box17503_12_gram1153_run8_eq (box17503_12_gram1153_run16_eq))

def box17503_12_gram1153 : Tree 11 := .close 23 0x9052504290819271976172616180215050a8519886a7618791a495a354a37183504287a140a1a981a081a371a031
private theorem box17503_12_gram1153_checked : box17503_12_gram1153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1151_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1153_run (by decide +kernel)

def box17503_12_gram1151 : Tree 11 := .split 20 0x42966480867161944251648054a36052438140819271849050a8504384a19781a081908140818031 1 10 (187378836967208) box17503_12_gram1152 box17503_12_gram1153
private theorem box17503_12_gram1151_checked : box17503_12_gram1151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1150_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1151_run box17503_12_gram1151_left_eq box17503_12_gram1151_right_eq box17503_12_gram1152_checked box17503_12_gram1153_checked

private def box17503_12_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1150_right.bind (run row17503Orientation.signs 8 0x3190931091a490626052938160819271a94190316180215091a850a86198519886a7a697618791a451a450a4608454a39783718387a184a140a1a98193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1154_run0 : Option (Grid 11) := box17503_12_gram1154_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1154_run0_eq : (box17503_12_gram1150_right.bind (run row17503Orientation.signs 8 0x3190931091a490626052938160819271a94190316180215091a850a86198519886a7a697618791a451a450a4608454a39783718387a184a140a1a98193814381a0818031)) = box17503_12_gram1154_run0 := by decide +kernel

private def box17503_12_gram1154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1154_run0.bind (run row17503Orientation.signs 8 0x3190931091a490626052938160819271a94190316180215091a850a86198519886a7a697618791a451a450a4608454a397837183))).map Grid.toRows)
private def box17503_12_gram1154_run8 : Option (Grid 11) := box17503_12_gram1154_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1154_run8_eq : (box17503_12_gram1154_run0.bind (run row17503Orientation.signs 8 0x3190931091a490626052938160819271a94190316180215091a850a86198519886a7a697618791a451a450a4608454a397837183)) = box17503_12_gram1154_run8 := by decide +kernel

private def box17503_12_gram1154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1154_run8.bind (run row17503Orientation.signs 8 0x3190931091a490626052938160819271a94190316180215091a850a86198519886a7a697))).map Grid.toRows)
private def box17503_12_gram1154_run16 : Option (Grid 11) := box17503_12_gram1154_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1154_run16_eq : (box17503_12_gram1154_run8.bind (run row17503Orientation.signs 8 0x3190931091a490626052938160819271a94190316180215091a850a86198519886a7a697)) = box17503_12_gram1154_run16 := by decide +kernel

private def box17503_12_gram1154_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1154_run16.bind (run row17503Orientation.signs 8 0x3190931091a490626052938160819271a9419031))).map Grid.toRows)
private def box17503_12_gram1154_run24 : Option (Grid 11) := box17503_12_gram1154_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1154_run24_eq : (box17503_12_gram1154_run16.bind (run row17503Orientation.signs 8 0x3190931091a490626052938160819271a9419031)) = box17503_12_gram1154_run24 := by decide +kernel

private def box17503_12_gram1154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1154_run24.bind (run row17503Orientation.signs 2 0x31909310))).map Grid.toRows)
private def box17503_12_gram1154_run32 : Option (Grid 11) := box17503_12_gram1154_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1154_run32_eq : (box17503_12_gram1154_run24.bind (run row17503Orientation.signs 2 0x31909310)) = box17503_12_gram1154_run32 := by decide +kernel

private theorem box17503_12_gram1154_run : box17503_12_gram1150_right.bind (run row17503Orientation.signs 34 0x3190931091a490626052938160819271a94190316180215091a850a86198519886a7a697618791a451a450a4608454a39783718387a184a140a1a98193814381a0818031) = box17503_12_gram1154_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x3190931091a490626052938160819271a94190316180215091a850a86198519886a7a697618791a451a450a4608454a39783718387a184a140a1a98193814381a0818031 box17503_12_gram1154_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x3190931091a490626052938160819271a94190316180215091a850a86198519886a7a697618791a451a450a4608454a397837183 box17503_12_gram1154_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x3190931091a490626052938160819271a94190316180215091a850a86198519886a7a697 box17503_12_gram1154_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x3190931091a490626052938160819271a9419031 box17503_12_gram1154_run24_eq (box17503_12_gram1154_run32_eq))))

def box17503_12_gram1154 : Tree 11 := .close 34 0x3190931091a490626052938160819271a94190316180215091a850a86198519886a7a697618791a451a450a4608454a39783718387a184a140a1a98193814381a0818031
private theorem box17503_12_gram1154_checked : box17503_12_gram1154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1150_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1154_run (by decide +kernel)

def box17503_12_gram1150 : Tree 11 := .split 13 0x54a343818490903191a49381a94191a4a94193a853a891a886a7 1 8 (127412003606019) box17503_12_gram1151 box17503_12_gram1154
private theorem box17503_12_gram1150_checked : box17503_12_gram1150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1148_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1150_run box17503_12_gram1150_left_eq box17503_12_gram1150_right_eq box17503_12_gram1151_checked box17503_12_gram1154_checked

def box17503_12_gram1148 : Tree 11 := .split 25 0x54a1519851a495a354a153a8519891a451a495a354a19381a371a94153a891a8519891a451a4718387a184a1a981a371a031 8 10 (-125243122861796) box17503_12_gram1149 box17503_12_gram1150
theorem box17503_12_gram1148_checked : box17503_12_gram1148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1112_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1148_run box17503_12_gram1148_left_eq box17503_12_gram1148_right_eq box17503_12_gram1149_checked box17503_12_gram1150_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
