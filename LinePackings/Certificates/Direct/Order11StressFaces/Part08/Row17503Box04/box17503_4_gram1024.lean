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
private def box17503_4_gram1024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1023_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_4_gram1024_run0 : Option (Grid 11) := box17503_4_gram1024_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1024_run0_eq : (box17503_4_gram1023_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_4_gram1024_run0 := by decide +kernel

private theorem box17503_4_gram1024_run : box17503_4_gram1023_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_4_gram1024_run0 :=
  box17503_4_gram1024_run0_eq

private def box17503_4_gram1024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1024_run0 0 0 8 10 (-68207780939867) false).map Grid.toRows)
private def box17503_4_gram1024_left : Option (Grid 11) := box17503_4_gram1024_leftRows.map Grid.ofRows
private theorem box17503_4_gram1024_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1024_run0 0 0 8 10 (-68207780939867) false = box17503_4_gram1024_left := by decide +kernel

private def box17503_4_gram1024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1024_run0 0 0 8 10 (-68207780939867) true).map Grid.toRows)
private def box17503_4_gram1024_right : Option (Grid 11) := box17503_4_gram1024_rightRows.map Grid.ofRows
private theorem box17503_4_gram1024_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1024_run0 0 0 8 10 (-68207780939867) true = box17503_4_gram1024_right := by decide +kernel

private def box17503_4_gram1025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1024_left.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_4_gram1025_run0 : Option (Grid 11) := box17503_4_gram1025_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1025_run0_eq : (box17503_4_gram1024_left.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_4_gram1025_run0 := by decide +kernel

private theorem box17503_4_gram1025_run : box17503_4_gram1024_left.bind (run row17503Orientation.signs 1 0x53a8) = box17503_4_gram1025_run0 :=
  box17503_4_gram1025_run0_eq

private def box17503_4_gram1025_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1025_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram1025_left : Option (Grid 11) := box17503_4_gram1025_leftRows.map Grid.ofRows
private theorem box17503_4_gram1025_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1025_run0 0 0 1 8 (171556306646228) false = box17503_4_gram1025_left := by decide +kernel

private def box17503_4_gram1025_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1025_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram1025_right : Option (Grid 11) := box17503_4_gram1025_rightRows.map Grid.ofRows
private theorem box17503_4_gram1025_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1025_run0 0 0 1 8 (171556306646228) true = box17503_4_gram1025_right := by decide +kernel

private def box17503_4_gram1026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1025_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram1026_run0 : Option (Grid 11) := box17503_4_gram1026_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1026_run0_eq : (box17503_4_gram1025_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram1026_run0 := by decide +kernel

private theorem box17503_4_gram1026_run : box17503_4_gram1025_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram1026_run0 :=
  box17503_4_gram1026_run0_eq

private def box17503_4_gram1026_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1026_run0 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram1026_left : Option (Grid 11) := box17503_4_gram1026_leftRows.map Grid.ofRows
private theorem box17503_4_gram1026_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1026_run0 0 0 1 10 (157919275764189) false = box17503_4_gram1026_left := by decide +kernel

private def box17503_4_gram1026_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1026_run0 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram1026_right : Option (Grid 11) := box17503_4_gram1026_rightRows.map Grid.ofRows
private theorem box17503_4_gram1026_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1026_run0 0 0 1 10 (157919275764189) true = box17503_4_gram1026_right := by decide +kernel

private def box17503_4_gram1027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1026_left.bind (run row17503Orientation.signs 3 0x51a484a1a371))).map Grid.toRows)
private def box17503_4_gram1027_run0 : Option (Grid 11) := box17503_4_gram1027_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1027_run0_eq : (box17503_4_gram1026_left.bind (run row17503Orientation.signs 3 0x51a484a1a371)) = box17503_4_gram1027_run0 := by decide +kernel

private theorem box17503_4_gram1027_run : box17503_4_gram1026_left.bind (run row17503Orientation.signs 3 0x51a484a1a371) = box17503_4_gram1027_run0 :=
  box17503_4_gram1027_run0_eq

private def box17503_4_gram1027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1027_run0 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram1027_left : Option (Grid 11) := box17503_4_gram1027_leftRows.map Grid.ofRows
private theorem box17503_4_gram1027_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1027_run0 0 0 8 10 (-81023708771913) false = box17503_4_gram1027_left := by decide +kernel

private def box17503_4_gram1027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1027_run0 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram1027_right : Option (Grid 11) := box17503_4_gram1027_rightRows.map Grid.ofRows
private theorem box17503_4_gram1027_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1027_run0 0 0 8 10 (-81023708771913) true = box17503_4_gram1027_right := by decide +kernel

private def box17503_4_gram1028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1027_left.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a251a941903195a891a451a4a94191a8a98591a495a850a8a985954354a193814381a941503153a891a851a891a484a1a981a381a081))).map Grid.toRows)
private def box17503_4_gram1028_run0 : Option (Grid 11) := box17503_4_gram1028_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1028_run0_eq : (box17503_4_gram1027_left.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a251a941903195a891a451a4a94191a8a98591a495a850a8a985954354a193814381a941503153a891a851a891a484a1a981a381a081)) = box17503_4_gram1028_run0 := by decide +kernel

private def box17503_4_gram1028_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1028_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a251a941903195a891a451a4a94191a8a98591a495a850a8a985954354a193814381a9415031))).map Grid.toRows)
private def box17503_4_gram1028_run8 : Option (Grid 11) := box17503_4_gram1028_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1028_run8_eq : (box17503_4_gram1028_run0.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a251a941903195a891a451a4a94191a8a98591a495a850a8a985954354a193814381a9415031)) = box17503_4_gram1028_run8 := by decide +kernel

private def box17503_4_gram1028_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1028_run8.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a251a941903195a891a451a4a94191a8a98591a495a8))).map Grid.toRows)
private def box17503_4_gram1028_run16 : Option (Grid 11) := box17503_4_gram1028_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1028_run16_eq : (box17503_4_gram1028_run8.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a251a941903195a891a451a4a94191a8a98591a495a8)) = box17503_4_gram1028_run16 := by decide +kernel

private def box17503_4_gram1028_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1028_run16.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a251a9419031))).map Grid.toRows)
private def box17503_4_gram1028_run24 : Option (Grid 11) := box17503_4_gram1028_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1028_run24_eq : (box17503_4_gram1028_run16.bind (run row17503Orientation.signs 8 0x931093a8905292a1a391a251a9419031)) = box17503_4_gram1028_run24 := by decide +kernel

private theorem box17503_4_gram1028_run : box17503_4_gram1027_left.bind (run row17503Orientation.signs 32 0x931093a8905292a1a391a251a941903195a891a451a4a94191a8a98591a495a850a8a985954354a193814381a941503153a891a851a891a484a1a981a381a081) = box17503_4_gram1028_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x931093a8905292a1a391a251a941903195a891a451a4a94191a8a98591a495a850a8a985954354a193814381a941503153a891a851a891a484a1a981a381a081 box17503_4_gram1028_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x931093a8905292a1a391a251a941903195a891a451a4a94191a8a98591a495a850a8a985954354a193814381a9415031 box17503_4_gram1028_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x931093a8905292a1a391a251a941903195a891a451a4a94191a8a98591a495a8 box17503_4_gram1028_run16_eq (box17503_4_gram1028_run24_eq)))

def box17503_4_gram1028 : Tree 11 := .close 32 0x931093a8905292a1a391a251a941903195a891a451a4a94191a8a98591a495a850a8a985954354a193814381a941503153a891a851a891a484a1a981a381a081
private theorem box17503_4_gram1028_checked : box17503_4_gram1028.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1027_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1028_run (by decide +kernel)

private def box17503_4_gram1029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1027_right.bind (run row17503Orientation.signs 8 0x91a454a1a94191a451a454a1a94191a451a454a153a891a851a8))).map Grid.toRows)
private def box17503_4_gram1029_run0 : Option (Grid 11) := box17503_4_gram1029_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1029_run0_eq : (box17503_4_gram1027_right.bind (run row17503Orientation.signs 8 0x91a454a1a94191a451a454a1a94191a451a454a153a891a851a8)) = box17503_4_gram1029_run0 := by decide +kernel

private def box17503_4_gram1029_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1029_run0.bind (run row17503Orientation.signs 5 0x91a454a1a94191a451a4))).map Grid.toRows)
private def box17503_4_gram1029_run8 : Option (Grid 11) := box17503_4_gram1029_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1029_run8_eq : (box17503_4_gram1029_run0.bind (run row17503Orientation.signs 5 0x91a454a1a94191a451a4)) = box17503_4_gram1029_run8 := by decide +kernel

private theorem box17503_4_gram1029_run : box17503_4_gram1027_right.bind (run row17503Orientation.signs 13 0x91a454a1a94191a451a454a1a94191a451a454a153a891a851a8) = box17503_4_gram1029_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91a454a1a94191a451a454a1a94191a451a454a153a891a851a8 box17503_4_gram1029_run0_eq (box17503_4_gram1029_run8_eq)

private def box17503_4_gram1029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1029_run8 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1029_left : Option (Grid 11) := box17503_4_gram1029_leftRows.map Grid.ofRows
private theorem box17503_4_gram1029_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1029_run8 0 0 1 8 (159150930339178) false = box17503_4_gram1029_left := by decide +kernel

private def box17503_4_gram1029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1029_run8 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1029_right : Option (Grid 11) := box17503_4_gram1029_rightRows.map Grid.ofRows
private theorem box17503_4_gram1029_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1029_run8 0 0 1 8 (159150930339178) true = box17503_4_gram1029_right := by decide +kernel

private def box17503_4_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1029_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a94382a0a9854381a251215095a851a850a8a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1030_run0 : Option (Grid 11) := box17503_4_gram1030_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1030_run0_eq : (box17503_4_gram1029_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a94382a0a9854381a251215095a851a850a8a943954384a1a38193814381a0818031)) = box17503_4_gram1030_run0 := by decide +kernel

private def box17503_4_gram1030_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1030_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a94382a0a9854381a251215095a851a850a8))).map Grid.toRows)
private def box17503_4_gram1030_run8 : Option (Grid 11) := box17503_4_gram1030_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1030_run8_eq : (box17503_4_gram1030_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a28591a4a94382a0a9854381a251215095a851a850a8)) = box17503_4_gram1030_run8 := by decide +kernel

private def box17503_4_gram1030_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1030_run8.bind (run row17503Orientation.signs 7 0x321032a921a993a8a28591a4a943))).map Grid.toRows)
private def box17503_4_gram1030_run16 : Option (Grid 11) := box17503_4_gram1030_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1030_run16_eq : (box17503_4_gram1030_run8.bind (run row17503Orientation.signs 7 0x321032a921a993a8a28591a4a943)) = box17503_4_gram1030_run16 := by decide +kernel

private theorem box17503_4_gram1030_run : box17503_4_gram1029_left.bind (run row17503Orientation.signs 23 0x321032a921a993a8a28591a4a94382a0a9854381a251215095a851a850a8a943954384a1a38193814381a0818031) = box17503_4_gram1030_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a993a8a28591a4a94382a0a9854381a251215095a851a850a8a943954384a1a38193814381a0818031 box17503_4_gram1030_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a993a8a28591a4a94382a0a9854381a251215095a851a850a8 box17503_4_gram1030_run8_eq (box17503_4_gram1030_run16_eq))

def box17503_4_gram1030 : Tree 11 := .close 23 0x321032a921a993a8a28591a4a94382a0a9854381a251215095a851a850a8a943954384a1a38193814381a0818031
private theorem box17503_4_gram1030_checked : box17503_4_gram1030.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1029_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1030_run (by decide +kernel)

private def box17503_4_gram1031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1029_right.bind (run row17503Orientation.signs 8 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a941918021503210a98591a451a4a943905254a192a1938143819081a251a9419031215095a891a851a850a8a98591a4a943954384a150a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_4_gram1031_run0 : Option (Grid 11) := box17503_4_gram1031_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1031_run0_eq : (box17503_4_gram1029_right.bind (run row17503Orientation.signs 8 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a941918021503210a98591a451a4a943905254a192a1938143819081a251a9419031215095a891a851a850a8a98591a4a943954384a150a1a38193814381a08184318031)) = box17503_4_gram1031_run0 := by decide +kernel

private def box17503_4_gram1031_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1031_run0.bind (run row17503Orientation.signs 8 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a941918021503210a98591a451a4a943905254a192a1938143819081a251a9419031215095a891a851a850a8a98591a4a9439543))).map Grid.toRows)
private def box17503_4_gram1031_run8 : Option (Grid 11) := box17503_4_gram1031_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1031_run8_eq : (box17503_4_gram1031_run0.bind (run row17503Orientation.signs 8 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a941918021503210a98591a451a4a943905254a192a1938143819081a251a9419031215095a891a851a850a8a98591a4a9439543)) = box17503_4_gram1031_run8 := by decide +kernel

private def box17503_4_gram1031_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1031_run8.bind (run row17503Orientation.signs 8 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a941918021503210a98591a451a4a943905254a192a1938143819081a251a94190312150))).map Grid.toRows)
private def box17503_4_gram1031_run16 : Option (Grid 11) := box17503_4_gram1031_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1031_run16_eq : (box17503_4_gram1031_run8.bind (run row17503Orientation.signs 8 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a941918021503210a98591a451a4a943905254a192a1938143819081a251a94190312150)) = box17503_4_gram1031_run16 := by decide +kernel

private def box17503_4_gram1031_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1031_run16.bind (run row17503Orientation.signs 8 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a941918021503210a98591a451a4a943905254a1))).map Grid.toRows)
private def box17503_4_gram1031_run24 : Option (Grid 11) := box17503_4_gram1031_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1031_run24_eq : (box17503_4_gram1031_run16.bind (run row17503Orientation.signs 8 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a941918021503210a98591a451a4a943905254a1)) = box17503_4_gram1031_run24 := by decide +kernel

private def box17503_4_gram1031_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1031_run24.bind (run row17503Orientation.signs 8 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a9419180))).map Grid.toRows)
private def box17503_4_gram1031_run32 : Option (Grid 11) := box17503_4_gram1031_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1031_run32_eq : (box17503_4_gram1031_run24.bind (run row17503Orientation.signs 8 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a9419180)) = box17503_4_gram1031_run32 := by decide +kernel

private def box17503_4_gram1031_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1031_run32.bind (run row17503Orientation.signs 8 0x321021a932a82187729682a591a497a3))).map Grid.toRows)
private def box17503_4_gram1031_run40 : Option (Grid 11) := box17503_4_gram1031_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1031_run40_eq : (box17503_4_gram1031_run32.bind (run row17503Orientation.signs 8 0x321021a932a82187729682a591a497a3)) = box17503_4_gram1031_run40 := by decide +kernel

private theorem box17503_4_gram1031_run : box17503_4_gram1029_right.bind (run row17503Orientation.signs 48 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a941918021503210a98591a451a4a943905254a192a1938143819081a251a9419031215095a891a851a850a8a98591a4a943954384a150a1a38193814381a08184318031) = box17503_4_gram1031_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a941918021503210a98591a451a4a943905254a192a1938143819081a251a9419031215095a891a851a850a8a98591a4a943954384a150a1a38193814381a08184318031 box17503_4_gram1031_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a941918021503210a98591a451a4a943905254a192a1938143819081a251a9419031215095a891a851a850a8a98591a4a9439543 box17503_4_gram1031_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a941918021503210a98591a451a4a943905254a192a1938143819081a251a94190312150 box17503_4_gram1031_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a941918021503210a98591a451a4a943905254a1 box17503_4_gram1031_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a9419180 box17503_4_gram1031_run32_eq (box17503_4_gram1031_run40_eq)))))

def box17503_4_gram1031 : Tree 11 := .close 48 0x321021a932a82187729682a591a497a387a3a29392a1a3919381a251a941918021503210a98591a451a4a943905254a192a1938143819081a251a9419031215095a891a851a850a8a98591a4a943954384a150a1a38193814381a08184318031
private theorem box17503_4_gram1031_checked : box17503_4_gram1031.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1029_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1031_run (by decide +kernel)

def box17503_4_gram1029 : Tree 11 := .split 13 0x91a454a1a94191a451a454a1a94191a451a454a153a891a851a8 1 8 (159150930339178) box17503_4_gram1030 box17503_4_gram1031
private theorem box17503_4_gram1029_checked : box17503_4_gram1029.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1027_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1029_run box17503_4_gram1029_left_eq box17503_4_gram1029_right_eq box17503_4_gram1030_checked box17503_4_gram1031_checked

def box17503_4_gram1027 : Tree 11 := .split 3 0x51a484a1a371 8 10 (-81023708771913) box17503_4_gram1028 box17503_4_gram1029
private theorem box17503_4_gram1027_checked : box17503_4_gram1027.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1026_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1027_run box17503_4_gram1027_left_eq box17503_4_gram1027_right_eq box17503_4_gram1028_checked box17503_4_gram1029_checked

private def box17503_4_gram1032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1026_right.bind (run row17503Orientation.signs 8 0x9543a941504354a1938153a8519891a451a454a14381a371a94191a851a891a451a4718387a184a140a1a981a081))).map Grid.toRows)
private def box17503_4_gram1032_run0 : Option (Grid 11) := box17503_4_gram1032_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1032_run0_eq : (box17503_4_gram1026_right.bind (run row17503Orientation.signs 8 0x9543a941504354a1938153a8519891a451a454a14381a371a94191a851a891a451a4718387a184a140a1a981a081)) = box17503_4_gram1032_run0 := by decide +kernel

private def box17503_4_gram1032_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1032_run0.bind (run row17503Orientation.signs 8 0x9543a941504354a1938153a8519891a451a454a14381a371a94191a851a8))).map Grid.toRows)
private def box17503_4_gram1032_run8 : Option (Grid 11) := box17503_4_gram1032_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1032_run8_eq : (box17503_4_gram1032_run0.bind (run row17503Orientation.signs 8 0x9543a941504354a1938153a8519891a451a454a14381a371a94191a851a8)) = box17503_4_gram1032_run8 := by decide +kernel

private def box17503_4_gram1032_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1032_run8.bind (run row17503Orientation.signs 7 0x9543a941504354a1938153a85198))).map Grid.toRows)
private def box17503_4_gram1032_run16 : Option (Grid 11) := box17503_4_gram1032_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1032_run16_eq : (box17503_4_gram1032_run8.bind (run row17503Orientation.signs 7 0x9543a941504354a1938153a85198)) = box17503_4_gram1032_run16 := by decide +kernel

private theorem box17503_4_gram1032_run : box17503_4_gram1026_right.bind (run row17503Orientation.signs 23 0x9543a941504354a1938153a8519891a451a454a14381a371a94191a851a891a451a4718387a184a140a1a981a081) = box17503_4_gram1032_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9543a941504354a1938153a8519891a451a454a14381a371a94191a851a891a451a4718387a184a140a1a981a081 box17503_4_gram1032_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9543a941504354a1938153a8519891a451a454a14381a371a94191a851a8 box17503_4_gram1032_run8_eq (box17503_4_gram1032_run16_eq))

private def box17503_4_gram1032_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1032_run16 0 0 8 10 (-81023708771913) false).map Grid.toRows)
private def box17503_4_gram1032_left : Option (Grid 11) := box17503_4_gram1032_leftRows.map Grid.ofRows
private theorem box17503_4_gram1032_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1032_run16 0 0 8 10 (-81023708771913) false = box17503_4_gram1032_left := by decide +kernel

private def box17503_4_gram1032_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1032_run16 0 0 8 10 (-81023708771913) true).map Grid.toRows)
private def box17503_4_gram1032_right : Option (Grid 11) := box17503_4_gram1032_rightRows.map Grid.ofRows
private theorem box17503_4_gram1032_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1032_run16 0 0 8 10 (-81023708771913) true = box17503_4_gram1032_right := by decide +kernel

private def box17503_4_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1032_left.bind (run row17503Orientation.signs 8 0x9831931091a4a194905292a1a251a9419031215095a891a8a98591a451a454a1a94195a891a851a850a8a081))).map Grid.toRows)
private def box17503_4_gram1033_run0 : Option (Grid 11) := box17503_4_gram1033_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1033_run0_eq : (box17503_4_gram1032_left.bind (run row17503Orientation.signs 8 0x9831931091a4a194905292a1a251a9419031215095a891a8a98591a451a454a1a94195a891a851a850a8a081)) = box17503_4_gram1033_run0 := by decide +kernel

private def box17503_4_gram1033_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1033_run0.bind (run row17503Orientation.signs 8 0x9831931091a4a194905292a1a251a9419031215095a891a8a98591a4))).map Grid.toRows)
private def box17503_4_gram1033_run8 : Option (Grid 11) := box17503_4_gram1033_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1033_run8_eq : (box17503_4_gram1033_run0.bind (run row17503Orientation.signs 8 0x9831931091a4a194905292a1a251a9419031215095a891a8a98591a4)) = box17503_4_gram1033_run8 := by decide +kernel

private def box17503_4_gram1033_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1033_run8.bind (run row17503Orientation.signs 6 0x9831931091a4a194905292a1))).map Grid.toRows)
private def box17503_4_gram1033_run16 : Option (Grid 11) := box17503_4_gram1033_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1033_run16_eq : (box17503_4_gram1033_run8.bind (run row17503Orientation.signs 6 0x9831931091a4a194905292a1)) = box17503_4_gram1033_run16 := by decide +kernel

private theorem box17503_4_gram1033_run : box17503_4_gram1032_left.bind (run row17503Orientation.signs 22 0x9831931091a4a194905292a1a251a9419031215095a891a8a98591a451a454a1a94195a891a851a850a8a081) = box17503_4_gram1033_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9831931091a4a194905292a1a251a9419031215095a891a8a98591a451a454a1a94195a891a851a850a8a081 box17503_4_gram1033_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9831931091a4a194905292a1a251a9419031215095a891a8a98591a4 box17503_4_gram1033_run8_eq (box17503_4_gram1033_run16_eq))

def box17503_4_gram1033 : Tree 11 := .close 22 0x9831931091a4a194905292a1a251a9419031215095a891a8a98591a451a454a1a94195a891a851a850a8a081
private theorem box17503_4_gram1033_checked : box17503_4_gram1033.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1032_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1033_run (by decide +kernel)

private def box17503_4_gram1034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1032_right.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a4a94191a8a98595a850a8))).map Grid.toRows)
private def box17503_4_gram1034_run0 : Option (Grid 11) := box17503_4_gram1034_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1034_run0_eq : (box17503_4_gram1032_right.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a9419231903195a893a891a4a94191a8a98595a850a8)) = box17503_4_gram1034_run0 := by decide +kernel

private def box17503_4_gram1034_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1034_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a94192319031))).map Grid.toRows)
private def box17503_4_gram1034_run8 : Option (Grid 11) := box17503_4_gram1034_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1034_run8_eq : (box17503_4_gram1034_run0.bind (run row17503Orientation.signs 8 0x931093a891a49052a391a94192319031)) = box17503_4_gram1034_run8 := by decide +kernel

private theorem box17503_4_gram1034_run : box17503_4_gram1032_right.bind (run row17503Orientation.signs 16 0x931093a891a49052a391a9419231903195a893a891a4a94191a8a98595a850a8) = box17503_4_gram1034_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x931093a891a49052a391a9419231903195a893a891a4a94191a8a98595a850a8 box17503_4_gram1034_run0_eq (box17503_4_gram1034_run8_eq)

def box17503_4_gram1034 : Tree 11 := .close 16 0x931093a891a49052a391a9419231903195a893a891a4a94191a8a98595a850a8
private theorem box17503_4_gram1034_checked : box17503_4_gram1034.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1032_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1034_run (by decide +kernel)

def box17503_4_gram1032 : Tree 11 := .split 23 0x9543a941504354a1938153a8519891a451a454a14381a371a94191a851a891a451a4718387a184a140a1a981a081 8 10 (-81023708771913) box17503_4_gram1033 box17503_4_gram1034
private theorem box17503_4_gram1032_checked : box17503_4_gram1032.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1026_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1032_run box17503_4_gram1032_left_eq box17503_4_gram1032_right_eq box17503_4_gram1033_checked box17503_4_gram1034_checked

def box17503_4_gram1026 : Tree 11 := .split 1 0x8031 1 10 (157919275764189) box17503_4_gram1027 box17503_4_gram1032
private theorem box17503_4_gram1026_checked : box17503_4_gram1026.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1025_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1026_run box17503_4_gram1026_left_eq box17503_4_gram1026_right_eq box17503_4_gram1027_checked box17503_4_gram1032_checked

private def box17503_4_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1025_right.bind (run row17503Orientation.signs 8 0x91309310905292a19381a2519031215095a8a198509891a451a4a293905254a192a1a3919381a251a9419031215095a8a198519891a451a454a1a94191a850a8a985503195a8519891a451a495a39381a941a31091a891a4a981a0818031))).map Grid.toRows)
private def box17503_4_gram1035_run0 : Option (Grid 11) := box17503_4_gram1035_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1035_run0_eq : (box17503_4_gram1025_right.bind (run row17503Orientation.signs 8 0x91309310905292a19381a2519031215095a8a198509891a451a4a293905254a192a1a3919381a251a9419031215095a8a198519891a451a454a1a94191a850a8a985503195a8519891a451a495a39381a941a31091a891a4a981a0818031)) = box17503_4_gram1035_run0 := by decide +kernel

private def box17503_4_gram1035_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1035_run0.bind (run row17503Orientation.signs 8 0x91309310905292a19381a2519031215095a8a198509891a451a4a293905254a192a1a3919381a251a9419031215095a8a198519891a451a454a1a94191a850a8a985503195a8519891a451a495a3))).map Grid.toRows)
private def box17503_4_gram1035_run8 : Option (Grid 11) := box17503_4_gram1035_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1035_run8_eq : (box17503_4_gram1035_run0.bind (run row17503Orientation.signs 8 0x91309310905292a19381a2519031215095a8a198509891a451a4a293905254a192a1a3919381a251a9419031215095a8a198519891a451a454a1a94191a850a8a985503195a8519891a451a495a3)) = box17503_4_gram1035_run8 := by decide +kernel

private def box17503_4_gram1035_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1035_run8.bind (run row17503Orientation.signs 8 0x91309310905292a19381a2519031215095a8a198509891a451a4a293905254a192a1a3919381a251a9419031215095a8a198519891a451a454a1a94191a8))).map Grid.toRows)
private def box17503_4_gram1035_run16 : Option (Grid 11) := box17503_4_gram1035_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1035_run16_eq : (box17503_4_gram1035_run8.bind (run row17503Orientation.signs 8 0x91309310905292a19381a2519031215095a8a198509891a451a4a293905254a192a1a3919381a251a9419031215095a8a198519891a451a454a1a94191a8)) = box17503_4_gram1035_run16 := by decide +kernel

private def box17503_4_gram1035_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1035_run16.bind (run row17503Orientation.signs 8 0x91309310905292a19381a2519031215095a8a198509891a451a4a293905254a192a1a3919381a251a94190312150))).map Grid.toRows)
private def box17503_4_gram1035_run24 : Option (Grid 11) := box17503_4_gram1035_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1035_run24_eq : (box17503_4_gram1035_run16.bind (run row17503Orientation.signs 8 0x91309310905292a19381a2519031215095a8a198509891a451a4a293905254a192a1a3919381a251a94190312150)) = box17503_4_gram1035_run24 := by decide +kernel

private def box17503_4_gram1035_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1035_run24.bind (run row17503Orientation.signs 8 0x91309310905292a19381a2519031215095a8a198509891a451a4a2939052))).map Grid.toRows)
private def box17503_4_gram1035_run32 : Option (Grid 11) := box17503_4_gram1035_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1035_run32_eq : (box17503_4_gram1035_run24.bind (run row17503Orientation.signs 8 0x91309310905292a19381a2519031215095a8a198509891a451a4a2939052)) = box17503_4_gram1035_run32 := by decide +kernel

private def box17503_4_gram1035_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1035_run32.bind (run row17503Orientation.signs 7 0x91309310905292a19381a2519031))).map Grid.toRows)
private def box17503_4_gram1035_run40 : Option (Grid 11) := box17503_4_gram1035_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1035_run40_eq : (box17503_4_gram1035_run32.bind (run row17503Orientation.signs 7 0x91309310905292a19381a2519031)) = box17503_4_gram1035_run40 := by decide +kernel

private theorem box17503_4_gram1035_run : box17503_4_gram1025_right.bind (run row17503Orientation.signs 47 0x91309310905292a19381a2519031215095a8a198509891a451a4a293905254a192a1a3919381a251a9419031215095a8a198519891a451a454a1a94191a850a8a985503195a8519891a451a495a39381a941a31091a891a4a981a0818031) = box17503_4_gram1035_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x91309310905292a19381a2519031215095a8a198509891a451a4a293905254a192a1a3919381a251a9419031215095a8a198519891a451a454a1a94191a850a8a985503195a8519891a451a495a39381a941a31091a891a4a981a0818031 box17503_4_gram1035_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x91309310905292a19381a2519031215095a8a198509891a451a4a293905254a192a1a3919381a251a9419031215095a8a198519891a451a454a1a94191a850a8a985503195a8519891a451a495a3 box17503_4_gram1035_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x91309310905292a19381a2519031215095a8a198509891a451a4a293905254a192a1a3919381a251a9419031215095a8a198519891a451a454a1a94191a8 box17503_4_gram1035_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x91309310905292a19381a2519031215095a8a198509891a451a4a293905254a192a1a3919381a251a94190312150 box17503_4_gram1035_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x91309310905292a19381a2519031215095a8a198509891a451a4a2939052 box17503_4_gram1035_run32_eq (box17503_4_gram1035_run40_eq)))))

def box17503_4_gram1035 : Tree 11 := .close 47 0x91309310905292a19381a2519031215095a8a198509891a451a4a293905254a192a1a3919381a251a9419031215095a8a198519891a451a454a1a94191a850a8a985503195a8519891a451a495a39381a941a31091a891a4a981a0818031
private theorem box17503_4_gram1035_checked : box17503_4_gram1035.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1025_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1035_run (by decide +kernel)

def box17503_4_gram1025 : Tree 11 := .split 1 0x53a8 1 8 (171556306646228) box17503_4_gram1026 box17503_4_gram1035
private theorem box17503_4_gram1025_checked : box17503_4_gram1025.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1024_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1025_run box17503_4_gram1025_left_eq box17503_4_gram1025_right_eq box17503_4_gram1026_checked box17503_4_gram1035_checked

private theorem box17503_4_gram1036_run : box17503_4_gram1024_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram1024_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram1024_right

private def box17503_4_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1024_right 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram1036_left : Option (Grid 11) := box17503_4_gram1036_leftRows.map Grid.ofRows
private theorem box17503_4_gram1036_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1024_right 0 0 1 8 (171556306646228) false = box17503_4_gram1036_left := by decide +kernel

private def box17503_4_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1024_right 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram1036_right : Option (Grid 11) := box17503_4_gram1036_rightRows.map Grid.ofRows
private theorem box17503_4_gram1036_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1024_right 0 0 1 8 (171556306646228) true = box17503_4_gram1036_right := by decide +kernel

private theorem box17503_4_gram1037_run : box17503_4_gram1036_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram1036_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram1036_left

private def box17503_4_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1036_left 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram1037_left : Option (Grid 11) := box17503_4_gram1037_leftRows.map Grid.ofRows
private theorem box17503_4_gram1037_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1036_left 0 0 1 10 (157919275764189) false = box17503_4_gram1037_left := by decide +kernel

private def box17503_4_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1036_left 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram1037_right : Option (Grid 11) := box17503_4_gram1037_rightRows.map Grid.ofRows
private theorem box17503_4_gram1037_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1036_left 0 0 1 10 (157919275764189) true = box17503_4_gram1037_right := by decide +kernel

private def box17503_4_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1037_left.bind (run row17503Orientation.signs 4 0x903191a451a49381))).map Grid.toRows)
private def box17503_4_gram1038_run0 : Option (Grid 11) := box17503_4_gram1038_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1038_run0_eq : (box17503_4_gram1037_left.bind (run row17503Orientation.signs 4 0x903191a451a49381)) = box17503_4_gram1038_run0 := by decide +kernel

private theorem box17503_4_gram1038_run : box17503_4_gram1037_left.bind (run row17503Orientation.signs 4 0x903191a451a49381) = box17503_4_gram1038_run0 :=
  box17503_4_gram1038_run0_eq

private def box17503_4_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1038_run0 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram1038_left : Option (Grid 11) := box17503_4_gram1038_leftRows.map Grid.ofRows
private theorem box17503_4_gram1038_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1038_run0 0 0 8 10 (-55391853107821) false = box17503_4_gram1038_left := by decide +kernel

private def box17503_4_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1038_run0 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram1038_right : Option (Grid 11) := box17503_4_gram1038_rightRows.map Grid.ofRows
private theorem box17503_4_gram1038_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1038_run0 0 0 8 10 (-55391853107821) true = box17503_4_gram1038_right := by decide +kernel

private def box17503_4_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1038_left.bind (run row17503Orientation.signs 8 0x84a184a591a454a1a251a94153a891a851a8))).map Grid.toRows)
private def box17503_4_gram1039_run0 : Option (Grid 11) := box17503_4_gram1039_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1039_run0_eq : (box17503_4_gram1038_left.bind (run row17503Orientation.signs 8 0x84a184a591a454a1a251a94153a891a851a8)) = box17503_4_gram1039_run0 := by decide +kernel

private def box17503_4_gram1039_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1039_run0.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_4_gram1039_run8 : Option (Grid 11) := box17503_4_gram1039_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1039_run8_eq : (box17503_4_gram1039_run0.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_4_gram1039_run8 := by decide +kernel

private theorem box17503_4_gram1039_run : box17503_4_gram1038_left.bind (run row17503Orientation.signs 9 0x84a184a591a454a1a251a94153a891a851a8) = box17503_4_gram1039_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x84a184a591a454a1a251a94153a891a851a8 box17503_4_gram1039_run0_eq (box17503_4_gram1039_run8_eq)

private def box17503_4_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1039_run8 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1039_left : Option (Grid 11) := box17503_4_gram1039_leftRows.map Grid.ofRows
private theorem box17503_4_gram1039_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1039_run8 0 0 1 8 (159150930339178) false = box17503_4_gram1039_left := by decide +kernel

private def box17503_4_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1039_run8 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1039_right : Option (Grid 11) := box17503_4_gram1039_rightRows.map Grid.ofRows
private theorem box17503_4_gram1039_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1039_run8 0 0 1 8 (159150930339178) true = box17503_4_gram1039_right := by decide +kernel

private def box17503_4_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1039_left.bind (run row17503Orientation.signs 8 0x4098905292a1213032a995a893a8a285a94395434381408182a093a850a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1040_run0 : Option (Grid 11) := box17503_4_gram1040_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1040_run0_eq : (box17503_4_gram1039_left.bind (run row17503Orientation.signs 8 0x4098905292a1213032a995a893a8a285a94395434381408182a093a850a8a94384a1a981a38193814381a0818031)) = box17503_4_gram1040_run0 := by decide +kernel

private def box17503_4_gram1040_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1040_run0.bind (run row17503Orientation.signs 8 0x4098905292a1213032a995a893a8a285a94395434381408182a093a850a8))).map Grid.toRows)
private def box17503_4_gram1040_run8 : Option (Grid 11) := box17503_4_gram1040_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1040_run8_eq : (box17503_4_gram1040_run0.bind (run row17503Orientation.signs 8 0x4098905292a1213032a995a893a8a285a94395434381408182a093a850a8)) = box17503_4_gram1040_run8 := by decide +kernel

private def box17503_4_gram1040_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1040_run8.bind (run row17503Orientation.signs 7 0x4098905292a1213032a995a893a8))).map Grid.toRows)
private def box17503_4_gram1040_run16 : Option (Grid 11) := box17503_4_gram1040_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1040_run16_eq : (box17503_4_gram1040_run8.bind (run row17503Orientation.signs 7 0x4098905292a1213032a995a893a8)) = box17503_4_gram1040_run16 := by decide +kernel

private theorem box17503_4_gram1040_run : box17503_4_gram1039_left.bind (run row17503Orientation.signs 23 0x4098905292a1213032a995a893a8a285a94395434381408182a093a850a8a94384a1a981a38193814381a0818031) = box17503_4_gram1040_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x4098905292a1213032a995a893a8a285a94395434381408182a093a850a8a94384a1a981a38193814381a0818031 box17503_4_gram1040_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x4098905292a1213032a995a893a8a285a94395434381408182a093a850a8 box17503_4_gram1040_run8_eq (box17503_4_gram1040_run16_eq))

def box17503_4_gram1040 : Tree 11 := .close 23 0x4098905292a1213032a995a893a8a285a94395434381408182a093a850a8a94384a1a981a38193814381a0818031
private theorem box17503_4_gram1040_checked : box17503_4_gram1040.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1039_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1040_run (by decide +kernel)

private def box17503_4_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1039_right.bind (run row17503Orientation.signs 8 0x312021a932a821988295a285928591a482a095a8a985a285a943438182a095a893a8a943954384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1041_run0 : Option (Grid 11) := box17503_4_gram1041_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1041_run0_eq : (box17503_4_gram1039_right.bind (run row17503Orientation.signs 8 0x312021a932a821988295a285928591a482a095a8a985a285a943438182a095a893a8a943954384a1a981a38193814381a0818031)) = box17503_4_gram1041_run0 := by decide +kernel

private def box17503_4_gram1041_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1041_run0.bind (run row17503Orientation.signs 8 0x312021a932a821988295a285928591a482a095a8a985a285a943438182a095a893a8a943))).map Grid.toRows)
private def box17503_4_gram1041_run8 : Option (Grid 11) := box17503_4_gram1041_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1041_run8_eq : (box17503_4_gram1041_run0.bind (run row17503Orientation.signs 8 0x312021a932a821988295a285928591a482a095a8a985a285a943438182a095a893a8a943)) = box17503_4_gram1041_run8 := by decide +kernel

private def box17503_4_gram1041_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1041_run8.bind (run row17503Orientation.signs 8 0x312021a932a821988295a285928591a482a095a8))).map Grid.toRows)
private def box17503_4_gram1041_run16 : Option (Grid 11) := box17503_4_gram1041_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1041_run16_eq : (box17503_4_gram1041_run8.bind (run row17503Orientation.signs 8 0x312021a932a821988295a285928591a482a095a8)) = box17503_4_gram1041_run16 := by decide +kernel

private def box17503_4_gram1041_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1041_run16.bind (run row17503Orientation.signs 2 0x312021a9))).map Grid.toRows)
private def box17503_4_gram1041_run24 : Option (Grid 11) := box17503_4_gram1041_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1041_run24_eq : (box17503_4_gram1041_run16.bind (run row17503Orientation.signs 2 0x312021a9)) = box17503_4_gram1041_run24 := by decide +kernel

private theorem box17503_4_gram1041_run : box17503_4_gram1039_right.bind (run row17503Orientation.signs 26 0x312021a932a821988295a285928591a482a095a8a985a285a943438182a095a893a8a943954384a1a981a38193814381a0818031) = box17503_4_gram1041_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312021a932a821988295a285928591a482a095a8a985a285a943438182a095a893a8a943954384a1a981a38193814381a0818031 box17503_4_gram1041_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312021a932a821988295a285928591a482a095a8a985a285a943438182a095a893a8a943 box17503_4_gram1041_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312021a932a821988295a285928591a482a095a8 box17503_4_gram1041_run16_eq (box17503_4_gram1041_run24_eq)))

def box17503_4_gram1041 : Tree 11 := .close 26 0x312021a932a821988295a285928591a482a095a8a985a285a943438182a095a893a8a943954384a1a981a38193814381a0818031
private theorem box17503_4_gram1041_checked : box17503_4_gram1041.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1039_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1041_run (by decide +kernel)

def box17503_4_gram1039 : Tree 11 := .split 9 0x84a184a591a454a1a251a94153a891a851a8 1 8 (159150930339178) box17503_4_gram1040 box17503_4_gram1041
private theorem box17503_4_gram1039_checked : box17503_4_gram1039.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1038_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1039_run box17503_4_gram1039_left_eq box17503_4_gram1039_right_eq box17503_4_gram1040_checked box17503_4_gram1041_checked

private def box17503_4_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1038_right.bind (run row17503Orientation.signs 2 0xa25151a8))).map Grid.toRows)
private def box17503_4_gram1042_run0 : Option (Grid 11) := box17503_4_gram1042_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1042_run0_eq : (box17503_4_gram1038_right.bind (run row17503Orientation.signs 2 0xa25151a8)) = box17503_4_gram1042_run0 := by decide +kernel

private theorem box17503_4_gram1042_run : box17503_4_gram1038_right.bind (run row17503Orientation.signs 2 0xa25151a8) = box17503_4_gram1042_run0 :=
  box17503_4_gram1042_run0_eq

private def box17503_4_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1042_run0 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1042_left : Option (Grid 11) := box17503_4_gram1042_leftRows.map Grid.ofRows
private theorem box17503_4_gram1042_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1042_run0 0 0 1 8 (159150930339178) false = box17503_4_gram1042_left := by decide +kernel

private def box17503_4_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1042_run0 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1042_right : Option (Grid 11) := box17503_4_gram1042_rightRows.map Grid.ofRows
private theorem box17503_4_gram1042_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1042_run0 0 0 1 8 (159150930339178) true = box17503_4_gram1042_right := by decide +kernel

private def box17503_4_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1042_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_4_gram1043_run0 : Option (Grid 11) := box17503_4_gram1043_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1043_run0_eq : (box17503_4_gram1042_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031)) = box17503_4_gram1043_run0 := by decide +kernel

private def box17503_4_gram1043_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1043_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a8))).map Grid.toRows)
private def box17503_4_gram1043_run8 : Option (Grid 11) := box17503_4_gram1043_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1043_run8_eq : (box17503_4_gram1043_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408182a053a851a8)) = box17503_4_gram1043_run8 := by decide +kernel

private def box17503_4_gram1043_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1043_run8.bind (run row17503Orientation.signs 3 0x809490529285))).map Grid.toRows)
private def box17503_4_gram1043_run16 : Option (Grid 11) := box17503_4_gram1043_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1043_run16_eq : (box17503_4_gram1043_run8.bind (run row17503Orientation.signs 3 0x809490529285)) = box17503_4_gram1043_run16 := by decide +kernel

private theorem box17503_4_gram1043_run : box17503_4_gram1042_left.bind (run row17503Orientation.signs 19 0x809490529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031) = box17503_4_gram1043_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031 box17503_4_gram1043_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490529285954354a193814381408182a053a851a8 box17503_4_gram1043_run8_eq (box17503_4_gram1043_run16_eq))

def box17503_4_gram1043 : Tree 11 := .close 19 0x809490529285954354a193814381408182a053a851a850a89184918384a1a3819381a0818031
private theorem box17503_4_gram1043_checked : box17503_4_gram1043.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1042_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1043_run (by decide +kernel)

private def box17503_4_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1042_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a285928591a4a94382a095a893a8a985a285a943954354a193814381a94182a053a89184918384a1a381a0818031))).map Grid.toRows)
private def box17503_4_gram1044_run0 : Option (Grid 11) := box17503_4_gram1044_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1044_run0_eq : (box17503_4_gram1042_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a285928591a4a94382a095a893a8a985a285a943954354a193814381a94182a053a89184918384a1a381a0818031)) = box17503_4_gram1044_run0 := by decide +kernel

private def box17503_4_gram1044_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1044_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a285928591a4a94382a095a893a8a985a285a943954354a193814381a941))).map Grid.toRows)
private def box17503_4_gram1044_run8 : Option (Grid 11) := box17503_4_gram1044_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1044_run8_eq : (box17503_4_gram1044_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a285928591a4a94382a095a893a8a985a285a943954354a193814381a941)) = box17503_4_gram1044_run8 := by decide +kernel

private def box17503_4_gram1044_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1044_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a285928591a4a94382a095a893a8))).map Grid.toRows)
private def box17503_4_gram1044_run16 : Option (Grid 11) := box17503_4_gram1044_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1044_run16_eq : (box17503_4_gram1044_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295a285928591a4a94382a095a893a8)) = box17503_4_gram1044_run16 := by decide +kernel

private def box17503_4_gram1044_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1044_run16.bind (run row17503Orientation.signs 5 0x312032a921a993a8a298))).map Grid.toRows)
private def box17503_4_gram1044_run24 : Option (Grid 11) := box17503_4_gram1044_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1044_run24_eq : (box17503_4_gram1044_run16.bind (run row17503Orientation.signs 5 0x312032a921a993a8a298)) = box17503_4_gram1044_run24 := by decide +kernel

private theorem box17503_4_gram1044_run : box17503_4_gram1042_right.bind (run row17503Orientation.signs 29 0x312032a921a993a8a2988295a285928591a4a94382a095a893a8a985a285a943954354a193814381a94182a053a89184918384a1a381a0818031) = box17503_4_gram1044_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x312032a921a993a8a2988295a285928591a4a94382a095a893a8a985a285a943954354a193814381a94182a053a89184918384a1a381a0818031 box17503_4_gram1044_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x312032a921a993a8a2988295a285928591a4a94382a095a893a8a985a285a943954354a193814381a941 box17503_4_gram1044_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a921a993a8a2988295a285928591a4a94382a095a893a8 box17503_4_gram1044_run16_eq (box17503_4_gram1044_run24_eq)))

def box17503_4_gram1044 : Tree 11 := .close 29 0x312032a921a993a8a2988295a285928591a4a94382a095a893a8a985a285a943954354a193814381a94182a053a89184918384a1a381a0818031
private theorem box17503_4_gram1044_checked : box17503_4_gram1044.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1042_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1044_run (by decide +kernel)

def box17503_4_gram1042 : Tree 11 := .split 2 0xa25151a8 1 8 (159150930339178) box17503_4_gram1043 box17503_4_gram1044
private theorem box17503_4_gram1042_checked : box17503_4_gram1042.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1038_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1042_run box17503_4_gram1042_left_eq box17503_4_gram1042_right_eq box17503_4_gram1043_checked box17503_4_gram1044_checked

def box17503_4_gram1038 : Tree 11 := .split 4 0x903191a451a49381 8 10 (-55391853107821) box17503_4_gram1039 box17503_4_gram1042
private theorem box17503_4_gram1038_checked : box17503_4_gram1038.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1037_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1038_run box17503_4_gram1038_left_eq box17503_4_gram1038_right_eq box17503_4_gram1039_checked box17503_4_gram1042_checked

private def box17503_4_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1037_right.bind (run row17503Orientation.signs 5 0x54a151a454a151a851a4))).map Grid.toRows)
private def box17503_4_gram1045_run0 : Option (Grid 11) := box17503_4_gram1045_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1045_run0_eq : (box17503_4_gram1037_right.bind (run row17503Orientation.signs 5 0x54a151a454a151a851a4)) = box17503_4_gram1045_run0 := by decide +kernel

private theorem box17503_4_gram1045_run : box17503_4_gram1037_right.bind (run row17503Orientation.signs 5 0x54a151a454a151a851a4) = box17503_4_gram1045_run0 :=
  box17503_4_gram1045_run0_eq

private def box17503_4_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1045_run0 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram1045_left : Option (Grid 11) := box17503_4_gram1045_leftRows.map Grid.ofRows
private theorem box17503_4_gram1045_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1045_run0 0 0 8 10 (-55391853107821) false = box17503_4_gram1045_left := by decide +kernel

private def box17503_4_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1045_run0 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram1045_right : Option (Grid 11) := box17503_4_gram1045_rightRows.map Grid.ofRows
private theorem box17503_4_gram1045_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1045_run0 0 0 8 10 (-55391853107821) true = box17503_4_gram1045_right := by decide +kernel

private def box17503_4_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1045_left.bind (run row17503Orientation.signs 8 0x84a591a4504354a14381a251a94184a591a451a454a1938153a891a851a884a140a1a381))).map Grid.toRows)
private def box17503_4_gram1046_run0 : Option (Grid 11) := box17503_4_gram1046_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1046_run0_eq : (box17503_4_gram1045_left.bind (run row17503Orientation.signs 8 0x84a591a4504354a14381a251a94184a591a451a454a1938153a891a851a884a140a1a381)) = box17503_4_gram1046_run0 := by decide +kernel

private def box17503_4_gram1046_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1046_run0.bind (run row17503Orientation.signs 8 0x84a591a4504354a14381a251a94184a591a451a4))).map Grid.toRows)
private def box17503_4_gram1046_run8 : Option (Grid 11) := box17503_4_gram1046_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1046_run8_eq : (box17503_4_gram1046_run0.bind (run row17503Orientation.signs 8 0x84a591a4504354a14381a251a94184a591a451a4)) = box17503_4_gram1046_run8 := by decide +kernel

private def box17503_4_gram1046_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1046_run8.bind (run row17503Orientation.signs 2 0x84a591a4))).map Grid.toRows)
private def box17503_4_gram1046_run16 : Option (Grid 11) := box17503_4_gram1046_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1046_run16_eq : (box17503_4_gram1046_run8.bind (run row17503Orientation.signs 2 0x84a591a4)) = box17503_4_gram1046_run16 := by decide +kernel

private theorem box17503_4_gram1046_run : box17503_4_gram1045_left.bind (run row17503Orientation.signs 18 0x84a591a4504354a14381a251a94184a591a451a454a1938153a891a851a884a140a1a381) = box17503_4_gram1046_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x84a591a4504354a14381a251a94184a591a451a454a1938153a891a851a884a140a1a381 box17503_4_gram1046_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x84a591a4504354a14381a251a94184a591a451a4 box17503_4_gram1046_run8_eq (box17503_4_gram1046_run16_eq))

private def box17503_4_gram1046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1046_run16 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1046_left : Option (Grid 11) := box17503_4_gram1046_leftRows.map Grid.ofRows
private theorem box17503_4_gram1046_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1046_run16 0 0 1 8 (159150930339178) false = box17503_4_gram1046_left := by decide +kernel

private def box17503_4_gram1046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1046_run16 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1046_right : Option (Grid 11) := box17503_4_gram1046_rightRows.map Grid.ofRows
private theorem box17503_4_gram1046_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1046_run16 0 0 1 8 (159150930339178) true = box17503_4_gram1046_right := by decide +kernel

private def box17503_4_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1046_left.bind (run row17503Orientation.signs 8 0xa921a28091802130321032a993a891a890a88295a285928591a4a94390524381923182a0215095a893a851a850a8a98591a4a943954384a1a38193814381a08190318031))).map Grid.toRows)
private def box17503_4_gram1047_run0 : Option (Grid 11) := box17503_4_gram1047_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1047_run0_eq : (box17503_4_gram1046_left.bind (run row17503Orientation.signs 8 0xa921a28091802130321032a993a891a890a88295a285928591a4a94390524381923182a0215095a893a851a850a8a98591a4a943954384a1a38193814381a08190318031)) = box17503_4_gram1047_run0 := by decide +kernel

private def box17503_4_gram1047_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1047_run0.bind (run row17503Orientation.signs 8 0xa921a28091802130321032a993a891a890a88295a285928591a4a94390524381923182a0215095a893a851a850a8a98591a4a943))).map Grid.toRows)
private def box17503_4_gram1047_run8 : Option (Grid 11) := box17503_4_gram1047_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1047_run8_eq : (box17503_4_gram1047_run0.bind (run row17503Orientation.signs 8 0xa921a28091802130321032a993a891a890a88295a285928591a4a94390524381923182a0215095a893a851a850a8a98591a4a943)) = box17503_4_gram1047_run8 := by decide +kernel

private def box17503_4_gram1047_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1047_run8.bind (run row17503Orientation.signs 8 0xa921a28091802130321032a993a891a890a88295a285928591a4a94390524381923182a0))).map Grid.toRows)
private def box17503_4_gram1047_run16 : Option (Grid 11) := box17503_4_gram1047_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1047_run16_eq : (box17503_4_gram1047_run8.bind (run row17503Orientation.signs 8 0xa921a28091802130321032a993a891a890a88295a285928591a4a94390524381923182a0)) = box17503_4_gram1047_run16 := by decide +kernel

private def box17503_4_gram1047_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1047_run16.bind (run row17503Orientation.signs 8 0xa921a28091802130321032a993a891a890a88295))).map Grid.toRows)
private def box17503_4_gram1047_run24 : Option (Grid 11) := box17503_4_gram1047_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1047_run24_eq : (box17503_4_gram1047_run16.bind (run row17503Orientation.signs 8 0xa921a28091802130321032a993a891a890a88295)) = box17503_4_gram1047_run24 := by decide +kernel

private def box17503_4_gram1047_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1047_run24.bind (run row17503Orientation.signs 2 0xa921a280))).map Grid.toRows)
private def box17503_4_gram1047_run32 : Option (Grid 11) := box17503_4_gram1047_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1047_run32_eq : (box17503_4_gram1047_run24.bind (run row17503Orientation.signs 2 0xa921a280)) = box17503_4_gram1047_run32 := by decide +kernel

private theorem box17503_4_gram1047_run : box17503_4_gram1046_left.bind (run row17503Orientation.signs 34 0xa921a28091802130321032a993a891a890a88295a285928591a4a94390524381923182a0215095a893a851a850a8a98591a4a943954384a1a38193814381a08190318031) = box17503_4_gram1047_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa921a28091802130321032a993a891a890a88295a285928591a4a94390524381923182a0215095a893a851a850a8a98591a4a943954384a1a38193814381a08190318031 box17503_4_gram1047_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa921a28091802130321032a993a891a890a88295a285928591a4a94390524381923182a0215095a893a851a850a8a98591a4a943 box17503_4_gram1047_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa921a28091802130321032a993a891a890a88295a285928591a4a94390524381923182a0 box17503_4_gram1047_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa921a28091802130321032a993a891a890a88295 box17503_4_gram1047_run24_eq (box17503_4_gram1047_run32_eq))))

def box17503_4_gram1047 : Tree 11 := .close 34 0xa921a28091802130321032a993a891a890a88295a285928591a4a94390524381923182a0215095a893a851a850a8a98591a4a943954384a1a38193814381a08190318031
private theorem box17503_4_gram1047_checked : box17503_4_gram1047.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1046_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1047_run (by decide +kernel)

private def box17503_4_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1046_right.bind (run row17503Orientation.signs 8 0x80919031918093a891a4a943905292a14381a251a9419031215095a893a891a851a850a8a98591a4a943954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1048_run0 : Option (Grid 11) := box17503_4_gram1048_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1048_run0_eq : (box17503_4_gram1046_right.bind (run row17503Orientation.signs 8 0x80919031918093a891a4a943905292a14381a251a9419031215095a893a891a851a850a8a98591a4a943954384a1a38193814381a0818031)) = box17503_4_gram1048_run0 := by decide +kernel

private def box17503_4_gram1048_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1048_run0.bind (run row17503Orientation.signs 8 0x80919031918093a891a4a943905292a14381a251a9419031215095a893a891a851a850a8a98591a4))).map Grid.toRows)
private def box17503_4_gram1048_run8 : Option (Grid 11) := box17503_4_gram1048_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1048_run8_eq : (box17503_4_gram1048_run0.bind (run row17503Orientation.signs 8 0x80919031918093a891a4a943905292a14381a251a9419031215095a893a891a851a850a8a98591a4)) = box17503_4_gram1048_run8 := by decide +kernel

private def box17503_4_gram1048_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1048_run8.bind (run row17503Orientation.signs 8 0x80919031918093a891a4a943905292a14381a251a9419031))).map Grid.toRows)
private def box17503_4_gram1048_run16 : Option (Grid 11) := box17503_4_gram1048_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1048_run16_eq : (box17503_4_gram1048_run8.bind (run row17503Orientation.signs 8 0x80919031918093a891a4a943905292a14381a251a9419031)) = box17503_4_gram1048_run16 := by decide +kernel

private def box17503_4_gram1048_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1048_run16.bind (run row17503Orientation.signs 4 0x80919031918093a8))).map Grid.toRows)
private def box17503_4_gram1048_run24 : Option (Grid 11) := box17503_4_gram1048_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1048_run24_eq : (box17503_4_gram1048_run16.bind (run row17503Orientation.signs 4 0x80919031918093a8)) = box17503_4_gram1048_run24 := by decide +kernel

private theorem box17503_4_gram1048_run : box17503_4_gram1046_right.bind (run row17503Orientation.signs 28 0x80919031918093a891a4a943905292a14381a251a9419031215095a893a891a851a850a8a98591a4a943954384a1a38193814381a0818031) = box17503_4_gram1048_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x80919031918093a891a4a943905292a14381a251a9419031215095a893a891a851a850a8a98591a4a943954384a1a38193814381a0818031 box17503_4_gram1048_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x80919031918093a891a4a943905292a14381a251a9419031215095a893a891a851a850a8a98591a4 box17503_4_gram1048_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x80919031918093a891a4a943905292a14381a251a9419031 box17503_4_gram1048_run16_eq (box17503_4_gram1048_run24_eq)))

def box17503_4_gram1048 : Tree 11 := .close 28 0x80919031918093a891a4a943905292a14381a251a9419031215095a893a891a851a850a8a98591a4a943954384a1a38193814381a0818031
private theorem box17503_4_gram1048_checked : box17503_4_gram1048.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1046_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1048_run (by decide +kernel)

def box17503_4_gram1046 : Tree 11 := .split 18 0x84a591a4504354a14381a251a94184a591a451a454a1938153a891a851a884a140a1a381 1 8 (159150930339178) box17503_4_gram1047 box17503_4_gram1048
private theorem box17503_4_gram1046_checked : box17503_4_gram1046.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1045_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1046_run box17503_4_gram1046_left_eq box17503_4_gram1046_right_eq box17503_4_gram1047_checked box17503_4_gram1048_checked

private def box17503_4_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1045_right.bind (run row17503Orientation.signs 8 0x903191a49381a251a94191a4a94191a484a191a851a884a5))).map Grid.toRows)
private def box17503_4_gram1049_run0 : Option (Grid 11) := box17503_4_gram1049_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1049_run0_eq : (box17503_4_gram1045_right.bind (run row17503Orientation.signs 8 0x903191a49381a251a94191a4a94191a484a191a851a884a5)) = box17503_4_gram1049_run0 := by decide +kernel

private def box17503_4_gram1049_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1049_run0.bind (run row17503Orientation.signs 4 0x903191a49381a251))).map Grid.toRows)
private def box17503_4_gram1049_run8 : Option (Grid 11) := box17503_4_gram1049_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1049_run8_eq : (box17503_4_gram1049_run0.bind (run row17503Orientation.signs 4 0x903191a49381a251)) = box17503_4_gram1049_run8 := by decide +kernel

private theorem box17503_4_gram1049_run : box17503_4_gram1045_right.bind (run row17503Orientation.signs 12 0x903191a49381a251a94191a4a94191a484a191a851a884a5) = box17503_4_gram1049_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x903191a49381a251a94191a4a94191a484a191a851a884a5 box17503_4_gram1049_run0_eq (box17503_4_gram1049_run8_eq)

private def box17503_4_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1049_run8 0 0 1 8 (159150930339178) false).map Grid.toRows)
private def box17503_4_gram1049_left : Option (Grid 11) := box17503_4_gram1049_leftRows.map Grid.ofRows
private theorem box17503_4_gram1049_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1049_run8 0 0 1 8 (159150930339178) false = box17503_4_gram1049_left := by decide +kernel

private def box17503_4_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1049_run8 0 0 1 8 (159150930339178) true).map Grid.toRows)
private def box17503_4_gram1049_right : Option (Grid 11) := box17503_4_gram1049_rightRows.map Grid.ofRows
private theorem box17503_4_gram1049_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1049_run8 0 0 1 8 (159150930339178) true = box17503_4_gram1049_right := by decide +kernel

private def box17503_4_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1049_left.bind (run row17503Orientation.signs 8 0x409880944093905295a893a89285a943954354a14381408182a093a853a851a890a850a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1050_run0 : Option (Grid 11) := box17503_4_gram1050_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1050_run0_eq : (box17503_4_gram1049_left.bind (run row17503Orientation.signs 8 0x409880944093905295a893a89285a943954354a14381408182a093a853a851a890a850a8a94384a1a981a38193814381a0818031)) = box17503_4_gram1050_run0 := by decide +kernel

private def box17503_4_gram1050_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1050_run0.bind (run row17503Orientation.signs 8 0x409880944093905295a893a89285a943954354a14381408182a093a853a851a890a850a8))).map Grid.toRows)
private def box17503_4_gram1050_run8 : Option (Grid 11) := box17503_4_gram1050_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1050_run8_eq : (box17503_4_gram1050_run0.bind (run row17503Orientation.signs 8 0x409880944093905295a893a89285a943954354a14381408182a093a853a851a890a850a8)) = box17503_4_gram1050_run8 := by decide +kernel

private def box17503_4_gram1050_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1050_run8.bind (run row17503Orientation.signs 8 0x409880944093905295a893a89285a943954354a1))).map Grid.toRows)
private def box17503_4_gram1050_run16 : Option (Grid 11) := box17503_4_gram1050_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1050_run16_eq : (box17503_4_gram1050_run8.bind (run row17503Orientation.signs 8 0x409880944093905295a893a89285a943954354a1)) = box17503_4_gram1050_run16 := by decide +kernel

private def box17503_4_gram1050_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1050_run16.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_4_gram1050_run24 : Option (Grid 11) := box17503_4_gram1050_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1050_run24_eq : (box17503_4_gram1050_run16.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_4_gram1050_run24 := by decide +kernel

private theorem box17503_4_gram1050_run : box17503_4_gram1049_left.bind (run row17503Orientation.signs 26 0x409880944093905295a893a89285a943954354a14381408182a093a853a851a890a850a8a94384a1a981a38193814381a0818031) = box17503_4_gram1050_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x409880944093905295a893a89285a943954354a14381408182a093a853a851a890a850a8a94384a1a981a38193814381a0818031 box17503_4_gram1050_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x409880944093905295a893a89285a943954354a14381408182a093a853a851a890a850a8 box17503_4_gram1050_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x409880944093905295a893a89285a943954354a1 box17503_4_gram1050_run16_eq (box17503_4_gram1050_run24_eq)))

def box17503_4_gram1050 : Tree 11 := .close 26 0x409880944093905295a893a89285a943954354a14381408182a093a853a851a890a850a8a94384a1a981a38193814381a0818031
private theorem box17503_4_gram1050_checked : box17503_4_gram1050.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1049_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1050_run (by decide +kernel)

private def box17503_4_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1049_right.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a095a891a8a985a285a9439543438182a093a853a8a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_4_gram1051_run0 : Option (Grid 11) := box17503_4_gram1051_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1051_run0_eq : (box17503_4_gram1049_right.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a095a891a8a985a285a9439543438182a093a853a8a94384a1a38193814381a0818031)) = box17503_4_gram1051_run0 := by decide +kernel

private def box17503_4_gram1051_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1051_run0.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a095a891a8a985a285a9439543438182a093a8))).map Grid.toRows)
private def box17503_4_gram1051_run8 : Option (Grid 11) := box17503_4_gram1051_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1051_run8_eq : (box17503_4_gram1051_run0.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a095a891a8a985a285a9439543438182a093a8)) = box17503_4_gram1051_run8 := by decide +kernel

private def box17503_4_gram1051_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1051_run8.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a095a8))).map Grid.toRows)
private def box17503_4_gram1051_run16 : Option (Grid 11) := box17503_4_gram1051_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1051_run16_eq : (box17503_4_gram1051_run8.bind (run row17503Orientation.signs 8 0x312032a821988295a285928591a482a095a8)) = box17503_4_gram1051_run16 := by decide +kernel

private def box17503_4_gram1051_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1051_run16.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_4_gram1051_run24 : Option (Grid 11) := box17503_4_gram1051_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1051_run24_eq : (box17503_4_gram1051_run16.bind (run row17503Orientation.signs 1 0x3120)) = box17503_4_gram1051_run24 := by decide +kernel

private theorem box17503_4_gram1051_run : box17503_4_gram1049_right.bind (run row17503Orientation.signs 25 0x312032a821988295a285928591a482a095a891a8a985a285a9439543438182a093a853a8a94384a1a38193814381a0818031) = box17503_4_gram1051_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x312032a821988295a285928591a482a095a891a8a985a285a9439543438182a093a853a8a94384a1a38193814381a0818031 box17503_4_gram1051_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a821988295a285928591a482a095a891a8a985a285a9439543438182a093a8 box17503_4_gram1051_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a821988295a285928591a482a095a8 box17503_4_gram1051_run16_eq (box17503_4_gram1051_run24_eq)))

def box17503_4_gram1051 : Tree 11 := .close 25 0x312032a821988295a285928591a482a095a891a8a985a285a9439543438182a093a853a8a94384a1a38193814381a0818031
private theorem box17503_4_gram1051_checked : box17503_4_gram1051.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1049_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1051_run (by decide +kernel)

def box17503_4_gram1049 : Tree 11 := .split 12 0x903191a49381a251a94191a4a94191a484a191a851a884a5 1 8 (159150930339178) box17503_4_gram1050 box17503_4_gram1051
private theorem box17503_4_gram1049_checked : box17503_4_gram1049.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1045_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1049_run box17503_4_gram1049_left_eq box17503_4_gram1049_right_eq box17503_4_gram1050_checked box17503_4_gram1051_checked

def box17503_4_gram1045 : Tree 11 := .split 5 0x54a151a454a151a851a4 8 10 (-55391853107821) box17503_4_gram1046 box17503_4_gram1049
private theorem box17503_4_gram1045_checked : box17503_4_gram1045.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1037_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1045_run box17503_4_gram1045_left_eq box17503_4_gram1045_right_eq box17503_4_gram1046_checked box17503_4_gram1049_checked

def box17503_4_gram1037 : Tree 11 := .split 0 0x0 1 10 (157919275764189) box17503_4_gram1038 box17503_4_gram1045
private theorem box17503_4_gram1037_checked : box17503_4_gram1037.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1036_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1037_run box17503_4_gram1037_left_eq box17503_4_gram1037_right_eq box17503_4_gram1038_checked box17503_4_gram1045_checked

private def box17503_4_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1036_right.bind (run row17503Orientation.signs 8 0x91a451a49381a94191a851a8a08184318031))).map Grid.toRows)
private def box17503_4_gram1052_run0 : Option (Grid 11) := box17503_4_gram1052_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1052_run0_eq : (box17503_4_gram1036_right.bind (run row17503Orientation.signs 8 0x91a451a49381a94191a851a8a08184318031)) = box17503_4_gram1052_run0 := by decide +kernel

private def box17503_4_gram1052_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1052_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_4_gram1052_run8 : Option (Grid 11) := box17503_4_gram1052_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1052_run8_eq : (box17503_4_gram1052_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_4_gram1052_run8 := by decide +kernel

private theorem box17503_4_gram1052_run : box17503_4_gram1036_right.bind (run row17503Orientation.signs 9 0x91a451a49381a94191a851a8a08184318031) = box17503_4_gram1052_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a451a49381a94191a851a8a08184318031 box17503_4_gram1052_run0_eq (box17503_4_gram1052_run8_eq)

private def box17503_4_gram1052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1052_run8 0 0 1 10 (157919275764189) false).map Grid.toRows)
private def box17503_4_gram1052_left : Option (Grid 11) := box17503_4_gram1052_leftRows.map Grid.ofRows
private theorem box17503_4_gram1052_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1052_run8 0 0 1 10 (157919275764189) false = box17503_4_gram1052_left := by decide +kernel

private def box17503_4_gram1052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1052_run8 0 0 1 10 (157919275764189) true).map Grid.toRows)
private def box17503_4_gram1052_right : Option (Grid 11) := box17503_4_gram1052_rightRows.map Grid.ofRows
private theorem box17503_4_gram1052_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1052_run8 0 0 1 10 (157919275764189) true = box17503_4_gram1052_right := by decide +kernel

private def box17503_4_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1052_left.bind (run row17503Orientation.signs 8 0xa94151a454a151a891a484a140a1a371a941))).map Grid.toRows)
private def box17503_4_gram1053_run0 : Option (Grid 11) := box17503_4_gram1053_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1053_run0_eq : (box17503_4_gram1052_left.bind (run row17503Orientation.signs 8 0xa94151a454a151a891a484a140a1a371a941)) = box17503_4_gram1053_run0 := by decide +kernel

private def box17503_4_gram1053_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1053_run0.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_4_gram1053_run8 : Option (Grid 11) := box17503_4_gram1053_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1053_run8_eq : (box17503_4_gram1053_run0.bind (run row17503Orientation.signs 1 0xa941)) = box17503_4_gram1053_run8 := by decide +kernel

private theorem box17503_4_gram1053_run : box17503_4_gram1052_left.bind (run row17503Orientation.signs 9 0xa94151a454a151a891a484a140a1a371a941) = box17503_4_gram1053_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa94151a454a151a891a484a140a1a371a941 box17503_4_gram1053_run0_eq (box17503_4_gram1053_run8_eq)

private def box17503_4_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1053_run8 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram1053_left : Option (Grid 11) := box17503_4_gram1053_leftRows.map Grid.ofRows
private theorem box17503_4_gram1053_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1053_run8 0 0 8 10 (-55391853107821) false = box17503_4_gram1053_left := by decide +kernel

private def box17503_4_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1053_run8 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram1053_right : Option (Grid 11) := box17503_4_gram1053_rightRows.map Grid.ofRows
private theorem box17503_4_gram1053_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1053_run8 0 0 8 10 (-55391853107821) true = box17503_4_gram1053_right := by decide +kernel

private def box17503_4_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1053_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a891a450a8a985954354a14381a941503193a853a891a851a884a1))).map Grid.toRows)
private def box17503_4_gram1054_run0 : Option (Grid 11) := box17503_4_gram1054_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1054_run0_eq : (box17503_4_gram1053_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a891a450a8a985954354a14381a941503193a853a891a851a884a1)) = box17503_4_gram1054_run0 := by decide +kernel

private def box17503_4_gram1054_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1054_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a891a450a8a985954354a1))).map Grid.toRows)
private def box17503_4_gram1054_run8 : Option (Grid 11) := box17503_4_gram1054_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1054_run8_eq : (box17503_4_gram1054_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903195a893a891a450a8a985954354a1)) = box17503_4_gram1054_run8 := by decide +kernel

private def box17503_4_gram1054_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1054_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941))).map Grid.toRows)
private def box17503_4_gram1054_run16 : Option (Grid 11) := box17503_4_gram1054_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1054_run16_eq : (box17503_4_gram1054_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941)) = box17503_4_gram1054_run16 := by decide +kernel

private theorem box17503_4_gram1054_run : box17503_4_gram1053_left.bind (run row17503Orientation.signs 24 0x931093a891a4905292a1a391a251a941903195a893a891a450a8a985954354a14381a941503193a853a891a851a884a1) = box17503_4_gram1054_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x931093a891a4905292a1a391a251a941903195a893a891a450a8a985954354a14381a941503193a853a891a851a884a1 box17503_4_gram1054_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x931093a891a4905292a1a391a251a941903195a893a891a450a8a985954354a1 box17503_4_gram1054_run8_eq (box17503_4_gram1054_run16_eq))

def box17503_4_gram1054 : Tree 11 := .close 24 0x931093a891a4905292a1a391a251a941903195a893a891a450a8a985954354a14381a941503193a853a891a851a884a1
private theorem box17503_4_gram1054_checked : box17503_4_gram1054.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1053_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1054_run (by decide +kernel)

private def box17503_4_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1053_right.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a8509882a582959285905292a1a251a941903195a893a891a451a45043a3914381a94191a491a884a582a5a98595a8a985954354a14381a251a94193a853a891a851a8))).map Grid.toRows)
private def box17503_4_gram1055_run0 : Option (Grid 11) := box17503_4_gram1055_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1055_run0_eq : (box17503_4_gram1053_right.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a8509882a582959285905292a1a251a941903195a893a891a451a45043a3914381a94191a491a884a582a5a98595a8a985954354a14381a251a94193a853a891a851a8)) = box17503_4_gram1055_run0 := by decide +kernel

private def box17503_4_gram1055_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1055_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a8509882a582959285905292a1a251a941903195a893a891a451a45043a3914381a94191a491a884a582a5a98595a8a9859543))).map Grid.toRows)
private def box17503_4_gram1055_run8 : Option (Grid 11) := box17503_4_gram1055_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1055_run8_eq : (box17503_4_gram1055_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a8509882a582959285905292a1a251a941903195a893a891a451a45043a3914381a94191a491a884a582a5a98595a8a9859543)) = box17503_4_gram1055_run8 := by decide +kernel

private def box17503_4_gram1055_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1055_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a8509882a582959285905292a1a251a941903195a893a891a451a45043a3914381a941))).map Grid.toRows)
private def box17503_4_gram1055_run16 : Option (Grid 11) := box17503_4_gram1055_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1055_run16_eq : (box17503_4_gram1055_run8.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a8509882a582959285905292a1a251a941903195a893a891a451a45043a3914381a941)) = box17503_4_gram1055_run16 := by decide +kernel

private def box17503_4_gram1055_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1055_run16.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a8509882a582959285905292a1a251a9419031))).map Grid.toRows)
private def box17503_4_gram1055_run24 : Option (Grid 11) := box17503_4_gram1055_run24Rows.map Grid.ofRows
private theorem box17503_4_gram1055_run24_eq : (box17503_4_gram1055_run16.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a8509882a582959285905292a1a251a9419031)) = box17503_4_gram1055_run24 := by decide +kernel

private def box17503_4_gram1055_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1055_run24.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a85098))).map Grid.toRows)
private def box17503_4_gram1055_run32 : Option (Grid 11) := box17503_4_gram1055_run32Rows.map Grid.ofRows
private theorem box17503_4_gram1055_run32_eq : (box17503_4_gram1055_run24.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a85098)) = box17503_4_gram1055_run32 := by decide +kernel

private def box17503_4_gram1055_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1055_run32.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1))).map Grid.toRows)
private def box17503_4_gram1055_run40 : Option (Grid 11) := box17503_4_gram1055_run40Rows.map Grid.ofRows
private theorem box17503_4_gram1055_run40_eq : (box17503_4_gram1055_run32.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1)) = box17503_4_gram1055_run40 := by decide +kernel

private def box17503_4_gram1055_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1055_run40.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251))).map Grid.toRows)
private def box17503_4_gram1055_run48 : Option (Grid 11) := box17503_4_gram1055_run48Rows.map Grid.ofRows
private theorem box17503_4_gram1055_run48_eq : (box17503_4_gram1055_run40.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251)) = box17503_4_gram1055_run48 := by decide +kernel

private def box17503_4_gram1055_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1055_run48.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903121509130))).map Grid.toRows)
private def box17503_4_gram1055_run56 : Option (Grid 11) := box17503_4_gram1055_run56Rows.map Grid.ofRows
private theorem box17503_4_gram1055_run56_eq : (box17503_4_gram1055_run48.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a391a251a941903121509130)) = box17503_4_gram1055_run56 := by decide +kernel

private def box17503_4_gram1055_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1055_run56.bind (run row17503Orientation.signs 3 0x931093a891a4))).map Grid.toRows)
private def box17503_4_gram1055_run64 : Option (Grid 11) := box17503_4_gram1055_run64Rows.map Grid.ofRows
private theorem box17503_4_gram1055_run64_eq : (box17503_4_gram1055_run56.bind (run row17503Orientation.signs 3 0x931093a891a4)) = box17503_4_gram1055_run64 := by decide +kernel

private theorem box17503_4_gram1055_run : box17503_4_gram1053_right.bind (run row17503Orientation.signs 67 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a8509882a582959285905292a1a251a941903195a893a891a451a45043a3914381a94191a491a884a582a5a98595a8a985954354a14381a251a94193a853a891a851a8) = box17503_4_gram1055_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a8509882a582959285905292a1a251a941903195a893a891a451a45043a3914381a94191a491a884a582a5a98595a8a985954354a14381a251a94193a853a891a851a8 box17503_4_gram1055_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a8509882a582959285905292a1a251a941903195a893a891a451a45043a3914381a94191a491a884a582a5a98595a8a9859543 box17503_4_gram1055_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a8509882a582959285905292a1a251a941903195a893a891a451a45043a3914381a941 box17503_4_gram1055_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a8509882a582959285905292a1a251a9419031 box17503_4_gram1055_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a85098 box17503_4_gram1055_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1 box17503_4_gram1055_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251 box17503_4_gram1055_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x931093a891a4905292a1a391a251a941903121509130 box17503_4_gram1055_run56_eq (box17503_4_gram1055_run64_eq))))))))

def box17503_4_gram1055 : Tree 11 := .close 67 0x931093a891a4905292a1a391a251a94190312150913095a893a8509891a4905292a1a391a251a94190312150913093a85098905292a1a39195a85098a28591a4905292a8509882a582959285905292a1a251a941903195a893a891a451a45043a3914381a94191a491a884a582a5a98595a8a985954354a14381a251a94193a853a891a851a8
private theorem box17503_4_gram1055_checked : box17503_4_gram1055.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1053_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1055_run (by decide +kernel)

def box17503_4_gram1053 : Tree 11 := .split 9 0xa94151a454a151a891a484a140a1a371a941 8 10 (-55391853107821) box17503_4_gram1054 box17503_4_gram1055
private theorem box17503_4_gram1053_checked : box17503_4_gram1053.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1052_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1053_run box17503_4_gram1053_left_eq box17503_4_gram1053_right_eq box17503_4_gram1054_checked box17503_4_gram1055_checked

private def box17503_4_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1052_right.bind (run row17503Orientation.signs 8 0x50a195a891a451a4954354a14381a94193a853a891a851a891a451a484a154a1a081a371a941))).map Grid.toRows)
private def box17503_4_gram1056_run0 : Option (Grid 11) := box17503_4_gram1056_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1056_run0_eq : (box17503_4_gram1052_right.bind (run row17503Orientation.signs 8 0x50a195a891a451a4954354a14381a94193a853a891a851a891a451a484a154a1a081a371a941)) = box17503_4_gram1056_run0 := by decide +kernel

private def box17503_4_gram1056_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1056_run0.bind (run row17503Orientation.signs 8 0x50a195a891a451a4954354a14381a94193a853a891a8))).map Grid.toRows)
private def box17503_4_gram1056_run8 : Option (Grid 11) := box17503_4_gram1056_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1056_run8_eq : (box17503_4_gram1056_run0.bind (run row17503Orientation.signs 8 0x50a195a891a451a4954354a14381a94193a853a891a8)) = box17503_4_gram1056_run8 := by decide +kernel

private def box17503_4_gram1056_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1056_run8.bind (run row17503Orientation.signs 3 0x50a195a891a4))).map Grid.toRows)
private def box17503_4_gram1056_run16 : Option (Grid 11) := box17503_4_gram1056_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1056_run16_eq : (box17503_4_gram1056_run8.bind (run row17503Orientation.signs 3 0x50a195a891a4)) = box17503_4_gram1056_run16 := by decide +kernel

private theorem box17503_4_gram1056_run : box17503_4_gram1052_right.bind (run row17503Orientation.signs 19 0x50a195a891a451a4954354a14381a94193a853a891a851a891a451a484a154a1a081a371a941) = box17503_4_gram1056_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x50a195a891a451a4954354a14381a94193a853a891a851a891a451a484a154a1a081a371a941 box17503_4_gram1056_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x50a195a891a451a4954354a14381a94193a853a891a8 box17503_4_gram1056_run8_eq (box17503_4_gram1056_run16_eq))

private def box17503_4_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1056_run16 0 0 8 10 (-55391853107821) false).map Grid.toRows)
private def box17503_4_gram1056_left : Option (Grid 11) := box17503_4_gram1056_leftRows.map Grid.ofRows
private theorem box17503_4_gram1056_left_eq : splitChild? row17503Orientation.signs box17503_4_gram1056_run16 0 0 8 10 (-55391853107821) false = box17503_4_gram1056_left := by decide +kernel

private def box17503_4_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram1056_run16 0 0 8 10 (-55391853107821) true).map Grid.toRows)
private def box17503_4_gram1056_right : Option (Grid 11) := box17503_4_gram1056_rightRows.map Grid.ofRows
private theorem box17503_4_gram1056_right_eq : splitChild? row17503Orientation.signs box17503_4_gram1056_run16 0 0 8 10 (-55391853107821) true = box17503_4_gram1056_right := by decide +kernel

private def box17503_4_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1056_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a94190312150a31095a893a891a850a8a985a081))).map Grid.toRows)
private def box17503_4_gram1057_run0 : Option (Grid 11) := box17503_4_gram1057_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1057_run0_eq : (box17503_4_gram1056_left.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a94190312150a31095a893a891a850a8a985a081)) = box17503_4_gram1057_run0 := by decide +kernel

private def box17503_4_gram1057_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1057_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a9419031))).map Grid.toRows)
private def box17503_4_gram1057_run8 : Option (Grid 11) := box17503_4_gram1057_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1057_run8_eq : (box17503_4_gram1057_run0.bind (run row17503Orientation.signs 8 0x931093a891a4905292a1a251a9419031)) = box17503_4_gram1057_run8 := by decide +kernel

private theorem box17503_4_gram1057_run : box17503_4_gram1056_left.bind (run row17503Orientation.signs 16 0x931093a891a4905292a1a251a94190312150a31095a893a891a850a8a985a081) = box17503_4_gram1057_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x931093a891a4905292a1a251a94190312150a31095a893a891a850a8a985a081 box17503_4_gram1057_run0_eq (box17503_4_gram1057_run8_eq)

def box17503_4_gram1057 : Tree 11 := .close 16 0x931093a891a4905292a1a251a94190312150a31095a893a891a850a8a985a081
private theorem box17503_4_gram1057_checked : box17503_4_gram1057.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1056_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1057_run (by decide +kernel)

private def box17503_4_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1056_right.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a9419031215095a893a891a451a454a1a94191a851a850a8a985))).map Grid.toRows)
private def box17503_4_gram1058_run0 : Option (Grid 11) := box17503_4_gram1058_run0Rows.map Grid.ofRows
private theorem box17503_4_gram1058_run0_eq : (box17503_4_gram1056_right.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a9419031215095a893a891a451a454a1a94191a851a850a8a985)) = box17503_4_gram1058_run0 := by decide +kernel

private def box17503_4_gram1058_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1058_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a9419031215095a893a8))).map Grid.toRows)
private def box17503_4_gram1058_run8 : Option (Grid 11) := box17503_4_gram1058_run8Rows.map Grid.ofRows
private theorem box17503_4_gram1058_run8_eq : (box17503_4_gram1058_run0.bind (run row17503Orientation.signs 8 0x9130931093a891a4905292a1a391a251a9419031215095a893a8)) = box17503_4_gram1058_run8 := by decide +kernel

private def box17503_4_gram1058_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram1058_run8.bind (run row17503Orientation.signs 5 0x9130931093a891a49052))).map Grid.toRows)
private def box17503_4_gram1058_run16 : Option (Grid 11) := box17503_4_gram1058_run16Rows.map Grid.ofRows
private theorem box17503_4_gram1058_run16_eq : (box17503_4_gram1058_run8.bind (run row17503Orientation.signs 5 0x9130931093a891a49052)) = box17503_4_gram1058_run16 := by decide +kernel

private theorem box17503_4_gram1058_run : box17503_4_gram1056_right.bind (run row17503Orientation.signs 21 0x9130931093a891a4905292a1a391a251a9419031215095a893a891a451a454a1a94191a851a850a8a985) = box17503_4_gram1058_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x9130931093a891a4905292a1a391a251a9419031215095a893a891a451a454a1a94191a851a850a8a985 box17503_4_gram1058_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x9130931093a891a4905292a1a391a251a9419031215095a893a8 box17503_4_gram1058_run8_eq (box17503_4_gram1058_run16_eq))

def box17503_4_gram1058 : Tree 11 := .close 21 0x9130931093a891a4905292a1a391a251a9419031215095a893a891a451a454a1a94191a851a850a8a985
private theorem box17503_4_gram1058_checked : box17503_4_gram1058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1056_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram1058_run (by decide +kernel)

def box17503_4_gram1056 : Tree 11 := .split 19 0x50a195a891a451a4954354a14381a94193a853a891a851a891a451a484a154a1a081a371a941 8 10 (-55391853107821) box17503_4_gram1057 box17503_4_gram1058
private theorem box17503_4_gram1056_checked : box17503_4_gram1056.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1052_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1056_run box17503_4_gram1056_left_eq box17503_4_gram1056_right_eq box17503_4_gram1057_checked box17503_4_gram1058_checked

def box17503_4_gram1052 : Tree 11 := .split 9 0x91a451a49381a94191a851a8a08184318031 1 10 (157919275764189) box17503_4_gram1053 box17503_4_gram1056
private theorem box17503_4_gram1052_checked : box17503_4_gram1052.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1036_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1052_run box17503_4_gram1052_left_eq box17503_4_gram1052_right_eq box17503_4_gram1053_checked box17503_4_gram1056_checked

def box17503_4_gram1036 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram1037 box17503_4_gram1052
private theorem box17503_4_gram1036_checked : box17503_4_gram1036.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1024_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1036_run box17503_4_gram1036_left_eq box17503_4_gram1036_right_eq box17503_4_gram1037_checked box17503_4_gram1052_checked

def box17503_4_gram1024 : Tree 11 := .split 1 0xa371 8 10 (-68207780939867) box17503_4_gram1025 box17503_4_gram1036
theorem box17503_4_gram1024_checked : box17503_4_gram1024.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram1023_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram1024_run box17503_4_gram1024_left_eq box17503_4_gram1024_right_eq box17503_4_gram1025_checked box17503_4_gram1036_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
