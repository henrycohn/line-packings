module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram123_right.bind (run row27686Orientation.signs 7 0x437575a371a354a1a451a351a931))).map Grid.toRows)
private def box27686_28_gram159_run0 : Option (Grid 12) := box27686_28_gram159_run0Rows.map Grid.ofRows
private theorem box27686_28_gram159_run0_eq : (box27686_28_gram123_right.bind (run row27686Orientation.signs 7 0x437575a371a354a1a451a351a931)) = box27686_28_gram159_run0 := by decide +kernel

private theorem box27686_28_gram159_run : box27686_28_gram123_right.bind (run row27686Orientation.signs 7 0x437575a371a354a1a451a351a931) = box27686_28_gram159_run0 :=
  box27686_28_gram159_run0_eq

private def box27686_28_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram159_run0 0 0 1 7 (-171649638480385) false).map Grid.toRows)
private def box27686_28_gram159_left : Option (Grid 12) := box27686_28_gram159_leftRows.map Grid.ofRows
private theorem box27686_28_gram159_left_eq : splitChild? row27686Orientation.signs box27686_28_gram159_run0 0 0 1 7 (-171649638480385) false = box27686_28_gram159_left := by decide +kernel

private def box27686_28_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram159_run0 0 0 1 7 (-171649638480385) true).map Grid.toRows)
private def box27686_28_gram159_right : Option (Grid 12) := box27686_28_gram159_rightRows.map Grid.ofRows
private theorem box27686_28_gram159_right_eq : splitChild? row27686Orientation.signs box27686_28_gram159_run0 0 0 1 7 (-171649638480385) true = box27686_28_gram159_right := by decide +kernel

private def box27686_28_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram159_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_28_gram160_run0 : Option (Grid 12) := box27686_28_gram160_run0Rows.map Grid.ofRows
private theorem box27686_28_gram160_run0_eq : (box27686_28_gram159_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_28_gram160_run0 := by decide +kernel

private theorem box27686_28_gram160_run : box27686_28_gram159_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_28_gram160_run0 :=
  box27686_28_gram160_run0_eq

def box27686_28_gram160 : Tree 12 := .close 1 0x7210
private theorem box27686_28_gram160_checked : box27686_28_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram159_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram160_run (by decide +kernel)

private def box27686_28_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram159_right.bind (run row27686Orientation.signs 14 0x84934031a9408430981081a380a3a0739143a471437197417341a031))).map Grid.toRows)
private def box27686_28_gram161_run0 : Option (Grid 12) := box27686_28_gram161_run0Rows.map Grid.ofRows
private theorem box27686_28_gram161_run0_eq : (box27686_28_gram159_right.bind (run row27686Orientation.signs 14 0x84934031a9408430981081a380a3a0739143a471437197417341a031)) = box27686_28_gram161_run0 := by decide +kernel

private theorem box27686_28_gram161_run : box27686_28_gram159_right.bind (run row27686Orientation.signs 14 0x84934031a9408430981081a380a3a0739143a471437197417341a031) = box27686_28_gram161_run0 :=
  box27686_28_gram161_run0_eq

private def box27686_28_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram161_run0 0 0 1 10 (182514735387736) false).map Grid.toRows)
private def box27686_28_gram161_left : Option (Grid 12) := box27686_28_gram161_leftRows.map Grid.ofRows
private theorem box27686_28_gram161_left_eq : splitChild? row27686Orientation.signs box27686_28_gram161_run0 0 0 1 10 (182514735387736) false = box27686_28_gram161_left := by decide +kernel

private def box27686_28_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram161_run0 0 0 1 10 (182514735387736) true).map Grid.toRows)
private def box27686_28_gram161_right : Option (Grid 12) := box27686_28_gram161_rightRows.map Grid.ofRows
private theorem box27686_28_gram161_right_eq : splitChild? row27686Orientation.signs box27686_28_gram161_run0 0 0 1 10 (182514735387736) true = box27686_28_gram161_right := by decide +kernel

private def box27686_28_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram161_left.bind (run row27686Orientation.signs 32 0xa38181a390a370a3b193a983a9739173a381974081a3a38181a3a38181a370a3a38181a3a381a031984081a3a3818471874181a3a38187a381a3a38181a3a381))).map Grid.toRows)
private def box27686_28_gram162_run0 : Option (Grid 12) := box27686_28_gram162_run0Rows.map Grid.ofRows
private theorem box27686_28_gram162_run0_eq : (box27686_28_gram161_left.bind (run row27686Orientation.signs 32 0xa38181a390a370a3b193a983a9739173a381974081a3a38181a3a38181a370a3a38181a3a381a031984081a3a3818471874181a3a38187a381a3a38181a3a381)) = box27686_28_gram162_run0 := by decide +kernel

private theorem box27686_28_gram162_run : box27686_28_gram161_left.bind (run row27686Orientation.signs 32 0xa38181a390a370a3b193a983a9739173a381974081a3a38181a3a38181a370a3a38181a3a381a031984081a3a3818471874181a3a38187a381a3a38181a3a381) = box27686_28_gram162_run0 :=
  box27686_28_gram162_run0_eq

private def box27686_28_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram162_run0 0 0 3 7 (-42697552848928) false).map Grid.toRows)
private def box27686_28_gram162_left : Option (Grid 12) := box27686_28_gram162_leftRows.map Grid.ofRows
private theorem box27686_28_gram162_left_eq : splitChild? row27686Orientation.signs box27686_28_gram162_run0 0 0 3 7 (-42697552848928) false = box27686_28_gram162_left := by decide +kernel

private def box27686_28_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram162_run0 0 0 3 7 (-42697552848928) true).map Grid.toRows)
private def box27686_28_gram162_right : Option (Grid 12) := box27686_28_gram162_rightRows.map Grid.ofRows
private theorem box27686_28_gram162_right_eq : splitChild? row27686Orientation.signs box27686_28_gram162_run0 0 0 3 7 (-42697552848928) true = box27686_28_gram162_right := by decide +kernel

private def box27686_28_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram162_left.bind (run row27686Orientation.signs 32 0x73b575b3b7a3b7939783b573ba81b781a38153719740b3a9b7a8b398b19887a381a38793a9839783a9739873917375a1ba81a38175417341703140319740b194917497a387a381a371a390a370a3a983a973a0734371a0319740))).map Grid.toRows)
private def box27686_28_gram163_run0 : Option (Grid 12) := box27686_28_gram163_run0Rows.map Grid.ofRows
private theorem box27686_28_gram163_run0_eq : (box27686_28_gram162_left.bind (run row27686Orientation.signs 32 0x73b575b3b7a3b7939783b573ba81b781a38153719740b3a9b7a8b398b19887a381a38793a9839783a9739873917375a1ba81a38175417341703140319740b194917497a387a381a371a390a370a3a983a973a0734371a0319740)) = box27686_28_gram163_run0 := by decide +kernel

private def box27686_28_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram163_run0.bind (run row27686Orientation.signs 13 0x73b575b3b7a3b7939783b573ba81b781a38153719740b3a9b7a8))).map Grid.toRows)
private def box27686_28_gram163_run32 : Option (Grid 12) := box27686_28_gram163_run32Rows.map Grid.ofRows
private theorem box27686_28_gram163_run32_eq : (box27686_28_gram163_run0.bind (run row27686Orientation.signs 13 0x73b575b3b7a3b7939783b573ba81b781a38153719740b3a9b7a8)) = box27686_28_gram163_run32 := by decide +kernel

private theorem box27686_28_gram163_run : box27686_28_gram162_left.bind (run row27686Orientation.signs 45 0x73b575b3b7a3b7939783b573ba81b781a38153719740b3a9b7a8b398b19887a381a38793a9839783a9739873917375a1ba81a38175417341703140319740b194917497a387a381a371a390a370a3a983a973a0734371a0319740) = box27686_28_gram163_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x73b575b3b7a3b7939783b573ba81b781a38153719740b3a9b7a8b398b19887a381a38793a9839783a9739873917375a1ba81a38175417341703140319740b194917497a387a381a371a390a370a3a983a973a0734371a0319740 box27686_28_gram163_run0_eq (box27686_28_gram163_run32_eq)

def box27686_28_gram163 : Tree 12 := .close 45 0x73b575b3b7a3b7939783b573ba81b781a38153719740b3a9b7a8b398b19887a381a38793a9839783a9739873917375a1ba81a38175417341703140319740b194917497a387a381a371a390a370a3a983a973a0734371a0319740
private theorem box27686_28_gram163_checked : box27686_28_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram162_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram163_run (by decide +kernel)

private def box27686_28_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram162_right.bind (run row27686Orientation.signs 20 0xa931a9b8917497a3ba81a9b8b198ba83b18398739740b3a9b39887a3a97398739073ba8170319740))).map Grid.toRows)
private def box27686_28_gram164_run0 : Option (Grid 12) := box27686_28_gram164_run0Rows.map Grid.ofRows
private theorem box27686_28_gram164_run0_eq : (box27686_28_gram162_right.bind (run row27686Orientation.signs 20 0xa931a9b8917497a3ba81a9b8b198ba83b18398739740b3a9b39887a3a97398739073ba8170319740)) = box27686_28_gram164_run0 := by decide +kernel

private theorem box27686_28_gram164_run : box27686_28_gram162_right.bind (run row27686Orientation.signs 20 0xa931a9b8917497a3ba81a9b8b198ba83b18398739740b3a9b39887a3a97398739073ba8170319740) = box27686_28_gram164_run0 :=
  box27686_28_gram164_run0_eq

def box27686_28_gram164 : Tree 12 := .close 20 0xa931a9b8917497a3ba81a9b8b198ba83b18398739740b3a9b39887a3a97398739073ba8170319740
private theorem box27686_28_gram164_checked : box27686_28_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram162_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram164_run (by decide +kernel)

def box27686_28_gram162 : Tree 12 := .split 32 0xa38181a390a370a3b193a983a9739173a381974081a3a38181a3a38181a370a3a38181a3a381a031984081a3a3818471874181a3a38187a381a3a38181a3a381 3 7 (-42697552848928) box27686_28_gram163 box27686_28_gram164
private theorem box27686_28_gram162_checked : box27686_28_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram161_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram162_run box27686_28_gram162_left_eq box27686_28_gram162_right_eq box27686_28_gram163_checked box27686_28_gram164_checked

private def box27686_28_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram161_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_28_gram165_run0 : Option (Grid 12) := box27686_28_gram165_run0Rows.map Grid.ofRows
private theorem box27686_28_gram165_run0_eq : (box27686_28_gram161_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_28_gram165_run0 := by decide +kernel

private theorem box27686_28_gram165_run : box27686_28_gram161_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_28_gram165_run0 :=
  box27686_28_gram165_run0_eq

def box27686_28_gram165 : Tree 12 := .close 1 0xa031
private theorem box27686_28_gram165_checked : box27686_28_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram161_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram165_run (by decide +kernel)

def box27686_28_gram161 : Tree 12 := .split 14 0x84934031a9408430981081a380a3a0739143a471437197417341a031 1 10 (182514735387736) box27686_28_gram162 box27686_28_gram165
private theorem box27686_28_gram161_checked : box27686_28_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram159_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram161_run box27686_28_gram161_left_eq box27686_28_gram161_right_eq box27686_28_gram162_checked box27686_28_gram165_checked

def box27686_28_gram159 : Tree 12 := .split 7 0x437575a371a354a1a451a351a931 1 7 (-171649638480385) box27686_28_gram160 box27686_28_gram161
theorem box27686_28_gram159_checked : box27686_28_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram123_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram159_run box27686_28_gram159_left_eq box27686_28_gram159_right_eq box27686_28_gram160_checked box27686_28_gram161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
