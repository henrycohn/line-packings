module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.Bounds

/-! # Gram checks for row 27785 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram40_right.bind (run row27785Orientation.signs 7 0xa19797b454a3b4939143a0434031))).map Grid.toRows)
private def box27785_12_gram50_run0 : Option (Grid 12) := box27785_12_gram50_run0Rows.map Grid.ofRows
private theorem box27785_12_gram50_run0_eq : (box27785_12_gram40_right.bind (run row27785Orientation.signs 7 0xa19797b454a3b4939143a0434031)) = box27785_12_gram50_run0 := by decide +kernel

private theorem box27785_12_gram50_run : box27785_12_gram40_right.bind (run row27785Orientation.signs 7 0xa19797b454a3b4939143a0434031) = box27785_12_gram50_run0 :=
  box27785_12_gram50_run0_eq

private def box27785_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram50_run0 0 0 4 8 (-78050323189905) false).map Grid.toRows)
private def box27785_12_gram50_left : Option (Grid 12) := box27785_12_gram50_leftRows.map Grid.ofRows
private theorem box27785_12_gram50_left_eq : splitChild? row27785Orientation.signs box27785_12_gram50_run0 0 0 4 8 (-78050323189905) false = box27785_12_gram50_left := by decide +kernel

private def box27785_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram50_run0 0 0 4 8 (-78050323189905) true).map Grid.toRows)
private def box27785_12_gram50_right : Option (Grid 12) := box27785_12_gram50_rightRows.map Grid.ofRows
private theorem box27785_12_gram50_right_eq : splitChild? row27785Orientation.signs box27785_12_gram50_run0 0 0 4 8 (-78050323189905) true = box27785_12_gram50_right := by decide +kernel

private def box27785_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram50_left.bind (run row27785Orientation.signs 16 0x3270a3b8ba84b49092b770a4a084b083ba73a041a287a784b3847384a1848043))).map Grid.toRows)
private def box27785_12_gram51_run0 : Option (Grid 12) := box27785_12_gram51_run0Rows.map Grid.ofRows
private theorem box27785_12_gram51_run0_eq : (box27785_12_gram50_left.bind (run row27785Orientation.signs 16 0x3270a3b8ba84b49092b770a4a084b083ba73a041a287a784b3847384a1848043)) = box27785_12_gram51_run0 := by decide +kernel

private theorem box27785_12_gram51_run : box27785_12_gram50_left.bind (run row27785Orientation.signs 16 0x3270a3b8ba84b49092b770a4a084b083ba73a041a287a784b3847384a1848043) = box27785_12_gram51_run0 :=
  box27785_12_gram51_run0_eq

private def box27785_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram51_run0 0 0 3 4 (115908038543488) false).map Grid.toRows)
private def box27785_12_gram51_left : Option (Grid 12) := box27785_12_gram51_leftRows.map Grid.ofRows
private theorem box27785_12_gram51_left_eq : splitChild? row27785Orientation.signs box27785_12_gram51_run0 0 0 3 4 (115908038543488) false = box27785_12_gram51_left := by decide +kernel

private def box27785_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram51_run0 0 0 3 4 (115908038543488) true).map Grid.toRows)
private def box27785_12_gram51_right : Option (Grid 12) := box27785_12_gram51_rightRows.map Grid.ofRows
private theorem box27785_12_gram51_right_eq : splitChild? row27785Orientation.signs box27785_12_gram51_run0 0 0 3 4 (115908038543488) true = box27785_12_gram51_right := by decide +kernel

private def box27785_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram51_left.bind (run row27785Orientation.signs 14 0xa3b8ba84a273867132a0b490b083a2739143b043a043904380434031))).map Grid.toRows)
private def box27785_12_gram52_run0 : Option (Grid 12) := box27785_12_gram52_run0Rows.map Grid.ofRows
private theorem box27785_12_gram52_run0_eq : (box27785_12_gram51_left.bind (run row27785Orientation.signs 14 0xa3b8ba84a273867132a0b490b083a2739143b043a043904380434031)) = box27785_12_gram52_run0 := by decide +kernel

private theorem box27785_12_gram52_run : box27785_12_gram51_left.bind (run row27785Orientation.signs 14 0xa3b8ba84a273867132a0b490b083a2739143b043a043904380434031) = box27785_12_gram52_run0 :=
  box27785_12_gram52_run0_eq

private def box27785_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram52_run0 0 0 4 8 (-83196539360450) false).map Grid.toRows)
private def box27785_12_gram52_left : Option (Grid 12) := box27785_12_gram52_leftRows.map Grid.ofRows
private theorem box27785_12_gram52_left_eq : splitChild? row27785Orientation.signs box27785_12_gram52_run0 0 0 4 8 (-83196539360450) false = box27785_12_gram52_left := by decide +kernel

private def box27785_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram52_run0 0 0 4 8 (-83196539360450) true).map Grid.toRows)
private def box27785_12_gram52_right : Option (Grid 12) := box27785_12_gram52_rightRows.map Grid.ofRows
private theorem box27785_12_gram52_right_eq : splitChild? row27785Orientation.signs box27785_12_gram52_run0 0 0 4 8 (-83196539360450) true = box27785_12_gram52_right := by decide +kernel

private def box27785_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram52_left.bind (run row27785Orientation.signs 32 0xb760762070b460b4b0646072706276b164b7648561757532762052b686b460b485a471a475a3b273b571534132a064b761a5648586b454a352a3a193a2736072534132a0a6207620a3b8b7a864b7648586b460b485a473a471a470a4ba8475a354a3a273a0436072534132a0b490a940a3b8b7a864b773a470a4ba8454a3b193b083a273a04332a0b490a3b8b7a875a4ba84a784b3847384a184b084a273a043804332a0))).map Grid.toRows)
private def box27785_12_gram53_run0 : Option (Grid 12) := box27785_12_gram53_run0Rows.map Grid.ofRows
private theorem box27785_12_gram53_run0_eq : (box27785_12_gram52_left.bind (run row27785Orientation.signs 32 0xb760762070b460b4b0646072706276b164b7648561757532762052b686b460b485a471a475a3b273b571534132a064b761a5648586b454a352a3a193a2736072534132a0a6207620a3b8b7a864b7648586b460b485a473a471a470a4ba8475a354a3a273a0436072534132a0b490a940a3b8b7a864b773a470a4ba8454a3b193b083a273a04332a0b490a3b8b7a875a4ba84a784b3847384a184b084a273a043804332a0)) = box27785_12_gram53_run0 := by decide +kernel

private def box27785_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram53_run0.bind (run row27785Orientation.signs 32 0xb760762070b460b4b0646072706276b164b7648561757532762052b686b460b485a471a475a3b273b571534132a064b761a5648586b454a352a3a193a2736072534132a0a6207620a3b8b7a864b7648586b460b485a473a471a470a4ba8475a354a3a273))).map Grid.toRows)
private def box27785_12_gram53_run32 : Option (Grid 12) := box27785_12_gram53_run32Rows.map Grid.ofRows
private theorem box27785_12_gram53_run32_eq : (box27785_12_gram53_run0.bind (run row27785Orientation.signs 32 0xb760762070b460b4b0646072706276b164b7648561757532762052b686b460b485a471a475a3b273b571534132a064b761a5648586b454a352a3a193a2736072534132a0a6207620a3b8b7a864b7648586b460b485a473a471a470a4ba8475a354a3a273)) = box27785_12_gram53_run32 := by decide +kernel

private def box27785_12_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram53_run32.bind (run row27785Orientation.signs 18 0xb760762070b460b4b0646072706276b164b7648561757532762052b686b460b485a471a4))).map Grid.toRows)
private def box27785_12_gram53_run64 : Option (Grid 12) := box27785_12_gram53_run64Rows.map Grid.ofRows
private theorem box27785_12_gram53_run64_eq : (box27785_12_gram53_run32.bind (run row27785Orientation.signs 18 0xb760762070b460b4b0646072706276b164b7648561757532762052b686b460b485a471a4)) = box27785_12_gram53_run64 := by decide +kernel

private theorem box27785_12_gram53_run : box27785_12_gram52_left.bind (run row27785Orientation.signs 82 0xb760762070b460b4b0646072706276b164b7648561757532762052b686b460b485a471a475a3b273b571534132a064b761a5648586b454a352a3a193a2736072534132a0a6207620a3b8b7a864b7648586b460b485a473a471a470a4ba8475a354a3a273a0436072534132a0b490a940a3b8b7a864b773a470a4ba8454a3b193b083a273a04332a0b490a3b8b7a875a4ba84a784b3847384a184b084a273a043804332a0) = box27785_12_gram53_run64 :=
  run_from_eq row27785Orientation.signs 32 50 0xb760762070b460b4b0646072706276b164b7648561757532762052b686b460b485a471a475a3b273b571534132a064b761a5648586b454a352a3a193a2736072534132a0a6207620a3b8b7a864b7648586b460b485a473a471a470a4ba8475a354a3a273a0436072534132a0b490a940a3b8b7a864b773a470a4ba8454a3b193b083a273a04332a0b490a3b8b7a875a4ba84a784b3847384a184b084a273a043804332a0 box27785_12_gram53_run0_eq (run_from_eq row27785Orientation.signs 32 18 0xb760762070b460b4b0646072706276b164b7648561757532762052b686b460b485a471a475a3b273b571534132a064b761a5648586b454a352a3a193a2736072534132a0a6207620a3b8b7a864b7648586b460b485a473a471a470a4ba8475a354a3a273 box27785_12_gram53_run32_eq (box27785_12_gram53_run64_eq))

def box27785_12_gram53 : Tree 12 := .close 82 0xb760762070b460b4b0646072706276b164b7648561757532762052b686b460b485a471a475a3b273b571534132a064b761a5648586b454a352a3a193a2736072534132a0a6207620a3b8b7a864b7648586b460b485a473a471a470a4ba8475a354a3a273a0436072534132a0b490a940a3b8b7a864b773a470a4ba8454a3b193b083a273a04332a0b490a3b8b7a875a4ba84a784b3847384a184b084a273a043804332a0
private theorem box27785_12_gram53_checked : box27785_12_gram53.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram53_run (by decide +kernel)

private def box27785_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram52_right.bind (run row27785Orientation.signs 32 0x648586b4a27332a0a27332a085a9b7a897b4ba84a27398436072954132a0b490ba40a940984070a4a08497a395a354a3b083a273804364818031a94064b775a473a4a784a38473848143))).map Grid.toRows)
private def box27785_12_gram54_run0 : Option (Grid 12) := box27785_12_gram54_run0Rows.map Grid.ofRows
private theorem box27785_12_gram54_run0_eq : (box27785_12_gram52_right.bind (run row27785Orientation.signs 32 0x648586b4a27332a0a27332a085a9b7a897b4ba84a27398436072954132a0b490ba40a940984070a4a08497a395a354a3b083a273804364818031a94064b775a473a4a784a38473848143)) = box27785_12_gram54_run0 := by decide +kernel

private def box27785_12_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram54_run0.bind (run row27785Orientation.signs 5 0x648586b4a27332a0a273))).map Grid.toRows)
private def box27785_12_gram54_run32 : Option (Grid 12) := box27785_12_gram54_run32Rows.map Grid.ofRows
private theorem box27785_12_gram54_run32_eq : (box27785_12_gram54_run0.bind (run row27785Orientation.signs 5 0x648586b4a27332a0a273)) = box27785_12_gram54_run32 := by decide +kernel

private theorem box27785_12_gram54_run : box27785_12_gram52_right.bind (run row27785Orientation.signs 37 0x648586b4a27332a0a27332a085a9b7a897b4ba84a27398436072954132a0b490ba40a940984070a4a08497a395a354a3b083a273804364818031a94064b775a473a4a784a38473848143) = box27785_12_gram54_run32 :=
  run_from_eq row27785Orientation.signs 32 5 0x648586b4a27332a0a27332a085a9b7a897b4ba84a27398436072954132a0b490ba40a940984070a4a08497a395a354a3b083a273804364818031a94064b775a473a4a784a38473848143 box27785_12_gram54_run0_eq (box27785_12_gram54_run32_eq)

private def box27785_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram54_run32 0 0 3 4 (111189051370323) false).map Grid.toRows)
private def box27785_12_gram54_left : Option (Grid 12) := box27785_12_gram54_leftRows.map Grid.ofRows
private theorem box27785_12_gram54_left_eq : splitChild? row27785Orientation.signs box27785_12_gram54_run32 0 0 3 4 (111189051370323) false = box27785_12_gram54_left := by decide +kernel

private def box27785_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram54_run32 0 0 3 4 (111189051370323) true).map Grid.toRows)
private def box27785_12_gram54_right : Option (Grid 12) := box27785_12_gram54_rightRows.map Grid.ofRows
private theorem box27785_12_gram54_right_eq : splitChild? row27785Orientation.signs box27785_12_gram54_run32 0 0 3 4 (111189051370323) true = box27785_12_gram54_right := by decide +kernel

private def box27785_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram54_left.bind (run row27785Orientation.signs 32 0x76517621752161b752b621b6b27661a571a475a3b193a193b571b271534121808270a940a6207620b398b19860b473a471a470a4a3847384a184b084a08475a354a3b193a1938193a27398439143a04390438043403132a0))).map Grid.toRows)
private def box27785_12_gram55_run0 : Option (Grid 12) := box27785_12_gram55_run0Rows.map Grid.ofRows
private theorem box27785_12_gram55_run0_eq : (box27785_12_gram54_left.bind (run row27785Orientation.signs 32 0x76517621752161b752b621b6b27661a571a475a3b193a193b571b271534121808270a940a6207620b398b19860b473a471a470a4a3847384a184b084a08475a354a3b193a1938193a27398439143a04390438043403132a0)) = box27785_12_gram55_run0 := by decide +kernel

private def box27785_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram55_run0.bind (run row27785Orientation.signs 12 0x76517621752161b752b621b6b27661a571a475a3b193a193))).map Grid.toRows)
private def box27785_12_gram55_run32 : Option (Grid 12) := box27785_12_gram55_run32Rows.map Grid.ofRows
private theorem box27785_12_gram55_run32_eq : (box27785_12_gram55_run0.bind (run row27785Orientation.signs 12 0x76517621752161b752b621b6b27661a571a475a3b193a193)) = box27785_12_gram55_run32 := by decide +kernel

private theorem box27785_12_gram55_run : box27785_12_gram54_left.bind (run row27785Orientation.signs 44 0x76517621752161b752b621b6b27661a571a475a3b193a193b571b271534121808270a940a6207620b398b19860b473a471a470a4a3847384a184b084a08475a354a3b193a1938193a27398439143a04390438043403132a0) = box27785_12_gram55_run32 :=
  run_from_eq row27785Orientation.signs 32 12 0x76517621752161b752b621b6b27661a571a475a3b193a193b571b271534121808270a940a6207620b398b19860b473a471a470a4a3847384a184b084a08475a354a3b193a1938193a27398439143a04390438043403132a0 box27785_12_gram55_run0_eq (box27785_12_gram55_run32_eq)

def box27785_12_gram55 : Tree 12 := .close 44 0x76517621752161b752b621b6b27661a571a475a3b193a193b571b271534121808270a940a6207620b398b19860b473a471a470a4a3847384a184b084a08475a354a3b193a1938193a27398439143a04390438043403132a0
private theorem box27785_12_gram55_checked : box27785_12_gram55.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram55_run (by decide +kernel)

private def box27785_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram54_right.bind (run row27785Orientation.signs 32 0xb0646072706276b1b7a864b76485617586b460b471a4b194b08475a3a193769254a192a0b490ba40a94085a996b761a573a470a49784a3847384a184b084a08495a3a1938193b083a27398439143a043904380435341403132a0))).map Grid.toRows)
private def box27785_12_gram56_run0 : Option (Grid 12) := box27785_12_gram56_run0Rows.map Grid.ofRows
private theorem box27785_12_gram56_run0_eq : (box27785_12_gram54_right.bind (run row27785Orientation.signs 32 0xb0646072706276b1b7a864b76485617586b460b471a4b194b08475a3a193769254a192a0b490ba40a94085a996b761a573a470a49784a3847384a184b084a08495a3a1938193b083a27398439143a043904380435341403132a0)) = box27785_12_gram56_run0 := by decide +kernel

private def box27785_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram56_run0.bind (run row27785Orientation.signs 13 0xb0646072706276b1b7a864b76485617586b460b471a4b194b084))).map Grid.toRows)
private def box27785_12_gram56_run32 : Option (Grid 12) := box27785_12_gram56_run32Rows.map Grid.ofRows
private theorem box27785_12_gram56_run32_eq : (box27785_12_gram56_run0.bind (run row27785Orientation.signs 13 0xb0646072706276b1b7a864b76485617586b460b471a4b194b084)) = box27785_12_gram56_run32 := by decide +kernel

private theorem box27785_12_gram56_run : box27785_12_gram54_right.bind (run row27785Orientation.signs 45 0xb0646072706276b1b7a864b76485617586b460b471a4b194b08475a3a193769254a192a0b490ba40a94085a996b761a573a470a49784a3847384a184b084a08495a3a1938193b083a27398439143a043904380435341403132a0) = box27785_12_gram56_run32 :=
  run_from_eq row27785Orientation.signs 32 13 0xb0646072706276b1b7a864b76485617586b460b471a4b194b08475a3a193769254a192a0b490ba40a94085a996b761a573a470a49784a3847384a184b084a08495a3a1938193b083a27398439143a043904380435341403132a0 box27785_12_gram56_run0_eq (box27785_12_gram56_run32_eq)

def box27785_12_gram56 : Tree 12 := .close 45 0xb0646072706276b1b7a864b76485617586b460b471a4b194b08475a3a193769254a192a0b490ba40a94085a996b761a573a470a49784a3847384a184b084a08495a3a1938193b083a27398439143a043904380435341403132a0
private theorem box27785_12_gram56_checked : box27785_12_gram56.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram56_run (by decide +kernel)

def box27785_12_gram54 : Tree 12 := .split 37 0x648586b4a27332a0a27332a085a9b7a897b4ba84a27398436072954132a0b490ba40a940984070a4a08497a395a354a3b083a273804364818031a94064b775a473a4a784a38473848143 3 4 (111189051370323) box27785_12_gram55 box27785_12_gram56
private theorem box27785_12_gram54_checked : box27785_12_gram54.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram54_run box27785_12_gram54_left_eq box27785_12_gram54_right_eq box27785_12_gram55_checked box27785_12_gram56_checked

def box27785_12_gram52 : Tree 12 := .split 14 0xa3b8ba84a273867132a0b490b083a2739143b043a043904380434031 4 8 (-83196539360450) box27785_12_gram53 box27785_12_gram54
private theorem box27785_12_gram52_checked : box27785_12_gram52.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram52_run box27785_12_gram52_left_eq box27785_12_gram52_right_eq box27785_12_gram53_checked box27785_12_gram54_checked

private def box27785_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram51_right.bind (run row27785Orientation.signs 32 0xb562b571b24042b9b7a842b752b6b26571a4ba84a18475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b471a4b394ba84a18475a3b193a193b273a273a253b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba84a08454a352a3b193b273a273b043b54132a0b490a3b880b4b39475a354a3b193a273b043a04332a0b490a3b8b7a8b394ba84b083a2735341903132a0b490b3847384b084a08454a3a2739143b043a043904380434031))).map Grid.toRows)
private def box27785_12_gram57_run0 : Option (Grid 12) := box27785_12_gram57_run0Rows.map Grid.ofRows
private theorem box27785_12_gram57_run0_eq : (box27785_12_gram51_right.bind (run row27785Orientation.signs 32 0xb562b571b24042b9b7a842b752b6b26571a4ba84a18475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b471a4b394ba84a18475a3b193a193b273a273a253b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba84a08454a352a3b193b273a273b043b54132a0b490a3b880b4b39475a354a3b193a273b043a04332a0b490a3b8b7a8b394ba84b083a2735341903132a0b490b3847384b084a08454a3a2739143b043a043904380434031)) = box27785_12_gram57_run0 := by decide +kernel

private def box27785_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram57_run0.bind (run row27785Orientation.signs 32 0xb562b571b24042b9b7a842b752b6b26571a4ba84a18475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b471a4b394ba84a18475a3b193a193b273a273a253b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba84a08454a352a3b193b273a273b043b54132a0b490a3b8))).map Grid.toRows)
private def box27785_12_gram57_run32 : Option (Grid 12) := box27785_12_gram57_run32Rows.map Grid.ofRows
private theorem box27785_12_gram57_run32_eq : (box27785_12_gram57_run0.bind (run row27785Orientation.signs 32 0xb562b571b24042b9b7a842b752b6b26571a4ba84a18475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b471a4b394ba84a18475a3b193a193b273a273a253b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba84a08454a352a3b193b273a273b043b54132a0b490a3b8)) = box27785_12_gram57_run32 := by decide +kernel

private def box27785_12_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram57_run32.bind (run row27785Orientation.signs 30 0xb562b571b24042b9b7a842b752b6b26571a4ba84a18475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b471a4b394))).map Grid.toRows)
private def box27785_12_gram57_run64 : Option (Grid 12) := box27785_12_gram57_run64Rows.map Grid.ofRows
private theorem box27785_12_gram57_run64_eq : (box27785_12_gram57_run32.bind (run row27785Orientation.signs 30 0xb562b571b24042b9b7a842b752b6b26571a4ba84a18475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b471a4b394)) = box27785_12_gram57_run64 := by decide +kernel

private theorem box27785_12_gram57_run : box27785_12_gram51_right.bind (run row27785Orientation.signs 94 0xb562b571b24042b9b7a842b752b6b26571a4ba84a18475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b471a4b394ba84a18475a3b193a193b273a273a253b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba84a08454a352a3b193b273a273b043b54132a0b490a3b880b4b39475a354a3b193a273b043a04332a0b490a3b8b7a8b394ba84b083a2735341903132a0b490b3847384b084a08454a3a2739143b043a043904380434031) = box27785_12_gram57_run64 :=
  run_from_eq row27785Orientation.signs 32 62 0xb562b571b24042b9b7a842b752b6b26571a4ba84a18475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b471a4b394ba84a18475a3b193a193b273a273a253b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba84a08454a352a3b193b273a273b043b54132a0b490a3b880b4b39475a354a3b193a273b043a04332a0b490a3b8b7a8b394ba84b083a2735341903132a0b490b3847384b084a08454a3a2739143b043a043904380434031 box27785_12_gram57_run0_eq (run_from_eq row27785Orientation.signs 32 30 0xb562b571b24042b9b7a842b752b6b26571a4ba84a18475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b471a4b394ba84a18475a3b193a193b273a273a253b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba84a08454a352a3b193b273a273b043b54132a0b490a3b8 box27785_12_gram57_run32_eq (box27785_12_gram57_run64_eq))

def box27785_12_gram57 : Tree 12 := .close 94 0xb562b571b24042b9b7a842b752b6b26571a4ba84a18475a352a3b193a193b273a273b0437532b57192a032a0b490a940a3b8b7a852b681b471a4b394ba84a18475a3b193a193b273a273a253b043a0437532b54132a0b490a940a3b8b7a852b681b4b394ba84a08454a352a3b193b273a273b043b54132a0b490a3b880b4b39475a354a3b193a273b043a04332a0b490a3b8b7a8b394ba84b083a2735341903132a0b490b3847384b084a08454a3a2739143b043a043904380434031
private theorem box27785_12_gram57_checked : box27785_12_gram57.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram57_run (by decide +kernel)

def box27785_12_gram51 : Tree 12 := .split 16 0x3270a3b8ba84b49092b770a4a084b083ba73a041a287a784b3847384a1848043 3 4 (115908038543488) box27785_12_gram52 box27785_12_gram57
private theorem box27785_12_gram51_checked : box27785_12_gram51.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram51_run box27785_12_gram51_left_eq box27785_12_gram51_right_eq box27785_12_gram52_checked box27785_12_gram57_checked

private def box27785_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram50_right.bind (run row27785Orientation.signs 4 0xa041a28775a4a184))).map Grid.toRows)
private def box27785_12_gram58_run0 : Option (Grid 12) := box27785_12_gram58_run0Rows.map Grid.ofRows
private theorem box27785_12_gram58_run0_eq : (box27785_12_gram50_right.bind (run row27785Orientation.signs 4 0xa041a28775a4a184)) = box27785_12_gram58_run0 := by decide +kernel

private theorem box27785_12_gram58_run : box27785_12_gram50_right.bind (run row27785Orientation.signs 4 0xa041a28775a4a184) = box27785_12_gram58_run0 :=
  box27785_12_gram58_run0_eq

private def box27785_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram58_run0 0 0 3 4 (115908038543488) false).map Grid.toRows)
private def box27785_12_gram58_left : Option (Grid 12) := box27785_12_gram58_leftRows.map Grid.ofRows
private theorem box27785_12_gram58_left_eq : splitChild? row27785Orientation.signs box27785_12_gram58_run0 0 0 3 4 (115908038543488) false = box27785_12_gram58_left := by decide +kernel

private def box27785_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram58_run0 0 0 3 4 (115908038543488) true).map Grid.toRows)
private def box27785_12_gram58_right : Option (Grid 12) := box27785_12_gram58_rightRows.map Grid.ofRows
private theorem box27785_12_gram58_right_eq : splitChild? row27785Orientation.signs box27785_12_gram58_run0 0 0 3 4 (115908038543488) true = box27785_12_gram58_right := by decide +kernel

private def box27785_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram58_left.bind (run row27785Orientation.signs 32 0x648586b454a15341b49085a964b785a4b08495a354a3a193648186719541b490b7a871a4a384a184b08481939843ba90b490a9409840a340b084a084b193b0839143a0439043804354314031))).map Grid.toRows)
private def box27785_12_gram59_run0 : Option (Grid 12) := box27785_12_gram59_run0Rows.map Grid.ofRows
private theorem box27785_12_gram59_run0_eq : (box27785_12_gram58_left.bind (run row27785Orientation.signs 32 0x648586b454a15341b49085a964b785a4b08495a354a3a193648186719541b490b7a871a4a384a184b08481939843ba90b490a9409840a340b084a084b193b0839143a0439043804354314031)) = box27785_12_gram59_run0 := by decide +kernel

private def box27785_12_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram59_run0.bind (run row27785Orientation.signs 6 0x648586b454a15341b49085a9))).map Grid.toRows)
private def box27785_12_gram59_run32 : Option (Grid 12) := box27785_12_gram59_run32Rows.map Grid.ofRows
private theorem box27785_12_gram59_run32_eq : (box27785_12_gram59_run0.bind (run row27785Orientation.signs 6 0x648586b454a15341b49085a9)) = box27785_12_gram59_run32 := by decide +kernel

private theorem box27785_12_gram59_run : box27785_12_gram58_left.bind (run row27785Orientation.signs 38 0x648586b454a15341b49085a964b785a4b08495a354a3a193648186719541b490b7a871a4a384a184b08481939843ba90b490a9409840a340b084a084b193b0839143a0439043804354314031) = box27785_12_gram59_run32 :=
  run_from_eq row27785Orientation.signs 32 6 0x648586b454a15341b49085a964b785a4b08495a354a3a193648186719541b490b7a871a4a384a184b08481939843ba90b490a9409840a340b084a084b193b0839143a0439043804354314031 box27785_12_gram59_run0_eq (box27785_12_gram59_run32_eq)

private def box27785_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram59_run32 0 0 4 8 (-72904107019360) false).map Grid.toRows)
private def box27785_12_gram59_left : Option (Grid 12) := box27785_12_gram59_leftRows.map Grid.ofRows
private theorem box27785_12_gram59_left_eq : splitChild? row27785Orientation.signs box27785_12_gram59_run32 0 0 4 8 (-72904107019360) false = box27785_12_gram59_left := by decide +kernel

private def box27785_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram59_run32 0 0 4 8 (-72904107019360) true).map Grid.toRows)
private def box27785_12_gram59_right : Option (Grid 12) := box27785_12_gram59_rightRows.map Grid.ofRows
private theorem box27785_12_gram59_right_eq : splitChild? row27785Orientation.signs box27785_12_gram59_run32 0 0 4 8 (-72904107019360) true = box27785_12_gram59_right := by decide +kernel

private def box27785_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram59_left.bind (run row27785Orientation.signs 32 0xb7607620b7a860b4b084b064607276b1b490ba40b7a864b76485617586b485a4b08475a354a3b1935341b490ba40762085a9b7a8648586b460b485a4ba84b3847384b08495a390a3607254a1b49061a5648586b485a473a471a470a4a784a384a184b084a084984380436481))).map Grid.toRows)
private def box27785_12_gram60_run0 : Option (Grid 12) := box27785_12_gram60_run0Rows.map Grid.ofRows
private theorem box27785_12_gram60_run0_eq : (box27785_12_gram59_left.bind (run row27785Orientation.signs 32 0xb7607620b7a860b4b084b064607276b1b490ba40b7a864b76485617586b485a4b08475a354a3b1935341b490ba40762085a9b7a8648586b460b485a4ba84b3847384b08495a390a3607254a1b49061a5648586b485a473a471a470a4a784a384a184b084a084984380436481)) = box27785_12_gram60_run0 := by decide +kernel

private def box27785_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram60_run0.bind (run row27785Orientation.signs 22 0xb7607620b7a860b4b084b064607276b1b490ba40b7a864b76485617586b485a4b08475a354a3b1935341b490))).map Grid.toRows)
private def box27785_12_gram60_run32 : Option (Grid 12) := box27785_12_gram60_run32Rows.map Grid.ofRows
private theorem box27785_12_gram60_run32_eq : (box27785_12_gram60_run0.bind (run row27785Orientation.signs 22 0xb7607620b7a860b4b084b064607276b1b490ba40b7a864b76485617586b485a4b08475a354a3b1935341b490)) = box27785_12_gram60_run32 := by decide +kernel

private theorem box27785_12_gram60_run : box27785_12_gram59_left.bind (run row27785Orientation.signs 54 0xb7607620b7a860b4b084b064607276b1b490ba40b7a864b76485617586b485a4b08475a354a3b1935341b490ba40762085a9b7a8648586b460b485a4ba84b3847384b08495a390a3607254a1b49061a5648586b485a473a471a470a4a784a384a184b084a084984380436481) = box27785_12_gram60_run32 :=
  run_from_eq row27785Orientation.signs 32 22 0xb7607620b7a860b4b084b064607276b1b490ba40b7a864b76485617586b485a4b08475a354a3b1935341b490ba40762085a9b7a8648586b460b485a4ba84b3847384b08495a390a3607254a1b49061a5648586b485a473a471a470a4a784a384a184b084a084984380436481 box27785_12_gram60_run0_eq (box27785_12_gram60_run32_eq)

def box27785_12_gram60 : Tree 12 := .close 54 0xb7607620b7a860b4b084b064607276b1b490ba40b7a864b76485617586b485a4b08475a354a3b1935341b490ba40762085a9b7a8648586b460b485a4ba84b3847384b08495a390a3607254a1b49061a5648586b485a473a471a470a4a784a384a184b084a084984380436481
private theorem box27785_12_gram60_checked : box27785_12_gram60.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram60_run (by decide +kernel)

private def box27785_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram59_right.bind (run row27785Orientation.signs 30 0x7152753252b671a4a784a18475a352a3a273b571b27121808270327075a9b7a8b19884a771a470a4ba84a7849784a3847384a184a084819398438043))).map Grid.toRows)
private def box27785_12_gram61_run0 : Option (Grid 12) := box27785_12_gram61_run0Rows.map Grid.ofRows
private theorem box27785_12_gram61_run0_eq : (box27785_12_gram59_right.bind (run row27785Orientation.signs 30 0x7152753252b671a4a784a18475a352a3a273b571b27121808270327075a9b7a8b19884a771a470a4ba84a7849784a3847384a184a084819398438043)) = box27785_12_gram61_run0 := by decide +kernel

private theorem box27785_12_gram61_run : box27785_12_gram59_right.bind (run row27785Orientation.signs 30 0x7152753252b671a4a784a18475a352a3a273b571b27121808270327075a9b7a8b19884a771a470a4ba84a7849784a3847384a184a084819398438043) = box27785_12_gram61_run0 :=
  box27785_12_gram61_run0_eq

def box27785_12_gram61 : Tree 12 := .close 30 0x7152753252b671a4a784a18475a352a3a273b571b27121808270327075a9b7a8b19884a771a470a4ba84a7849784a3847384a184a084819398438043
private theorem box27785_12_gram61_checked : box27785_12_gram61.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram61_run (by decide +kernel)

def box27785_12_gram59 : Tree 12 := .split 38 0x648586b454a15341b49085a964b785a4b08495a354a3a193648186719541b490b7a871a4a384a184b08481939843ba90b490a9409840a340b084a084b193b0839143a0439043804354314031 4 8 (-72904107019360) box27785_12_gram60 box27785_12_gram61
private theorem box27785_12_gram59_checked : box27785_12_gram59.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram59_run box27785_12_gram59_left_eq box27785_12_gram59_right_eq box27785_12_gram60_checked box27785_12_gram61_checked

private def box27785_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram58_right.bind (run row27785Orientation.signs 32 0xa273b043a04332a0a3b8b394ba84a273a04332a0b490a3b8ba84a273b04332a0b490a3b8ba84ba74b083a27353419031b490327070a4b3847384b084a08454a3b0839143a043904380434031))).map Grid.toRows)
private def box27785_12_gram62_run0 : Option (Grid 12) := box27785_12_gram62_run0Rows.map Grid.ofRows
private theorem box27785_12_gram62_run0_eq : (box27785_12_gram58_right.bind (run row27785Orientation.signs 32 0xa273b043a04332a0a3b8b394ba84a273a04332a0b490a3b8ba84a273b04332a0b490a3b8ba84ba74b083a27353419031b490327070a4b3847384b084a08454a3b0839143a043904380434031)) = box27785_12_gram62_run0 := by decide +kernel

private def box27785_12_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram62_run0.bind (run row27785Orientation.signs 6 0xa273b043a04332a0a3b8b394))).map Grid.toRows)
private def box27785_12_gram62_run32 : Option (Grid 12) := box27785_12_gram62_run32Rows.map Grid.ofRows
private theorem box27785_12_gram62_run32_eq : (box27785_12_gram62_run0.bind (run row27785Orientation.signs 6 0xa273b043a04332a0a3b8b394)) = box27785_12_gram62_run32 := by decide +kernel

private theorem box27785_12_gram62_run : box27785_12_gram58_right.bind (run row27785Orientation.signs 38 0xa273b043a04332a0a3b8b394ba84a273a04332a0b490a3b8ba84a273b04332a0b490a3b8ba84ba74b083a27353419031b490327070a4b3847384b084a08454a3b0839143a043904380434031) = box27785_12_gram62_run32 :=
  run_from_eq row27785Orientation.signs 32 6 0xa273b043a04332a0a3b8b394ba84a273a04332a0b490a3b8ba84a273b04332a0b490a3b8ba84ba74b083a27353419031b490327070a4b3847384b084a08454a3b0839143a043904380434031 box27785_12_gram62_run0_eq (box27785_12_gram62_run32_eq)

private def box27785_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram62_run32 0 0 4 8 (-72904107019360) false).map Grid.toRows)
private def box27785_12_gram62_left : Option (Grid 12) := box27785_12_gram62_leftRows.map Grid.ofRows
private theorem box27785_12_gram62_left_eq : splitChild? row27785Orientation.signs box27785_12_gram62_run32 0 0 4 8 (-72904107019360) false = box27785_12_gram62_left := by decide +kernel

private def box27785_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram62_run32 0 0 4 8 (-72904107019360) true).map Grid.toRows)
private def box27785_12_gram62_right : Option (Grid 12) := box27785_12_gram62_rightRows.map Grid.ofRows
private theorem box27785_12_gram62_right_eq : splitChild? row27785Orientation.signs box27785_12_gram62_run32 0 0 4 8 (-72904107019360) true = box27785_12_gram62_right := by decide +kernel

private def box27785_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram62_left.bind (run row27785Orientation.signs 32 0xb562b571b24042b752b6b26552a3b193b5627532b57142a032a0b49052b6b265b273a273a253b043a0437532b57132a0a3b8b7a852b6b394ba8475a352a3b193b273a273a043b57132a0b490a3b8b7a871a4b394ba8475a3b193a193b083a273a04332a0b490a940a3b8ba84a784b3847384a184b084a0848043))).map Grid.toRows)
private def box27785_12_gram63_run0 : Option (Grid 12) := box27785_12_gram63_run0Rows.map Grid.ofRows
private theorem box27785_12_gram63_run0_eq : (box27785_12_gram62_left.bind (run row27785Orientation.signs 32 0xb562b571b24042b752b6b26552a3b193b5627532b57142a032a0b49052b6b265b273a273a253b043a0437532b57132a0a3b8b7a852b6b394ba8475a352a3b193b273a273a043b57132a0b490a3b8b7a871a4b394ba8475a3b193a193b083a273a04332a0b490a940a3b8ba84a784b3847384a184b084a0848043)) = box27785_12_gram63_run0 := by decide +kernel

private def box27785_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram63_run0.bind (run row27785Orientation.signs 29 0xb562b571b24042b752b6b26552a3b193b5627532b57142a032a0b49052b6b265b273a273a253b043a0437532b57132a0a3b8b7a852b6b394ba84))).map Grid.toRows)
private def box27785_12_gram63_run32 : Option (Grid 12) := box27785_12_gram63_run32Rows.map Grid.ofRows
private theorem box27785_12_gram63_run32_eq : (box27785_12_gram63_run0.bind (run row27785Orientation.signs 29 0xb562b571b24042b752b6b26552a3b193b5627532b57142a032a0b49052b6b265b273a273a253b043a0437532b57132a0a3b8b7a852b6b394ba84)) = box27785_12_gram63_run32 := by decide +kernel

private theorem box27785_12_gram63_run : box27785_12_gram62_left.bind (run row27785Orientation.signs 61 0xb562b571b24042b752b6b26552a3b193b5627532b57142a032a0b49052b6b265b273a273a253b043a0437532b57132a0a3b8b7a852b6b394ba8475a352a3b193b273a273a043b57132a0b490a3b8b7a871a4b394ba8475a3b193a193b083a273a04332a0b490a940a3b8ba84a784b3847384a184b084a0848043) = box27785_12_gram63_run32 :=
  run_from_eq row27785Orientation.signs 32 29 0xb562b571b24042b752b6b26552a3b193b5627532b57142a032a0b49052b6b265b273a273a253b043a0437532b57132a0a3b8b7a852b6b394ba8475a352a3b193b273a273a043b57132a0b490a3b8b7a871a4b394ba8475a3b193a193b083a273a04332a0b490a940a3b8ba84a784b3847384a184b084a0848043 box27785_12_gram63_run0_eq (box27785_12_gram63_run32_eq)

def box27785_12_gram63 : Tree 12 := .close 61 0xb562b571b24042b752b6b26552a3b193b5627532b57142a032a0b49052b6b265b273a273a253b043a0437532b57132a0a3b8b7a852b6b394ba8475a352a3b193b273a273a043b57132a0b490a3b8b7a871a4b394ba8475a3b193a193b083a273a04332a0b490a940a3b8ba84a784b3847384a184b084a0848043
private theorem box27785_12_gram63_checked : box27785_12_gram63.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram63_run (by decide +kernel)

private def box27785_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram62_right.bind (run row27785Orientation.signs 32 0x32a773a5a784a384a25353a2753232a084a752b6a784a3847384a08452a3b273a273a253b57132a0b7a884a752b673a471a4b394ba84a784b384a3847384a184a08475a352a3a1938193b273a2739843b57132a0b490a9409840b7a884a775a473a471a4ba84a784a3847384a184b084a08475a354a3b193a2738143804332a0b490))).map Grid.toRows)
private def box27785_12_gram64_run0 : Option (Grid 12) := box27785_12_gram64_run0Rows.map Grid.ofRows
private theorem box27785_12_gram64_run0_eq : (box27785_12_gram62_right.bind (run row27785Orientation.signs 32 0x32a773a5a784a384a25353a2753232a084a752b6a784a3847384a08452a3b273a273a253b57132a0b7a884a752b673a471a4b394ba84a784b384a3847384a184a08475a352a3a1938193b273a2739843b57132a0b490a9409840b7a884a775a473a471a4ba84a784a3847384a184b084a08475a354a3b193a2738143804332a0b490)) = box27785_12_gram64_run0 := by decide +kernel

private def box27785_12_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram64_run0.bind (run row27785Orientation.signs 32 0x32a773a5a784a384a25353a2753232a084a752b6a784a3847384a08452a3b273a273a253b57132a0b7a884a752b673a471a4b394ba84a784b384a3847384a184a084))).map Grid.toRows)
private def box27785_12_gram64_run32 : Option (Grid 12) := box27785_12_gram64_run32Rows.map Grid.ofRows
private theorem box27785_12_gram64_run32_eq : (box27785_12_gram64_run0.bind (run row27785Orientation.signs 32 0x32a773a5a784a384a25353a2753232a084a752b6a784a3847384a08452a3b273a273a253b57132a0b7a884a752b673a471a4b394ba84a784b384a3847384a184a084)) = box27785_12_gram64_run32 := by decide +kernel

private def box27785_12_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram64_run32.bind (run row27785Orientation.signs 1 0x32a7))).map Grid.toRows)
private def box27785_12_gram64_run64 : Option (Grid 12) := box27785_12_gram64_run64Rows.map Grid.ofRows
private theorem box27785_12_gram64_run64_eq : (box27785_12_gram64_run32.bind (run row27785Orientation.signs 1 0x32a7)) = box27785_12_gram64_run64 := by decide +kernel

private theorem box27785_12_gram64_run : box27785_12_gram62_right.bind (run row27785Orientation.signs 65 0x32a773a5a784a384a25353a2753232a084a752b6a784a3847384a08452a3b273a273a253b57132a0b7a884a752b673a471a4b394ba84a784b384a3847384a184a08475a352a3a1938193b273a2739843b57132a0b490a9409840b7a884a775a473a471a4ba84a784a3847384a184b084a08475a354a3b193a2738143804332a0b490) = box27785_12_gram64_run64 :=
  run_from_eq row27785Orientation.signs 32 33 0x32a773a5a784a384a25353a2753232a084a752b6a784a3847384a08452a3b273a273a253b57132a0b7a884a752b673a471a4b394ba84a784b384a3847384a184a08475a352a3a1938193b273a2739843b57132a0b490a9409840b7a884a775a473a471a4ba84a784a3847384a184b084a08475a354a3b193a2738143804332a0b490 box27785_12_gram64_run0_eq (run_from_eq row27785Orientation.signs 32 1 0x32a773a5a784a384a25353a2753232a084a752b6a784a3847384a08452a3b273a273a253b57132a0b7a884a752b673a471a4b394ba84a784b384a3847384a184a084 box27785_12_gram64_run32_eq (box27785_12_gram64_run64_eq))

def box27785_12_gram64 : Tree 12 := .close 65 0x32a773a5a784a384a25353a2753232a084a752b6a784a3847384a08452a3b273a273a253b57132a0b7a884a752b673a471a4b394ba84a784b384a3847384a184a08475a352a3a1938193b273a2739843b57132a0b490a9409840b7a884a775a473a471a4ba84a784a3847384a184b084a08475a354a3b193a2738143804332a0b490
private theorem box27785_12_gram64_checked : box27785_12_gram64.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram64_run (by decide +kernel)

def box27785_12_gram62 : Tree 12 := .split 38 0xa273b043a04332a0a3b8b394ba84a273a04332a0b490a3b8ba84a273b04332a0b490a3b8ba84ba74b083a27353419031b490327070a4b3847384b084a08454a3b0839143a043904380434031 4 8 (-72904107019360) box27785_12_gram63 box27785_12_gram64
private theorem box27785_12_gram62_checked : box27785_12_gram62.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram58_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram62_run box27785_12_gram62_left_eq box27785_12_gram62_right_eq box27785_12_gram63_checked box27785_12_gram64_checked

def box27785_12_gram58 : Tree 12 := .split 4 0xa041a28775a4a184 3 4 (115908038543488) box27785_12_gram59 box27785_12_gram62
private theorem box27785_12_gram58_checked : box27785_12_gram58.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram58_run box27785_12_gram58_left_eq box27785_12_gram58_right_eq box27785_12_gram59_checked box27785_12_gram62_checked

def box27785_12_gram50 : Tree 12 := .split 7 0xa19797b454a3b4939143a0434031 4 8 (-78050323189905) box27785_12_gram51 box27785_12_gram58
theorem box27785_12_gram50_checked : box27785_12_gram50.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram50_run box27785_12_gram50_left_eq box27785_12_gram50_right_eq box27785_12_gram51_checked box27785_12_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
