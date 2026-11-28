module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram2127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2126_left.bind (run row27686Orientation.signs 5 0x63723210217375a12130))).map Grid.toRows)
private def box27686_26_gram2127_run0 : Option (Grid 12) := box27686_26_gram2127_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2127_run0_eq : (box27686_26_gram2126_left.bind (run row27686Orientation.signs 5 0x63723210217375a12130)) = box27686_26_gram2127_run0 := by decide +kernel

private theorem box27686_26_gram2127_run : box27686_26_gram2126_left.bind (run row27686Orientation.signs 5 0x63723210217375a12130) = box27686_26_gram2127_run0 :=
  box27686_26_gram2127_run0_eq

private def box27686_26_gram2127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2127_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2127_left : Option (Grid 12) := box27686_26_gram2127_leftRows.map Grid.ofRows
private theorem box27686_26_gram2127_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2127_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2127_left := by decide +kernel

private def box27686_26_gram2127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2127_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2127_right : Option (Grid 12) := box27686_26_gram2127_rightRows.map Grid.ofRows
private theorem box27686_26_gram2127_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2127_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2127_right := by decide +kernel

private def box27686_26_gram2128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2127_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram2128_run0 : Option (Grid 12) := box27686_26_gram2128_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2128_run0_eq : (box27686_26_gram2127_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717031)) = box27686_26_gram2128_run0 := by decide +kernel

private theorem box27686_26_gram2128_run : box27686_26_gram2127_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717031) = box27686_26_gram2128_run0 :=
  box27686_26_gram2128_run0_eq

private def box27686_26_gram2128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2128_run0 0 0 3 7 (61378247929926) false).map Grid.toRows)
private def box27686_26_gram2128_left : Option (Grid 12) := box27686_26_gram2128_leftRows.map Grid.ofRows
private theorem box27686_26_gram2128_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2128_run0 0 0 3 7 (61378247929926) false = box27686_26_gram2128_left := by decide +kernel

private def box27686_26_gram2128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2128_run0 0 0 3 7 (61378247929926) true).map Grid.toRows)
private def box27686_26_gram2128_right : Option (Grid 12) := box27686_26_gram2128_rightRows.map Grid.ofRows
private theorem box27686_26_gram2128_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2128_run0 0 0 3 7 (61378247929926) true = box27686_26_gram2128_right := by decide +kernel

private def box27686_26_gram2129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2128_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996b884a798b6617581732173807387a182a196718621762161758273973176219840321084a761a5817321738073a653765391439043635287a14031327043a787a35273a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2129_run0 : Option (Grid 12) := box27686_26_gram2129_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2129_run0_eq : (box27686_26_gram2128_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984086b996b884a798b6617581732173807387a182a196718621762161758273973176219840321084a761a5817321738073a653765391439043635287a14031327043a787a35273a3715371437170313270)) = box27686_26_gram2129_run0 := by decide +kernel

private def box27686_26_gram2129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2129_run0.bind (run row27686Orientation.signs 15 0x86b996b898b6967186217621984086b996b884a798b66175817321738073))).map Grid.toRows)
private def box27686_26_gram2129_run32 : Option (Grid 12) := box27686_26_gram2129_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2129_run32_eq : (box27686_26_gram2129_run0.bind (run row27686Orientation.signs 15 0x86b996b898b6967186217621984086b996b884a798b66175817321738073)) = box27686_26_gram2129_run32 := by decide +kernel

private theorem box27686_26_gram2129_run : box27686_26_gram2128_left.bind (run row27686Orientation.signs 47 0x86b996b898b6967186217621984086b996b884a798b6617581732173807387a182a196718621762161758273973176219840321084a761a5817321738073a653765391439043635287a14031327043a787a35273a3715371437170313270) = box27686_26_gram2129_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b6967186217621984086b996b884a798b6617581732173807387a182a196718621762161758273973176219840321084a761a5817321738073a653765391439043635287a14031327043a787a35273a3715371437170313270 box27686_26_gram2129_run0_eq (box27686_26_gram2129_run32_eq)

def box27686_26_gram2129 : Tree 12 := .close 47 0x86b996b898b6967186217621984086b996b884a798b6617581732173807387a182a196718621762161758273973176219840321084a761a5817321738073a653765391439043635287a14031327043a787a35273a3715371437170313270
private theorem box27686_26_gram2129_checked : box27686_26_gram2129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2128_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2129_run (by decide +kernel)

private def box27686_26_gram2130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2128_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b996b898b66175967186217621984061759731762184a061a58493a2738273817321738073a653765391439043635287a182a14031327043a787a352732173a073a072a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2130_run0 : Option (Grid 12) := box27686_26_gram2130_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2130_run0_eq : (box27686_26_gram2128_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b996b898b66175967186217621984061759731762184a061a58493a2738273817321738073a653765391439043635287a182a14031327043a787a352732173a073a072a3715371437170313270)) = box27686_26_gram2130_run0 := by decide +kernel

private def box27686_26_gram2130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2130_run0.bind (run row27686Orientation.signs 16 0x409884a798b687a3a382873296718261862186b996b898b66175967186217621))).map Grid.toRows)
private def box27686_26_gram2130_run32 : Option (Grid 12) := box27686_26_gram2130_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2130_run32_eq : (box27686_26_gram2130_run0.bind (run row27686Orientation.signs 16 0x409884a798b687a3a382873296718261862186b996b898b66175967186217621)) = box27686_26_gram2130_run32 := by decide +kernel

private theorem box27686_26_gram2130_run : box27686_26_gram2128_right.bind (run row27686Orientation.signs 48 0x409884a798b687a3a382873296718261862186b996b898b66175967186217621984061759731762184a061a58493a2738273817321738073a653765391439043635287a182a14031327043a787a352732173a073a072a3715371437170313270) = box27686_26_gram2130_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x409884a798b687a3a382873296718261862186b996b898b66175967186217621984061759731762184a061a58493a2738273817321738073a653765391439043635287a182a14031327043a787a352732173a073a072a3715371437170313270 box27686_26_gram2130_run0_eq (box27686_26_gram2130_run32_eq)

def box27686_26_gram2130 : Tree 12 := .close 48 0x409884a798b687a3a382873296718261862186b996b898b66175967186217621984061759731762184a061a58493a2738273817321738073a653765391439043635287a182a14031327043a787a352732173a073a072a3715371437170313270
private theorem box27686_26_gram2130_checked : box27686_26_gram2130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2128_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2130_run (by decide +kernel)

def box27686_26_gram2128 : Tree 12 := .split 5 0x43a775a1a471a3717031 3 7 (61378247929926) box27686_26_gram2129 box27686_26_gram2130
private theorem box27686_26_gram2128_checked : box27686_26_gram2128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2127_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2128_run box27686_26_gram2128_left_eq box27686_26_gram2128_right_eq box27686_26_gram2129_checked box27686_26_gram2130_checked

private def box27686_26_gram2131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2127_right.bind (run row27686Orientation.signs 17 0x213061a5a653765363526320321052732173607275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_26_gram2131_run0 : Option (Grid 12) := box27686_26_gram2131_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2131_run0_eq : (box27686_26_gram2127_right.bind (run row27686Orientation.signs 17 0x213061a5a653765363526320321052732173607275a1a4715471a371537143717031)) = box27686_26_gram2131_run0 := by decide +kernel

private theorem box27686_26_gram2131_run : box27686_26_gram2127_right.bind (run row27686Orientation.signs 17 0x213061a5a653765363526320321052732173607275a1a4715471a371537143717031) = box27686_26_gram2131_run0 :=
  box27686_26_gram2131_run0_eq

private def box27686_26_gram2131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2131_run0 0 0 3 7 (61378247929926) false).map Grid.toRows)
private def box27686_26_gram2131_left : Option (Grid 12) := box27686_26_gram2131_leftRows.map Grid.ofRows
private theorem box27686_26_gram2131_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2131_run0 0 0 3 7 (61378247929926) false = box27686_26_gram2131_left := by decide +kernel

private def box27686_26_gram2131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2131_run0 0 0 3 7 (61378247929926) true).map Grid.toRows)
private def box27686_26_gram2131_right : Option (Grid 12) := box27686_26_gram2131_rightRows.map Grid.ofRows
private theorem box27686_26_gram2131_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2131_run0 0 0 3 7 (61378247929926) true = box27686_26_gram2131_right := by decide +kernel

private def box27686_26_gram2132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2131_left.bind (run row27686Orientation.signs 32 0x6175a273827321737621321021733210217332102173321021739840321084a781732173807387a1817387a182a196719541973176213210617581732173914387a1403176212130321043a787a32173a072a371537170313210))).map Grid.toRows)
private def box27686_26_gram2132_run0 : Option (Grid 12) := box27686_26_gram2132_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2132_run0_eq : (box27686_26_gram2131_left.bind (run row27686Orientation.signs 32 0x6175a273827321737621321021733210217332102173321021739840321084a781732173807387a1817387a182a196719541973176213210617581732173914387a1403176212130321043a787a32173a072a371537170313210)) = box27686_26_gram2132_run0 := by decide +kernel

private def box27686_26_gram2132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2132_run0.bind (run row27686Orientation.signs 13 0x6175a27382732173762132102173321021733210217332102173))).map Grid.toRows)
private def box27686_26_gram2132_run32 : Option (Grid 12) := box27686_26_gram2132_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2132_run32_eq : (box27686_26_gram2132_run0.bind (run row27686Orientation.signs 13 0x6175a27382732173762132102173321021733210217332102173)) = box27686_26_gram2132_run32 := by decide +kernel

private theorem box27686_26_gram2132_run : box27686_26_gram2131_left.bind (run row27686Orientation.signs 45 0x6175a273827321737621321021733210217332102173321021739840321084a781732173807387a1817387a182a196719541973176213210617581732173914387a1403176212130321043a787a32173a072a371537170313210) = box27686_26_gram2132_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x6175a273827321737621321021733210217332102173321021739840321084a781732173807387a1817387a182a196719541973176213210617581732173914387a1403176212130321043a787a32173a072a371537170313210 box27686_26_gram2132_run0_eq (box27686_26_gram2132_run32_eq)

private def box27686_26_gram2132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2132_run32 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram2132_left : Option (Grid 12) := box27686_26_gram2132_leftRows.map Grid.ofRows
private theorem box27686_26_gram2132_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2132_run32 0 0 1 10 (123887935485335) false = box27686_26_gram2132_left := by decide +kernel

private def box27686_26_gram2132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2132_run32 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram2132_right : Option (Grid 12) := box27686_26_gram2132_rightRows.map Grid.ofRows
private theorem box27686_26_gram2132_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2132_run32 0 0 1 10 (123887935485335) true = box27686_26_gram2132_right := by decide +kernel

private def box27686_26_gram2133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2132_left.bind (run row27686Orientation.signs 28 0x8162826186b996b898b69675957482738173975386719541984096406475617587a38173807387a175a184a164a154a1a4716471a371a621))).map Grid.toRows)
private def box27686_26_gram2133_run0 : Option (Grid 12) := box27686_26_gram2133_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2133_run0_eq : (box27686_26_gram2132_left.bind (run row27686Orientation.signs 28 0x8162826186b996b898b69675957482738173975386719541984096406475617587a38173807387a175a184a164a154a1a4716471a371a621)) = box27686_26_gram2133_run0 := by decide +kernel

private theorem box27686_26_gram2133_run : box27686_26_gram2132_left.bind (run row27686Orientation.signs 28 0x8162826186b996b898b69675957482738173975386719541984096406475617587a38173807387a175a184a164a154a1a4716471a371a621) = box27686_26_gram2133_run0 :=
  box27686_26_gram2133_run0_eq

def box27686_26_gram2133 : Tree 12 := .close 28 0x8162826186b996b898b69675957482738173975386719541984096406475617587a38173807387a175a184a164a154a1a4716471a371a621
private theorem box27686_26_gram2133_checked : box27686_26_gram2133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2132_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2133_run (by decide +kernel)

private def box27686_26_gram2134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2132_right.bind (run row27686Orientation.signs 32 0x218661a5a685617585a375a382a381a38573a2732173a38285a182618621762132a086b996b898b696759574a27382738173217397539543537153418621762132a0984096b843a798b696756175957487a382a3a27381732173a07380739753954387a175a184a154a182a1a471a371862176213210))).map Grid.toRows)
private def box27686_26_gram2134_run0 : Option (Grid 12) := box27686_26_gram2134_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2134_run0_eq : (box27686_26_gram2132_right.bind (run row27686Orientation.signs 32 0x218661a5a685617585a375a382a381a38573a2732173a38285a182618621762132a086b996b898b696759574a27382738173217397539543537153418621762132a0984096b843a798b696756175957487a382a3a27381732173a07380739753954387a175a184a154a182a1a471a371862176213210)) = box27686_26_gram2134_run0 := by decide +kernel

private def box27686_26_gram2134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2134_run0.bind (run row27686Orientation.signs 27 0x218661a5a685617585a375a382a381a38573a2732173a38285a182618621762132a086b996b898b696759574a2738273817321739753))).map Grid.toRows)
private def box27686_26_gram2134_run32 : Option (Grid 12) := box27686_26_gram2134_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2134_run32_eq : (box27686_26_gram2134_run0.bind (run row27686Orientation.signs 27 0x218661a5a685617585a375a382a381a38573a2732173a38285a182618621762132a086b996b898b696759574a2738273817321739753)) = box27686_26_gram2134_run32 := by decide +kernel

private theorem box27686_26_gram2134_run : box27686_26_gram2132_right.bind (run row27686Orientation.signs 59 0x218661a5a685617585a375a382a381a38573a2732173a38285a182618621762132a086b996b898b696759574a27382738173217397539543537153418621762132a0984096b843a798b696756175957487a382a3a27381732173a07380739753954387a175a184a154a182a1a471a371862176213210) = box27686_26_gram2134_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x218661a5a685617585a375a382a381a38573a2732173a38285a182618621762132a086b996b898b696759574a27382738173217397539543537153418621762132a0984096b843a798b696756175957487a382a3a27381732173a07380739753954387a175a184a154a182a1a471a371862176213210 box27686_26_gram2134_run0_eq (box27686_26_gram2134_run32_eq)

def box27686_26_gram2134 : Tree 12 := .close 59 0x218661a5a685617585a375a382a381a38573a2732173a38285a182618621762132a086b996b898b696759574a27382738173217397539543537153418621762132a0984096b843a798b696756175957487a382a3a27381732173a07380739753954387a175a184a154a182a1a471a371862176213210
private theorem box27686_26_gram2134_checked : box27686_26_gram2134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2132_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2134_run (by decide +kernel)

def box27686_26_gram2132 : Tree 12 := .split 45 0x6175a273827321737621321021733210217332102173321021739840321084a781732173807387a1817387a182a196719541973176213210617581732173914387a1403176212130321043a787a32173a072a371537170313210 1 10 (123887935485335) box27686_26_gram2133 box27686_26_gram2134
private theorem box27686_26_gram2132_checked : box27686_26_gram2132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2131_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2132_run box27686_26_gram2132_left_eq box27686_26_gram2132_right_eq box27686_26_gram2133_checked box27686_26_gram2134_checked

private def box27686_26_gram2135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2131_right.bind (run row27686Orientation.signs 32 0x762184a761758173217387a196719731762132a06175a273817321739753914387a195414031762132a043a787a3a2732173a0739143a072a371437170313210))).map Grid.toRows)
private def box27686_26_gram2135_run0 : Option (Grid 12) := box27686_26_gram2135_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2135_run0_eq : (box27686_26_gram2131_right.bind (run row27686Orientation.signs 32 0x762184a761758173217387a196719731762132a06175a273817321739753914387a195414031762132a043a787a3a2732173a0739143a072a371437170313210)) = box27686_26_gram2135_run0 := by decide +kernel

private theorem box27686_26_gram2135_run : box27686_26_gram2131_right.bind (run row27686Orientation.signs 32 0x762184a761758173217387a196719731762132a06175a273817321739753914387a195414031762132a043a787a3a2732173a0739143a072a371437170313210) = box27686_26_gram2135_run0 :=
  box27686_26_gram2135_run0_eq

private def box27686_26_gram2135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2135_run0 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram2135_left : Option (Grid 12) := box27686_26_gram2135_leftRows.map Grid.ofRows
private theorem box27686_26_gram2135_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2135_run0 0 0 1 10 (123887935485335) false = box27686_26_gram2135_left := by decide +kernel

private def box27686_26_gram2135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2135_run0 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram2135_right : Option (Grid 12) := box27686_26_gram2135_rightRows.map Grid.ofRows
private theorem box27686_26_gram2135_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2135_run0 0 0 1 10 (123887935485335) true = box27686_26_gram2135_right := by decide +kernel

private def box27686_26_gram2136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2135_left.bind (run row27686Orientation.signs 28 0x218621656182826186b996b898b69675827352738173975386715371954132a09840617587a38173a073807387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram2136_run0 : Option (Grid 12) := box27686_26_gram2136_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2136_run0_eq : (box27686_26_gram2135_left.bind (run row27686Orientation.signs 28 0x218621656182826186b996b898b69675827352738173975386715371954132a09840617587a38173a073807387a175a184a154a1a471a371)) = box27686_26_gram2136_run0 := by decide +kernel

private theorem box27686_26_gram2136_run : box27686_26_gram2135_left.bind (run row27686Orientation.signs 28 0x218621656182826186b996b898b69675827352738173975386715371954132a09840617587a38173a073807387a175a184a154a1a471a371) = box27686_26_gram2136_run0 :=
  box27686_26_gram2136_run0_eq

def box27686_26_gram2136 : Tree 12 := .close 28 0x218621656182826186b996b898b69675827352738173975386715371954132a09840617587a38173a073807387a175a184a154a1a471a371
private theorem box27686_26_gram2136_checked : box27686_26_gram2136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2135_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2136_run (by decide +kernel)

private def box27686_26_gram2137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2135_right.bind (run row27686Orientation.signs 32 0x409884a798b687a396a390a380a3a07380a2a3828732a68163718261a6218621762132a0a940984086b996b898b69675a27382738173217380739753954384a18671537195415341403132a0984043a7617587a38173a073807387a175a184a154a182a1a471a371))).map Grid.toRows)
private def box27686_26_gram2137_run0 : Option (Grid 12) := box27686_26_gram2137_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2137_run0_eq : (box27686_26_gram2135_right.bind (run row27686Orientation.signs 32 0x409884a798b687a396a390a380a3a07380a2a3828732a68163718261a6218621762132a0a940984086b996b898b69675a27382738173217380739753954384a18671537195415341403132a0984043a7617587a38173a073807387a175a184a154a182a1a471a371)) = box27686_26_gram2137_run0 := by decide +kernel

private def box27686_26_gram2137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2137_run0.bind (run row27686Orientation.signs 20 0x409884a798b687a396a390a380a3a07380a2a3828732a68163718261a6218621762132a0a9409840))).map Grid.toRows)
private def box27686_26_gram2137_run32 : Option (Grid 12) := box27686_26_gram2137_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2137_run32_eq : (box27686_26_gram2137_run0.bind (run row27686Orientation.signs 20 0x409884a798b687a396a390a380a3a07380a2a3828732a68163718261a6218621762132a0a9409840)) = box27686_26_gram2137_run32 := by decide +kernel

private theorem box27686_26_gram2137_run : box27686_26_gram2135_right.bind (run row27686Orientation.signs 52 0x409884a798b687a396a390a380a3a07380a2a3828732a68163718261a6218621762132a0a940984086b996b898b69675a27382738173217380739753954384a18671537195415341403132a0984043a7617587a38173a073807387a175a184a154a182a1a471a371) = box27686_26_gram2137_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x409884a798b687a396a390a380a3a07380a2a3828732a68163718261a6218621762132a0a940984086b996b898b69675a27382738173217380739753954384a18671537195415341403132a0984043a7617587a38173a073807387a175a184a154a182a1a471a371 box27686_26_gram2137_run0_eq (box27686_26_gram2137_run32_eq)

def box27686_26_gram2137 : Tree 12 := .close 52 0x409884a798b687a396a390a380a3a07380a2a3828732a68163718261a6218621762132a0a940984086b996b898b69675a27382738173217380739753954384a18671537195415341403132a0984043a7617587a38173a073807387a175a184a154a182a1a471a371
private theorem box27686_26_gram2137_checked : box27686_26_gram2137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2135_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2137_run (by decide +kernel)

def box27686_26_gram2135 : Tree 12 := .split 32 0x762184a761758173217387a196719731762132a06175a273817321739753914387a195414031762132a043a787a3a2732173a0739143a072a371437170313210 1 10 (123887935485335) box27686_26_gram2136 box27686_26_gram2137
private theorem box27686_26_gram2135_checked : box27686_26_gram2135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2131_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2135_run box27686_26_gram2135_left_eq box27686_26_gram2135_right_eq box27686_26_gram2136_checked box27686_26_gram2137_checked

def box27686_26_gram2131 : Tree 12 := .split 17 0x213061a5a653765363526320321052732173607275a1a4715471a371537143717031 3 7 (61378247929926) box27686_26_gram2132 box27686_26_gram2135
private theorem box27686_26_gram2131_checked : box27686_26_gram2131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2127_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2131_run box27686_26_gram2131_left_eq box27686_26_gram2131_right_eq box27686_26_gram2132_checked box27686_26_gram2135_checked

def box27686_26_gram2127 : Tree 12 := .split 5 0x63723210217375a12130 1 7 (-38946335238856) box27686_26_gram2128 box27686_26_gram2131
theorem box27686_26_gram2127_checked : box27686_26_gram2127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2126_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2127_run box27686_26_gram2127_left_eq box27686_26_gram2127_right_eq box27686_26_gram2128_checked box27686_26_gram2131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
