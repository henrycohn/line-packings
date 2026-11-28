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
private def box27686_26_gram2376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2358_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_26_gram2376_run0 : Option (Grid 12) := box27686_26_gram2376_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2376_run0_eq : (box27686_26_gram2358_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_26_gram2376_run0 := by decide +kernel

private theorem box27686_26_gram2376_run : box27686_26_gram2358_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_26_gram2376_run0 :=
  box27686_26_gram2376_run0_eq

private def box27686_26_gram2376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2376_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram2376_left : Option (Grid 12) := box27686_26_gram2376_leftRows.map Grid.ofRows
private theorem box27686_26_gram2376_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2376_run0 0 0 1 10 (129547090978453) false = box27686_26_gram2376_left := by decide +kernel

private def box27686_26_gram2376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2376_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram2376_right : Option (Grid 12) := box27686_26_gram2376_rightRows.map Grid.ofRows
private theorem box27686_26_gram2376_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2376_run0 0 0 1 10 (129547090978453) true = box27686_26_gram2376_right := by decide +kernel

private def box27686_26_gram2377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2376_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_26_gram2377_run0 : Option (Grid 12) := box27686_26_gram2377_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2377_run0_eq : (box27686_26_gram2376_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_26_gram2377_run0 := by decide +kernel

private theorem box27686_26_gram2377_run : box27686_26_gram2376_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_26_gram2377_run0 :=
  box27686_26_gram2377_run0_eq

private def box27686_26_gram2377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2377_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2377_left : Option (Grid 12) := box27686_26_gram2377_leftRows.map Grid.ofRows
private theorem box27686_26_gram2377_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2377_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2377_left := by decide +kernel

private def box27686_26_gram2377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2377_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2377_right : Option (Grid 12) := box27686_26_gram2377_rightRows.map Grid.ofRows
private theorem box27686_26_gram2377_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2377_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2377_right := by decide +kernel

private def box27686_26_gram2378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2377_left.bind (run row27686Orientation.signs 8 0x547143a7504375a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram2378_run0 : Option (Grid 12) := box27686_26_gram2378_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2378_run0_eq : (box27686_26_gram2377_left.bind (run row27686Orientation.signs 8 0x547143a7504375a1a471a37143717031)) = box27686_26_gram2378_run0 := by decide +kernel

private theorem box27686_26_gram2378_run : box27686_26_gram2377_left.bind (run row27686Orientation.signs 8 0x547143a7504375a1a471a37143717031) = box27686_26_gram2378_run0 :=
  box27686_26_gram2378_run0_eq

private def box27686_26_gram2378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2378_run0 0 0 3 7 (84961771122275) false).map Grid.toRows)
private def box27686_26_gram2378_left : Option (Grid 12) := box27686_26_gram2378_leftRows.map Grid.ofRows
private theorem box27686_26_gram2378_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2378_run0 0 0 3 7 (84961771122275) false = box27686_26_gram2378_left := by decide +kernel

private def box27686_26_gram2378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2378_run0 0 0 3 7 (84961771122275) true).map Grid.toRows)
private def box27686_26_gram2378_right : Option (Grid 12) := box27686_26_gram2378_rightRows.map Grid.ofRows
private theorem box27686_26_gram2378_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2378_run0 0 0 3 7 (84961771122275) true = box27686_26_gram2378_right := by decide +kernel

private def box27686_26_gram2379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2378_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762186b996b8617596718671762161757621984061a5a62184a061a58073765387a1a62161a584938193a27321739753a65363529541973198a0a9405273a0738073914363724031327043a787a376536372a072a371537143717031))).map Grid.toRows)
private def box27686_26_gram2379_run0 : Option (Grid 12) := box27686_26_gram2379_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2379_run0_eq : (box27686_26_gram2378_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186716371762186b996b8617596718671762161757621984061a5a62184a061a58073765387a1a62161a584938193a27321739753a65363529541973198a0a9405273a0738073914363724031327043a787a376536372a072a371537143717031)) = box27686_26_gram2379_run0 := by decide +kernel

private def box27686_26_gram2379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2379_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6967186716371762186b996b8617596718671762161757621984061a5a62184a061a5))).map Grid.toRows)
private def box27686_26_gram2379_run32 : Option (Grid 12) := box27686_26_gram2379_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2379_run32_eq : (box27686_26_gram2379_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b6967186716371762186b996b8617596718671762161757621984061a5a62184a061a5)) = box27686_26_gram2379_run32 := by decide +kernel

private theorem box27686_26_gram2379_run : box27686_26_gram2378_left.bind (run row27686Orientation.signs 53 0x63b996b8b39898b6967186716371762186b996b8617596718671762161757621984061a5a62184a061a58073765387a1a62161a584938193a27321739753a65363529541973198a0a9405273a0738073914363724031327043a787a376536372a072a371537143717031) = box27686_26_gram2379_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b6967186716371762186b996b8617596718671762161757621984061a5a62184a061a58073765387a1a62161a584938193a27321739753a65363529541973198a0a9405273a0738073914363724031327043a787a376536372a072a371537143717031 box27686_26_gram2379_run0_eq (box27686_26_gram2379_run32_eq)

def box27686_26_gram2379 : Tree 12 := .close 53 0x63b996b8b39898b6967186716371762186b996b8617596718671762161757621984061a5a62184a061a58073765387a1a62161a584938193a27321739753a65363529541973198a0a9405273a0738073914363724031327043a787a376536372a072a371537143717031
private theorem box27686_26_gram2379_checked : box27686_26_gram2379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2378_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2379_run (by decide +kernel)

private def box27686_26_gram2380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2378_right.bind (run row27686Orientation.signs 22 0x635284a06372527321738073765363724031327032a787a38493a07376536372a072a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2380_run0 : Option (Grid 12) := box27686_26_gram2380_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2380_run0_eq : (box27686_26_gram2378_right.bind (run row27686Orientation.signs 22 0x635284a06372527321738073765363724031327032a787a38493a07376536372a072a3715371437170313270)) = box27686_26_gram2380_run0 := by decide +kernel

private theorem box27686_26_gram2380_run : box27686_26_gram2378_right.bind (run row27686Orientation.signs 22 0x635284a06372527321738073765363724031327032a787a38493a07376536372a072a3715371437170313270) = box27686_26_gram2380_run0 :=
  box27686_26_gram2380_run0_eq

private def box27686_26_gram2380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2380_run0 0 0 1 10 (123887935485335) false).map Grid.toRows)
private def box27686_26_gram2380_left : Option (Grid 12) := box27686_26_gram2380_leftRows.map Grid.ofRows
private theorem box27686_26_gram2380_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2380_run0 0 0 1 10 (123887935485335) false = box27686_26_gram2380_left := by decide +kernel

private def box27686_26_gram2380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2380_run0 0 0 1 10 (123887935485335) true).map Grid.toRows)
private def box27686_26_gram2380_right : Option (Grid 12) := box27686_26_gram2380_rightRows.map Grid.ofRows
private theorem box27686_26_gram2380_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2380_run0 0 0 1 10 (123887935485335) true = box27686_26_gram2380_right := by decide +kernel

private def box27686_26_gram2381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2380_left.bind (run row27686Orientation.signs 32 0x98b6967598a3a382867195718261762121a0a94086b996b896758675617598a38573a273975387a185a1a0519541503186217621984061a58493819397838273a653765391436352537184a0a940984043a787a35273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram2381_run0 : Option (Grid 12) := box27686_26_gram2381_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2381_run0_eq : (box27686_26_gram2380_left.bind (run row27686Orientation.signs 32 0x98b6967598a3a382867195718261762121a0a94086b996b896758675617598a38573a273975387a185a1a0519541503186217621984061a58493819397838273a653765391436352537184a0a940984043a787a35273a07375a154a1a471a371)) = box27686_26_gram2381_run0 := by decide +kernel

private def box27686_26_gram2381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2381_run0.bind (run row27686Orientation.signs 16 0x98b6967598a3a382867195718261762121a0a94086b996b896758675617598a3))).map Grid.toRows)
private def box27686_26_gram2381_run32 : Option (Grid 12) := box27686_26_gram2381_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2381_run32_eq : (box27686_26_gram2381_run0.bind (run row27686Orientation.signs 16 0x98b6967598a3a382867195718261762121a0a94086b996b896758675617598a3)) = box27686_26_gram2381_run32 := by decide +kernel

private theorem box27686_26_gram2381_run : box27686_26_gram2380_left.bind (run row27686Orientation.signs 48 0x98b6967598a3a382867195718261762121a0a94086b996b896758675617598a38573a273975387a185a1a0519541503186217621984061a58493819397838273a653765391436352537184a0a940984043a787a35273a07375a154a1a471a371) = box27686_26_gram2381_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b6967598a3a382867195718261762121a0a94086b996b896758675617598a38573a273975387a185a1a0519541503186217621984061a58493819397838273a653765391436352537184a0a940984043a787a35273a07375a154a1a471a371 box27686_26_gram2381_run0_eq (box27686_26_gram2381_run32_eq)

def box27686_26_gram2381 : Tree 12 := .close 48 0x98b6967598a3a382867195718261762121a0a94086b996b896758675617598a38573a273975387a185a1a0519541503186217621984061a58493819397838273a653765391436352537184a0a940984043a787a35273a07375a154a1a471a371
private theorem box27686_26_gram2381_checked : box27686_26_gram2381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2380_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2381_run (by decide +kernel)

private def box27686_26_gram2382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2380_right.bind (run row27686Orientation.signs 28 0x86b996b898b696759753867195719541762161759143537176219840213043a732a721a761a587a3a2739753a653765375a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram2382_run0 : Option (Grid 12) := box27686_26_gram2382_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2382_run0_eq : (box27686_26_gram2380_right.bind (run row27686Orientation.signs 28 0x86b996b898b696759753867195719541762161759143537176219840213043a732a721a761a587a3a2739753a653765375a154a1a471a371)) = box27686_26_gram2382_run0 := by decide +kernel

private theorem box27686_26_gram2382_run : box27686_26_gram2380_right.bind (run row27686Orientation.signs 28 0x86b996b898b696759753867195719541762161759143537176219840213043a732a721a761a587a3a2739753a653765375a154a1a471a371) = box27686_26_gram2382_run0 :=
  box27686_26_gram2382_run0_eq

def box27686_26_gram2382 : Tree 12 := .close 28 0x86b996b898b696759753867195719541762161759143537176219840213043a732a721a761a587a3a2739753a653765375a154a1a471a371
private theorem box27686_26_gram2382_checked : box27686_26_gram2382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2380_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2382_run (by decide +kernel)

def box27686_26_gram2380 : Tree 12 := .split 22 0x635284a06372527321738073765363724031327032a787a38493a07376536372a072a3715371437170313270 1 10 (123887935485335) box27686_26_gram2381 box27686_26_gram2382
private theorem box27686_26_gram2380_checked : box27686_26_gram2380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2378_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2380_run box27686_26_gram2380_left_eq box27686_26_gram2380_right_eq box27686_26_gram2381_checked box27686_26_gram2382_checked

def box27686_26_gram2378 : Tree 12 := .split 8 0x547143a7504375a1a471a37143717031 3 7 (84961771122275) box27686_26_gram2379 box27686_26_gram2380
private theorem box27686_26_gram2378_checked : box27686_26_gram2378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2377_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2378_run box27686_26_gram2378_left_eq box27686_26_gram2378_right_eq box27686_26_gram2379_checked box27686_26_gram2380_checked

private def box27686_26_gram2383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2377_right.bind (run row27686Orientation.signs 17 0x632032a0a273527332a0a27353713270a073a072607275a1a4715471a37143717031))).map Grid.toRows)
private def box27686_26_gram2383_run0 : Option (Grid 12) := box27686_26_gram2383_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2383_run0_eq : (box27686_26_gram2377_right.bind (run row27686Orientation.signs 17 0x632032a0a273527332a0a27353713270a073a072607275a1a4715471a37143717031)) = box27686_26_gram2383_run0 := by decide +kernel

private theorem box27686_26_gram2383_run : box27686_26_gram2377_right.bind (run row27686Orientation.signs 17 0x632032a0a273527332a0a27353713270a073a072607275a1a4715471a37143717031) = box27686_26_gram2383_run0 :=
  box27686_26_gram2383_run0_eq

private def box27686_26_gram2383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2383_run0 0 0 3 7 (84961771122275) false).map Grid.toRows)
private def box27686_26_gram2383_left : Option (Grid 12) := box27686_26_gram2383_leftRows.map Grid.ofRows
private theorem box27686_26_gram2383_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2383_run0 0 0 3 7 (84961771122275) false = box27686_26_gram2383_left := by decide +kernel

private def box27686_26_gram2383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2383_run0 0 0 3 7 (84961771122275) true).map Grid.toRows)
private def box27686_26_gram2383_right : Option (Grid 12) := box27686_26_gram2383_rightRows.map Grid.ofRows
private theorem box27686_26_gram2383_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2383_run0 0 0 3 7 (84961771122275) true = box27686_26_gram2383_right := by decide +kernel

private def box27686_26_gram2384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2383_left.bind (run row27686Orientation.signs 32 0x8621213086b996b832a721a798b6967582a3a2738173a38287328671826186b996b898b695769675617586717621984096b821a798b696756175a27321738671762184a032a06175a2738273817321738073975387a184719541762198a032a0a940974021a761a5a273817321738073a65376539143635287a1403132a043a732a787a3a2735273a073a072a37153717031))).map Grid.toRows)
private def box27686_26_gram2384_run0 : Option (Grid 12) := box27686_26_gram2384_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2384_run0_eq : (box27686_26_gram2383_left.bind (run row27686Orientation.signs 32 0x8621213086b996b832a721a798b6967582a3a2738173a38287328671826186b996b898b695769675617586717621984096b821a798b696756175a27321738671762184a032a06175a2738273817321738073975387a184719541762198a032a0a940974021a761a5a273817321738073a65376539143635287a1403132a043a732a787a3a2735273a073a072a37153717031)) = box27686_26_gram2384_run0 := by decide +kernel

private def box27686_26_gram2384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2384_run0.bind (run row27686Orientation.signs 32 0x8621213086b996b832a721a798b6967582a3a2738173a38287328671826186b996b898b695769675617586717621984096b821a798b696756175a27321738671762184a032a06175a2738273817321738073))).map Grid.toRows)
private def box27686_26_gram2384_run32 : Option (Grid 12) := box27686_26_gram2384_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2384_run32_eq : (box27686_26_gram2384_run0.bind (run row27686Orientation.signs 32 0x8621213086b996b832a721a798b6967582a3a2738173a38287328671826186b996b898b695769675617586717621984096b821a798b696756175a27321738671762184a032a06175a2738273817321738073)) = box27686_26_gram2384_run32 := by decide +kernel

private def box27686_26_gram2384_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2384_run32.bind (run row27686Orientation.signs 9 0x8621213086b996b832a721a798b6967582a3))).map Grid.toRows)
private def box27686_26_gram2384_run64 : Option (Grid 12) := box27686_26_gram2384_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2384_run64_eq : (box27686_26_gram2384_run32.bind (run row27686Orientation.signs 9 0x8621213086b996b832a721a798b6967582a3)) = box27686_26_gram2384_run64 := by decide +kernel

private theorem box27686_26_gram2384_run : box27686_26_gram2383_left.bind (run row27686Orientation.signs 73 0x8621213086b996b832a721a798b6967582a3a2738173a38287328671826186b996b898b695769675617586717621984096b821a798b696756175a27321738671762184a032a06175a2738273817321738073975387a184719541762198a032a0a940974021a761a5a273817321738073a65376539143635287a1403132a043a732a787a3a2735273a073a072a37153717031) = box27686_26_gram2384_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x8621213086b996b832a721a798b6967582a3a2738173a38287328671826186b996b898b695769675617586717621984096b821a798b696756175a27321738671762184a032a06175a2738273817321738073975387a184719541762198a032a0a940974021a761a5a273817321738073a65376539143635287a1403132a043a732a787a3a2735273a073a072a37153717031 box27686_26_gram2384_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x8621213086b996b832a721a798b6967582a3a2738173a38287328671826186b996b898b695769675617586717621984096b821a798b696756175a27321738671762184a032a06175a2738273817321738073 box27686_26_gram2384_run32_eq (box27686_26_gram2384_run64_eq))

def box27686_26_gram2384 : Tree 12 := .close 73 0x8621213086b996b832a721a798b6967582a3a2738173a38287328671826186b996b898b695769675617586717621984096b821a798b696756175a27321738671762184a032a06175a2738273817321738073975387a184719541762198a032a0a940974021a761a5a273817321738073a65376539143635287a1403132a043a732a787a3a2735273a073a072a37153717031
private theorem box27686_26_gram2384_checked : box27686_26_gram2384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2383_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2384_run (by decide +kernel)

private def box27686_26_gram2385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2383_right.bind (run row27686Orientation.signs 32 0x816281328261213086b996b898b6967561758273975386719541762198a032a0a9409740213021a76175a27381738073914387a14031762132a0213043a732a721a761a587a3a273a073a6537653a0726352a371537143717031))).map Grid.toRows)
private def box27686_26_gram2385_run0 : Option (Grid 12) := box27686_26_gram2385_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2385_run0_eq : (box27686_26_gram2383_right.bind (run row27686Orientation.signs 32 0x816281328261213086b996b898b6967561758273975386719541762198a032a0a9409740213021a76175a27381738073914387a14031762132a0213043a732a721a761a587a3a273a073a6537653a0726352a371537143717031)) = box27686_26_gram2385_run0 := by decide +kernel

private def box27686_26_gram2385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2385_run0.bind (run row27686Orientation.signs 13 0x816281328261213086b996b898b6967561758273975386719541))).map Grid.toRows)
private def box27686_26_gram2385_run32 : Option (Grid 12) := box27686_26_gram2385_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2385_run32_eq : (box27686_26_gram2385_run0.bind (run row27686Orientation.signs 13 0x816281328261213086b996b898b6967561758273975386719541)) = box27686_26_gram2385_run32 := by decide +kernel

private theorem box27686_26_gram2385_run : box27686_26_gram2383_right.bind (run row27686Orientation.signs 45 0x816281328261213086b996b898b6967561758273975386719541762198a032a0a9409740213021a76175a27381738073914387a14031762132a0213043a732a721a761a587a3a273a073a6537653a0726352a371537143717031) = box27686_26_gram2385_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x816281328261213086b996b898b6967561758273975386719541762198a032a0a9409740213021a76175a27381738073914387a14031762132a0213043a732a721a761a587a3a273a073a6537653a0726352a371537143717031 box27686_26_gram2385_run0_eq (box27686_26_gram2385_run32_eq)

def box27686_26_gram2385 : Tree 12 := .close 45 0x816281328261213086b996b898b6967561758273975386719541762198a032a0a9409740213021a76175a27381738073914387a14031762132a0213043a732a721a761a587a3a273a073a6537653a0726352a371537143717031
private theorem box27686_26_gram2385_checked : box27686_26_gram2385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2383_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2385_run (by decide +kernel)

def box27686_26_gram2383 : Tree 12 := .split 17 0x632032a0a273527332a0a27353713270a073a072607275a1a4715471a37143717031 3 7 (84961771122275) box27686_26_gram2384 box27686_26_gram2385
private theorem box27686_26_gram2383_checked : box27686_26_gram2383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2377_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2383_run box27686_26_gram2383_left_eq box27686_26_gram2383_right_eq box27686_26_gram2384_checked box27686_26_gram2385_checked

def box27686_26_gram2377 : Tree 12 := .split 1 0x54a1 1 7 (-38946335238856) box27686_26_gram2378 box27686_26_gram2383
private theorem box27686_26_gram2377_checked : box27686_26_gram2377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2376_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2377_run box27686_26_gram2377_left_eq box27686_26_gram2377_right_eq box27686_26_gram2378_checked box27686_26_gram2383_checked

private def box27686_26_gram2386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2376_right.bind (run row27686Orientation.signs 4 0x43a754a1a471a371))).map Grid.toRows)
private def box27686_26_gram2386_run0 : Option (Grid 12) := box27686_26_gram2386_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2386_run0_eq : (box27686_26_gram2376_right.bind (run row27686Orientation.signs 4 0x43a754a1a471a371)) = box27686_26_gram2386_run0 := by decide +kernel

private theorem box27686_26_gram2386_run : box27686_26_gram2376_right.bind (run row27686Orientation.signs 4 0x43a754a1a471a371) = box27686_26_gram2386_run0 :=
  box27686_26_gram2386_run0_eq

private def box27686_26_gram2386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2386_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2386_left : Option (Grid 12) := box27686_26_gram2386_leftRows.map Grid.ofRows
private theorem box27686_26_gram2386_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2386_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2386_left := by decide +kernel

private def box27686_26_gram2386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2386_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2386_right : Option (Grid 12) := box27686_26_gram2386_rightRows.map Grid.ofRows
private theorem box27686_26_gram2386_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2386_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2386_right := by decide +kernel

private def box27686_26_gram2387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2386_left.bind (run row27686Orientation.signs 16 0x32a0a2736372a0517051503132705471537132a75043a07275a1a471a3717031))).map Grid.toRows)
private def box27686_26_gram2387_run0 : Option (Grid 12) := box27686_26_gram2387_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2387_run0_eq : (box27686_26_gram2386_left.bind (run row27686Orientation.signs 16 0x32a0a2736372a0517051503132705471537132a75043a07275a1a471a3717031)) = box27686_26_gram2387_run0 := by decide +kernel

private theorem box27686_26_gram2387_run : box27686_26_gram2386_left.bind (run row27686Orientation.signs 16 0x32a0a2736372a0517051503132705471537132a75043a07275a1a471a3717031) = box27686_26_gram2387_run0 :=
  box27686_26_gram2387_run0_eq

private def box27686_26_gram2387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2387_run0 0 0 3 7 (84961771122275) false).map Grid.toRows)
private def box27686_26_gram2387_left : Option (Grid 12) := box27686_26_gram2387_leftRows.map Grid.ofRows
private theorem box27686_26_gram2387_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2387_run0 0 0 3 7 (84961771122275) false = box27686_26_gram2387_left := by decide +kernel

private def box27686_26_gram2387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2387_run0 0 0 3 7 (84961771122275) true).map Grid.toRows)
private def box27686_26_gram2387_right : Option (Grid 12) := box27686_26_gram2387_rightRows.map Grid.ofRows
private theorem box27686_26_gram2387_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2387_run0 0 0 3 7 (84961771122275) true = box27686_26_gram2387_right := by decide +kernel

private def box27686_26_gram2388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2387_left.bind (run row27686Orientation.signs 32 0x218686a5617585a375a382a38573a2738173a382a37287328261762132a0213086b996b821a798b6617587a382a3a273a3729671a6218621762198a032a0213021a7617582a38193a2738073a37287a182a1762198a032a0a9409740213021a761a5a2738273817380739753a65376536352a051705195415031403132a032a787a3a2735273a0739143a072a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram2388_run0 : Option (Grid 12) := box27686_26_gram2388_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2388_run0_eq : (box27686_26_gram2387_left.bind (run row27686Orientation.signs 32 0x218686a5617585a375a382a38573a2738173a382a37287328261762132a0213086b996b821a798b6617587a382a3a273a3729671a6218621762198a032a0213021a7617582a38193a2738073a37287a182a1762198a032a0a9409740213021a761a5a2738273817380739753a65376536352a051705195415031403132a032a787a3a2735273a0739143a072a3715371437170313270)) = box27686_26_gram2388_run0 := by decide +kernel

private def box27686_26_gram2388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2388_run0.bind (run row27686Orientation.signs 32 0x218686a5617585a375a382a38573a2738173a382a37287328261762132a0213086b996b821a798b6617587a382a3a273a3729671a6218621762198a032a0213021a7617582a38193a2738073a37287a182a1762198a0))).map Grid.toRows)
private def box27686_26_gram2388_run32 : Option (Grid 12) := box27686_26_gram2388_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2388_run32_eq : (box27686_26_gram2388_run0.bind (run row27686Orientation.signs 32 0x218686a5617585a375a382a38573a2738173a382a37287328261762132a0213086b996b821a798b6617587a382a3a273a3729671a6218621762198a032a0213021a7617582a38193a2738073a37287a182a1762198a0)) = box27686_26_gram2388_run32 := by decide +kernel

private def box27686_26_gram2388_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2388_run32.bind (run row27686Orientation.signs 11 0x218686a5617585a375a382a38573a2738173a382a372))).map Grid.toRows)
private def box27686_26_gram2388_run64 : Option (Grid 12) := box27686_26_gram2388_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2388_run64_eq : (box27686_26_gram2388_run32.bind (run row27686Orientation.signs 11 0x218686a5617585a375a382a38573a2738173a382a372)) = box27686_26_gram2388_run64 := by decide +kernel

private theorem box27686_26_gram2388_run : box27686_26_gram2387_left.bind (run row27686Orientation.signs 75 0x218686a5617585a375a382a38573a2738173a382a37287328261762132a0213086b996b821a798b6617587a382a3a273a3729671a6218621762198a032a0213021a7617582a38193a2738073a37287a182a1762198a032a0a9409740213021a761a5a2738273817380739753a65376536352a051705195415031403132a032a787a3a2735273a0739143a072a3715371437170313270) = box27686_26_gram2388_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x218686a5617585a375a382a38573a2738173a382a37287328261762132a0213086b996b821a798b6617587a382a3a273a3729671a6218621762198a032a0213021a7617582a38193a2738073a37287a182a1762198a032a0a9409740213021a761a5a2738273817380739753a65376536352a051705195415031403132a032a787a3a2735273a0739143a072a3715371437170313270 box27686_26_gram2388_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x218686a5617585a375a382a38573a2738173a382a37287328261762132a0213086b996b821a798b6617587a382a3a273a3729671a6218621762198a032a0213021a7617582a38193a2738073a37287a182a1762198a0 box27686_26_gram2388_run32_eq (box27686_26_gram2388_run64_eq))

def box27686_26_gram2388 : Tree 12 := .close 75 0x218686a5617585a375a382a38573a2738173a382a37287328261762132a0213086b996b821a798b6617587a382a3a273a3729671a6218621762198a032a0213021a7617582a38193a2738073a37287a182a1762198a032a0a9409740213021a761a5a2738273817380739753a65376536352a051705195415031403132a032a787a3a2735273a0739143a072a3715371437170313270
private theorem box27686_26_gram2388_checked : box27686_26_gram2388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2387_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2388_run (by decide +kernel)

private def box27686_26_gram2389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2387_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762198a02130321021a7617587a38193a2738073a372762198a032a0a9409740213021a761a587a3a27380739753a6537653a3726352a05195415031403132a032a787a3a2735273a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_26_gram2389_run0 : Option (Grid 12) := box27686_26_gram2389_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2389_run0_eq : (box27686_26_gram2387_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762198a02130321021a7617587a38193a2738073a372762198a032a0a9409740213021a761a587a3a27380739753a6537653a3726352a05195415031403132a032a787a3a2735273a0739143a072a371537143717031)) = box27686_26_gram2389_run0 := by decide +kernel

private def box27686_26_gram2389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2389_run0.bind (run row27686Orientation.signs 16 0x86b996b898b696718671762198a02130321021a7617587a38193a2738073a372))).map Grid.toRows)
private def box27686_26_gram2389_run32 : Option (Grid 12) := box27686_26_gram2389_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2389_run32_eq : (box27686_26_gram2389_run0.bind (run row27686Orientation.signs 16 0x86b996b898b696718671762198a02130321021a7617587a38193a2738073a372)) = box27686_26_gram2389_run32 := by decide +kernel

private theorem box27686_26_gram2389_run : box27686_26_gram2387_right.bind (run row27686Orientation.signs 48 0x86b996b898b696718671762198a02130321021a7617587a38193a2738073a372762198a032a0a9409740213021a761a587a3a27380739753a6537653a3726352a05195415031403132a032a787a3a2735273a0739143a072a371537143717031) = box27686_26_gram2389_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b996b898b696718671762198a02130321021a7617587a38193a2738073a372762198a032a0a9409740213021a761a587a3a27380739753a6537653a3726352a05195415031403132a032a787a3a2735273a0739143a072a371537143717031 box27686_26_gram2389_run0_eq (box27686_26_gram2389_run32_eq)

def box27686_26_gram2389 : Tree 12 := .close 48 0x86b996b898b696718671762198a02130321021a7617587a38193a2738073a372762198a032a0a9409740213021a761a587a3a27380739753a6537653a3726352a05195415031403132a032a787a3a2735273a0739143a072a371537143717031
private theorem box27686_26_gram2389_checked : box27686_26_gram2389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2387_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2389_run (by decide +kernel)

def box27686_26_gram2387 : Tree 12 := .split 16 0x32a0a2736372a0517051503132705471537132a75043a07275a1a471a3717031 3 7 (84961771122275) box27686_26_gram2388 box27686_26_gram2389
private theorem box27686_26_gram2387_checked : box27686_26_gram2387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2386_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2387_run box27686_26_gram2387_left_eq box27686_26_gram2387_right_eq box27686_26_gram2388_checked box27686_26_gram2389_checked

private def box27686_26_gram2390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2386_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867587a385a38573a37285417621a32198a0a94097402130321084a721a761a587a380a3a273a653a3726352a2715271a051503140312130321043a721a7a273527397535043a37263725371a2719541534132a02130321032a721a7a2732173a07380739143a07287a175a1a4715471a37143717031))).map Grid.toRows)
private def box27686_26_gram2390_run0 : Option (Grid 12) := box27686_26_gram2390_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2390_run0_eq : (box27686_26_gram2386_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867587a385a38573a37285417621a32198a0a94097402130321084a721a761a587a380a3a273a653a3726352a2715271a051503140312130321043a721a7a273527397535043a37263725371a2719541534132a02130321032a721a7a2732173a07380739143a07287a175a1a4715471a37143717031)) = box27686_26_gram2390_run0 := by decide +kernel

private def box27686_26_gram2390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2390_run0.bind (run row27686Orientation.signs 31 0x86b996b898b69675867587a385a38573a37285417621a32198a0a94097402130321084a721a761a587a380a3a273a653a3726352a2715271a05150314031))).map Grid.toRows)
private def box27686_26_gram2390_run32 : Option (Grid 12) := box27686_26_gram2390_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2390_run32_eq : (box27686_26_gram2390_run0.bind (run row27686Orientation.signs 31 0x86b996b898b69675867587a385a38573a37285417621a32198a0a94097402130321084a721a761a587a380a3a273a653a3726352a2715271a05150314031)) = box27686_26_gram2390_run32 := by decide +kernel

private theorem box27686_26_gram2390_run : box27686_26_gram2386_right.bind (run row27686Orientation.signs 63 0x86b996b898b69675867587a385a38573a37285417621a32198a0a94097402130321084a721a761a587a380a3a273a653a3726352a2715271a051503140312130321043a721a7a273527397535043a37263725371a2719541534132a02130321032a721a7a2732173a07380739143a07287a175a1a4715471a37143717031) = box27686_26_gram2390_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x86b996b898b69675867587a385a38573a37285417621a32198a0a94097402130321084a721a761a587a380a3a273a653a3726352a2715271a051503140312130321043a721a7a273527397535043a37263725371a2719541534132a02130321032a721a7a2732173a07380739143a07287a175a1a4715471a37143717031 box27686_26_gram2390_run0_eq (box27686_26_gram2390_run32_eq)

def box27686_26_gram2390 : Tree 12 := .close 63 0x86b996b898b69675867587a385a38573a37285417621a32198a0a94097402130321084a721a761a587a380a3a273a653a3726352a2715271a051503140312130321043a721a7a273527397535043a37263725371a2719541534132a02130321032a721a7a2732173a07380739143a07287a175a1a4715471a37143717031
private theorem box27686_26_gram2390_checked : box27686_26_gram2390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2386_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2390_run (by decide +kernel)

def box27686_26_gram2386 : Tree 12 := .split 4 0x43a754a1a471a371 1 7 (-38946335238856) box27686_26_gram2387 box27686_26_gram2390
private theorem box27686_26_gram2386_checked : box27686_26_gram2386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2376_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2386_run box27686_26_gram2386_left_eq box27686_26_gram2386_right_eq box27686_26_gram2387_checked box27686_26_gram2390_checked

def box27686_26_gram2376 : Tree 12 := .split 2 0x32707031 1 10 (129547090978453) box27686_26_gram2377 box27686_26_gram2386
theorem box27686_26_gram2376_checked : box27686_26_gram2376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2358_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2376_run box27686_26_gram2376_left_eq box27686_26_gram2376_right_eq box27686_26_gram2377_checked box27686_26_gram2386_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
