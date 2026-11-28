module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2912_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_31_gram2930_run0 : Option (Grid 12) := box27686_31_gram2930_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2930_run0_eq : (box27686_31_gram2912_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_31_gram2930_run0 := by decide +kernel

private theorem box27686_31_gram2930_run : box27686_31_gram2912_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_31_gram2930_run0 :=
  box27686_31_gram2930_run0_eq

private def box27686_31_gram2930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2930_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram2930_left : Option (Grid 12) := box27686_31_gram2930_leftRows.map Grid.ofRows
private theorem box27686_31_gram2930_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2930_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram2930_left := by decide +kernel

private def box27686_31_gram2930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2930_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram2930_right : Option (Grid 12) := box27686_31_gram2930_rightRows.map Grid.ofRows
private theorem box27686_31_gram2930_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2930_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram2930_right := by decide +kernel

private def box27686_31_gram2931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2930_left.bind (run row27686Orientation.signs 7 0x635252736372327075a153717031))).map Grid.toRows)
private def box27686_31_gram2931_run0 : Option (Grid 12) := box27686_31_gram2931_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2931_run0_eq : (box27686_31_gram2930_left.bind (run row27686Orientation.signs 7 0x635252736372327075a153717031)) = box27686_31_gram2931_run0 := by decide +kernel

private theorem box27686_31_gram2931_run : box27686_31_gram2930_left.bind (run row27686Orientation.signs 7 0x635252736372327075a153717031) = box27686_31_gram2931_run0 :=
  box27686_31_gram2931_run0_eq

private def box27686_31_gram2931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2931_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram2931_left : Option (Grid 12) := box27686_31_gram2931_leftRows.map Grid.ofRows
private theorem box27686_31_gram2931_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2931_run0 0 0 3 7 (63243988010995) false = box27686_31_gram2931_left := by decide +kernel

private def box27686_31_gram2931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2931_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram2931_right : Option (Grid 12) := box27686_31_gram2931_rightRows.map Grid.ofRows
private theorem box27686_31_gram2931_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2931_run0 0 0 3 7 (63243988010995) true = box27686_31_gram2931_right := by decide +kernel

private def box27686_31_gram2932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2931_left.bind (run row27686Orientation.signs 24 0x762161752173762132a0a273217332a0a27332a0a273954132a061a5a273a073a65376539143a072a371537143717031))).map Grid.toRows)
private def box27686_31_gram2932_run0 : Option (Grid 12) := box27686_31_gram2932_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2932_run0_eq : (box27686_31_gram2931_left.bind (run row27686Orientation.signs 24 0x762161752173762132a0a273217332a0a27332a0a273954132a061a5a273a073a65376539143a072a371537143717031)) = box27686_31_gram2932_run0 := by decide +kernel

private theorem box27686_31_gram2932_run : box27686_31_gram2931_left.bind (run row27686Orientation.signs 24 0x762161752173762132a0a273217332a0a27332a0a273954132a061a5a273a073a65376539143a072a371537143717031) = box27686_31_gram2932_run0 :=
  box27686_31_gram2932_run0_eq

private def box27686_31_gram2932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2932_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2932_left : Option (Grid 12) := box27686_31_gram2932_leftRows.map Grid.ofRows
private theorem box27686_31_gram2932_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2932_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2932_left := by decide +kernel

private def box27686_31_gram2932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2932_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2932_right : Option (Grid 12) := box27686_31_gram2932_rightRows.map Grid.ofRows
private theorem box27686_31_gram2932_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2932_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2932_right := by decide +kernel

private def box27686_31_gram2933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2932_left.bind (run row27686Orientation.signs 32 0xa673a653a382638276328261862186b963b996b8b39898b6617582a3a2739671637182618621762132a0984086b996b884a798b6617582a3a27381732173807387a182a196718621762132a0984086b996b884a798b6617582a3a27381732173a073807387a182a196717051973150318621762132a098406175a273827381732173a073807397539543914390439571537170514031762132a084a743a7617587a3a273a0735073975387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2933_run0 : Option (Grid 12) := box27686_31_gram2933_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2933_run0_eq : (box27686_31_gram2932_left.bind (run row27686Orientation.signs 32 0xa673a653a382638276328261862186b963b996b8b39898b6617582a3a2739671637182618621762132a0984086b996b884a798b6617582a3a27381732173807387a182a196718621762132a0984086b996b884a798b6617582a3a27381732173a073807387a182a196717051973150318621762132a098406175a273827381732173a073807397539543914390439571537170514031762132a084a743a7617587a3a273a0735073975387a175a154a182a1a471a371)) = box27686_31_gram2933_run0 := by decide +kernel

private def box27686_31_gram2933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2933_run0.bind (run row27686Orientation.signs 32 0xa673a653a382638276328261862186b963b996b8b39898b6617582a3a2739671637182618621762132a0984086b996b884a798b6617582a3a27381732173807387a182a196718621762132a0984086b996b884a798b6617582a3a27381732173a073807387a182a196717051973150318621762132a0))).map Grid.toRows)
private def box27686_31_gram2933_run32 : Option (Grid 12) := box27686_31_gram2933_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2933_run32_eq : (box27686_31_gram2933_run0.bind (run row27686Orientation.signs 32 0xa673a653a382638276328261862186b963b996b8b39898b6617582a3a2739671637182618621762132a0984086b996b884a798b6617582a3a27381732173807387a182a196718621762132a0984086b996b884a798b6617582a3a27381732173a073807387a182a196717051973150318621762132a0)) = box27686_31_gram2933_run32 := by decide +kernel

private def box27686_31_gram2933_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2933_run32.bind (run row27686Orientation.signs 27 0xa673a653a382638276328261862186b963b996b8b39898b6617582a3a2739671637182618621762132a0984086b996b884a798b66175))).map Grid.toRows)
private def box27686_31_gram2933_run64 : Option (Grid 12) := box27686_31_gram2933_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2933_run64_eq : (box27686_31_gram2933_run32.bind (run row27686Orientation.signs 27 0xa673a653a382638276328261862186b963b996b8b39898b6617582a3a2739671637182618621762132a0984086b996b884a798b66175)) = box27686_31_gram2933_run64 := by decide +kernel

private theorem box27686_31_gram2933_run : box27686_31_gram2932_left.bind (run row27686Orientation.signs 91 0xa673a653a382638276328261862186b963b996b8b39898b6617582a3a2739671637182618621762132a0984086b996b884a798b6617582a3a27381732173807387a182a196718621762132a0984086b996b884a798b6617582a3a27381732173a073807387a182a196717051973150318621762132a098406175a273827381732173a073807397539543914390439571537170514031762132a084a743a7617587a3a273a0735073975387a175a154a182a1a471a371) = box27686_31_gram2933_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0xa673a653a382638276328261862186b963b996b8b39898b6617582a3a2739671637182618621762132a0984086b996b884a798b6617582a3a27381732173807387a182a196718621762132a0984086b996b884a798b6617582a3a27381732173a073807387a182a196717051973150318621762132a098406175a273827381732173a073807397539543914390439571537170514031762132a084a743a7617587a3a273a0735073975387a175a154a182a1a471a371 box27686_31_gram2933_run0_eq (run_from_eq row27686Orientation.signs 32 27 0xa673a653a382638276328261862186b963b996b8b39898b6617582a3a2739671637182618621762132a0984086b996b884a798b6617582a3a27381732173807387a182a196718621762132a0984086b996b884a798b6617582a3a27381732173a073807387a182a196717051973150318621762132a0 box27686_31_gram2933_run32_eq (box27686_31_gram2933_run64_eq))

def box27686_31_gram2933 : Tree 12 := .close 91 0xa673a653a382638276328261862186b963b996b8b39898b6617582a3a2739671637182618621762132a0984086b996b884a798b6617582a3a27381732173807387a182a196718621762132a0984086b996b884a798b6617582a3a27381732173a073807387a182a196717051973150318621762132a098406175a273827381732173a073807397539543914390439571537170514031762132a084a743a7617587a3a273a0735073975387a175a154a182a1a471a371
private theorem box27686_31_gram2933_checked : box27686_31_gram2933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2932_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2933_run (by decide +kernel)

private def box27686_31_gram2934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2932_right.bind (run row27686Orientation.signs 8 0x32a06175a273217387a1403132a0a371))).map Grid.toRows)
private def box27686_31_gram2934_run0 : Option (Grid 12) := box27686_31_gram2934_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2934_run0_eq : (box27686_31_gram2932_right.bind (run row27686Orientation.signs 8 0x32a06175a273217387a1403132a0a371)) = box27686_31_gram2934_run0 := by decide +kernel

private theorem box27686_31_gram2934_run : box27686_31_gram2932_right.bind (run row27686Orientation.signs 8 0x32a06175a273217387a1403132a0a371) = box27686_31_gram2934_run0 :=
  box27686_31_gram2934_run0_eq

private def box27686_31_gram2934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2934_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2934_left : Option (Grid 12) := box27686_31_gram2934_leftRows.map Grid.ofRows
private theorem box27686_31_gram2934_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2934_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2934_left := by decide +kernel

private def box27686_31_gram2934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2934_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2934_right : Option (Grid 12) := box27686_31_gram2934_rightRows.map Grid.ofRows
private theorem box27686_31_gram2934_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2934_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2934_right := by decide +kernel

private def box27686_31_gram2935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2934_left.bind (run row27686Orientation.signs 23 0x96b898b6987387a19671867197317621984084a781a7617587a380a32173a073914375a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2935_run0 : Option (Grid 12) := box27686_31_gram2935_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2935_run0_eq : (box27686_31_gram2934_left.bind (run row27686Orientation.signs 23 0x96b898b6987387a19671867197317621984084a781a7617587a380a32173a073914375a1a471a371437170317621)) = box27686_31_gram2935_run0 := by decide +kernel

private theorem box27686_31_gram2935_run : box27686_31_gram2934_left.bind (run row27686Orientation.signs 23 0x96b898b6987387a19671867197317621984084a781a7617587a380a32173a073914375a1a471a371437170317621) = box27686_31_gram2935_run0 :=
  box27686_31_gram2935_run0_eq

def box27686_31_gram2935 : Tree 12 := .close 23 0x96b898b6987387a19671867197317621984084a781a7617587a380a32173a073914375a1a471a371437170317621
private theorem box27686_31_gram2935_checked : box27686_31_gram2935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2934_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2935_run (by decide +kernel)

private def box27686_31_gram2936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2934_right.bind (run row27686Orientation.signs 32 0x862186b996b821a798b6617582a3a27382738173217387a182a1967186719731762198a032a0a94081a7617587a380a3a2732173a07391439043a07275a1a471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2936_run0 : Option (Grid 12) := box27686_31_gram2936_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2936_run0_eq : (box27686_31_gram2934_right.bind (run row27686Orientation.signs 32 0x862186b996b821a798b6617582a3a27382738173217387a182a1967186719731762198a032a0a94081a7617587a380a3a2732173a07391439043a07275a1a471a371437170317621)) = box27686_31_gram2936_run0 := by decide +kernel

private def box27686_31_gram2936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2936_run0.bind (run row27686Orientation.signs 4 0x862186b996b821a7))).map Grid.toRows)
private def box27686_31_gram2936_run32 : Option (Grid 12) := box27686_31_gram2936_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2936_run32_eq : (box27686_31_gram2936_run0.bind (run row27686Orientation.signs 4 0x862186b996b821a7)) = box27686_31_gram2936_run32 := by decide +kernel

private theorem box27686_31_gram2936_run : box27686_31_gram2934_right.bind (run row27686Orientation.signs 36 0x862186b996b821a798b6617582a3a27382738173217387a182a1967186719731762198a032a0a94081a7617587a380a3a2732173a07391439043a07275a1a471a371437170317621) = box27686_31_gram2936_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x862186b996b821a798b6617582a3a27382738173217387a182a1967186719731762198a032a0a94081a7617587a380a3a2732173a07391439043a07275a1a471a371437170317621 box27686_31_gram2936_run0_eq (box27686_31_gram2936_run32_eq)

def box27686_31_gram2936 : Tree 12 := .close 36 0x862186b996b821a798b6617582a3a27382738173217387a182a1967186719731762198a032a0a94081a7617587a380a3a2732173a07391439043a07275a1a471a371437170317621
private theorem box27686_31_gram2936_checked : box27686_31_gram2936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2934_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2936_run (by decide +kernel)

def box27686_31_gram2934 : Tree 12 := .split 8 0x32a06175a273217387a1403132a0a371 1 7 (-46737551794285) box27686_31_gram2935 box27686_31_gram2936
private theorem box27686_31_gram2934_checked : box27686_31_gram2934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2932_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2934_run box27686_31_gram2934_left_eq box27686_31_gram2934_right_eq box27686_31_gram2935_checked box27686_31_gram2936_checked

def box27686_31_gram2932 : Tree 12 := .split 24 0x762161752173762132a0a273217332a0a27332a0a273954132a061a5a273a073a65376539143a072a371537143717031 1 10 (136869301531349) box27686_31_gram2933 box27686_31_gram2934
private theorem box27686_31_gram2932_checked : box27686_31_gram2932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2931_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2932_run box27686_31_gram2932_left_eq box27686_31_gram2932_right_eq box27686_31_gram2933_checked box27686_31_gram2934_checked

private def box27686_31_gram2937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2931_right.bind (run row27686Orientation.signs 26 0x2173762132a06175a2732173762132a0a2732173a07370515031403132a061a5a273a0735073a6537653a072a371537143717031))).map Grid.toRows)
private def box27686_31_gram2937_run0 : Option (Grid 12) := box27686_31_gram2937_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2937_run0_eq : (box27686_31_gram2931_right.bind (run row27686Orientation.signs 26 0x2173762132a06175a2732173762132a0a2732173a07370515031403132a061a5a273a0735073a6537653a072a371537143717031)) = box27686_31_gram2937_run0 := by decide +kernel

private theorem box27686_31_gram2937_run : box27686_31_gram2931_right.bind (run row27686Orientation.signs 26 0x2173762132a06175a2732173762132a0a2732173a07370515031403132a061a5a273a0735073a6537653a072a371537143717031) = box27686_31_gram2937_run0 :=
  box27686_31_gram2937_run0_eq

private def box27686_31_gram2937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2937_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2937_left : Option (Grid 12) := box27686_31_gram2937_leftRows.map Grid.ofRows
private theorem box27686_31_gram2937_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2937_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2937_left := by decide +kernel

private def box27686_31_gram2937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2937_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2937_right : Option (Grid 12) := box27686_31_gram2937_rightRows.map Grid.ofRows
private theorem box27686_31_gram2937_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2937_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2937_right := by decide +kernel

private def box27686_31_gram2938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2937_left.bind (run row27686Orientation.signs 32 0x8176617587a381a371a38173a38287327632826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b66175a2738273817321738073975387a1967170519541973150318621762132a098406175a273827381732173a073807397539543914363715371705195414031762132a084a743a7617587a3a273a073507387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2938_run0 : Option (Grid 12) := box27686_31_gram2938_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2938_run0_eq : (box27686_31_gram2937_left.bind (run row27686Orientation.signs 32 0x8176617587a381a371a38173a38287327632826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b66175a2738273817321738073975387a1967170519541973150318621762132a098406175a273827381732173a073807397539543914363715371705195414031762132a084a743a7617587a3a273a073507387a175a154a182a1a471a371)) = box27686_31_gram2938_run0 := by decide +kernel

private def box27686_31_gram2938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2938_run0.bind (run row27686Orientation.signs 32 0x8176617587a381a371a38173a38287327632826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b66175a2738273817321738073975387a19671705195419731503186217621))).map Grid.toRows)
private def box27686_31_gram2938_run32 : Option (Grid 12) := box27686_31_gram2938_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2938_run32_eq : (box27686_31_gram2938_run0.bind (run row27686Orientation.signs 32 0x8176617587a381a371a38173a38287327632826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b66175a2738273817321738073975387a19671705195419731503186217621)) = box27686_31_gram2938_run32 := by decide +kernel

private def box27686_31_gram2938_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2938_run32.bind (run row27686Orientation.signs 8 0x8176617587a381a371a38173a3828732))).map Grid.toRows)
private def box27686_31_gram2938_run64 : Option (Grid 12) := box27686_31_gram2938_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2938_run64_eq : (box27686_31_gram2938_run32.bind (run row27686Orientation.signs 8 0x8176617587a381a371a38173a3828732)) = box27686_31_gram2938_run64 := by decide +kernel

private theorem box27686_31_gram2938_run : box27686_31_gram2937_left.bind (run row27686Orientation.signs 72 0x8176617587a381a371a38173a38287327632826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b66175a2738273817321738073975387a1967170519541973150318621762132a098406175a273827381732173a073807397539543914363715371705195414031762132a084a743a7617587a3a273a073507387a175a154a182a1a471a371) = box27686_31_gram2938_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x8176617587a381a371a38173a38287327632826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b66175a2738273817321738073975387a1967170519541973150318621762132a098406175a273827381732173a073807397539543914363715371705195414031762132a084a743a7617587a3a273a073507387a175a154a182a1a471a371 box27686_31_gram2938_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x8176617587a381a371a38173a38287327632826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b66175a2738273817321738073975387a19671705195419731503186217621 box27686_31_gram2938_run32_eq (box27686_31_gram2938_run64_eq))

def box27686_31_gram2938 : Tree 12 := .close 72 0x8176617587a381a371a38173a38287327632826186b963b996b8b39898b6617596718621762132a0984086b996b884a798b66175a2738273817321738073975387a1967170519541973150318621762132a098406175a273827381732173a073807397539543914363715371705195414031762132a084a743a7617587a3a273a073507387a175a154a182a1a471a371
private theorem box27686_31_gram2938_checked : box27686_31_gram2938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2937_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2938_run (by decide +kernel)

private def box27686_31_gram2939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2937_right.bind (run row27686Orientation.signs 13 0x32a021a76175a273217350735371705132a0a273a07375a1a371))).map Grid.toRows)
private def box27686_31_gram2939_run0 : Option (Grid 12) := box27686_31_gram2939_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2939_run0_eq : (box27686_31_gram2937_right.bind (run row27686Orientation.signs 13 0x32a021a76175a273217350735371705132a0a273a07375a1a371)) = box27686_31_gram2939_run0 := by decide +kernel

private theorem box27686_31_gram2939_run : box27686_31_gram2937_right.bind (run row27686Orientation.signs 13 0x32a021a76175a273217350735371705132a0a273a07375a1a371) = box27686_31_gram2939_run0 :=
  box27686_31_gram2939_run0_eq

private def box27686_31_gram2939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2939_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2939_left : Option (Grid 12) := box27686_31_gram2939_leftRows.map Grid.ofRows
private theorem box27686_31_gram2939_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2939_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2939_left := by decide +kernel

private def box27686_31_gram2939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2939_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2939_right : Option (Grid 12) := box27686_31_gram2939_rightRows.map Grid.ofRows
private theorem box27686_31_gram2939_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2939_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2939_right := by decide +kernel

private def box27686_31_gram2940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2939_left.bind (run row27686Orientation.signs 20 0x96b898b698439671867184719731984084a781a7617587a380a39143904375a1a471a37143717621))).map Grid.toRows)
private def box27686_31_gram2940_run0 : Option (Grid 12) := box27686_31_gram2940_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2940_run0_eq : (box27686_31_gram2939_left.bind (run row27686Orientation.signs 20 0x96b898b698439671867184719731984084a781a7617587a380a39143904375a1a471a37143717621)) = box27686_31_gram2940_run0 := by decide +kernel

private theorem box27686_31_gram2940_run : box27686_31_gram2939_left.bind (run row27686Orientation.signs 20 0x96b898b698439671867184719731984084a781a7617587a380a39143904375a1a471a37143717621) = box27686_31_gram2940_run0 :=
  box27686_31_gram2940_run0_eq

def box27686_31_gram2940 : Tree 12 := .close 20 0x96b898b698439671867184719731984084a781a7617587a380a39143904375a1a471a37143717621
private theorem box27686_31_gram2940_checked : box27686_31_gram2940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2939_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2940_run (by decide +kernel)

private def box27686_31_gram2941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2939_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637197318621762198a082a0a94082a781a721a7617587a380a3a2732173a073807391439043a07287a175a1a471a3714371705170317621))).map Grid.toRows)
private def box27686_31_gram2941_run0 : Option (Grid 12) := box27686_31_gram2941_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2941_run0_eq : (box27686_31_gram2939_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637197318621762198a082a0a94082a781a721a7617587a380a3a2732173a073807391439043a07287a175a1a471a3714371705170317621)) = box27686_31_gram2941_run0 := by decide +kernel

private def box27686_31_gram2941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2941_run0.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_31_gram2941_run32 : Option (Grid 12) := box27686_31_gram2941_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2941_run32_eq : (box27686_31_gram2941_run0.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_31_gram2941_run32 := by decide +kernel

private theorem box27686_31_gram2941_run : box27686_31_gram2939_right.bind (run row27686Orientation.signs 33 0x63b996b8b39898b69671637197318621762198a082a0a94082a781a721a7617587a380a3a2732173a073807391439043a07287a175a1a471a3714371705170317621) = box27686_31_gram2941_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b69671637197318621762198a082a0a94082a781a721a7617587a380a3a2732173a073807391439043a07287a175a1a471a3714371705170317621 box27686_31_gram2941_run0_eq (box27686_31_gram2941_run32_eq)

def box27686_31_gram2941 : Tree 12 := .close 33 0x63b996b8b39898b69671637197318621762198a082a0a94082a781a721a7617587a380a3a2732173a073807391439043a07287a175a1a471a3714371705170317621
private theorem box27686_31_gram2941_checked : box27686_31_gram2941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2939_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2941_run (by decide +kernel)

def box27686_31_gram2939 : Tree 12 := .split 13 0x32a021a76175a273217350735371705132a0a273a07375a1a371 1 7 (-46737551794285) box27686_31_gram2940 box27686_31_gram2941
private theorem box27686_31_gram2939_checked : box27686_31_gram2939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2937_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2939_run box27686_31_gram2939_left_eq box27686_31_gram2939_right_eq box27686_31_gram2940_checked box27686_31_gram2941_checked

def box27686_31_gram2937 : Tree 12 := .split 26 0x2173762132a06175a2732173762132a0a2732173a07370515031403132a061a5a273a0735073a6537653a072a371537143717031 1 10 (136869301531349) box27686_31_gram2938 box27686_31_gram2939
private theorem box27686_31_gram2937_checked : box27686_31_gram2937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2931_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2937_run box27686_31_gram2937_left_eq box27686_31_gram2937_right_eq box27686_31_gram2938_checked box27686_31_gram2939_checked

def box27686_31_gram2931 : Tree 12 := .split 7 0x635252736372327075a153717031 3 7 (63243988010995) box27686_31_gram2932 box27686_31_gram2937
private theorem box27686_31_gram2931_checked : box27686_31_gram2931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2930_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2931_run box27686_31_gram2931_left_eq box27686_31_gram2931_right_eq box27686_31_gram2932_checked box27686_31_gram2937_checked

private def box27686_31_gram2942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2930_right.bind (run row27686Orientation.signs 19 0x61a5a6537653635232a063203210a27352732173a073a072607275a1a3715371437170312130))).map Grid.toRows)
private def box27686_31_gram2942_run0 : Option (Grid 12) := box27686_31_gram2942_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2942_run0_eq : (box27686_31_gram2930_right.bind (run row27686Orientation.signs 19 0x61a5a6537653635232a063203210a27352732173a073a072607275a1a3715371437170312130)) = box27686_31_gram2942_run0 := by decide +kernel

private theorem box27686_31_gram2942_run : box27686_31_gram2930_right.bind (run row27686Orientation.signs 19 0x61a5a6537653635232a063203210a27352732173a073a072607275a1a3715371437170312130) = box27686_31_gram2942_run0 :=
  box27686_31_gram2942_run0_eq

private def box27686_31_gram2942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2942_run0 0 0 3 7 (63243988010995) false).map Grid.toRows)
private def box27686_31_gram2942_left : Option (Grid 12) := box27686_31_gram2942_leftRows.map Grid.ofRows
private theorem box27686_31_gram2942_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2942_run0 0 0 3 7 (63243988010995) false = box27686_31_gram2942_left := by decide +kernel

private def box27686_31_gram2942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2942_run0 0 0 3 7 (63243988010995) true).map Grid.toRows)
private def box27686_31_gram2942_right : Option (Grid 12) := box27686_31_gram2942_rightRows.map Grid.ofRows
private theorem box27686_31_gram2942_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2942_run0 0 0 3 7 (63243988010995) true = box27686_31_gram2942_right := by decide +kernel

private def box27686_31_gram2943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2942_left.bind (run row27686Orientation.signs 6 0x403132a043a7a273a0727031))).map Grid.toRows)
private def box27686_31_gram2943_run0 : Option (Grid 12) := box27686_31_gram2943_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2943_run0_eq : (box27686_31_gram2942_left.bind (run row27686Orientation.signs 6 0x403132a043a7a273a0727031)) = box27686_31_gram2943_run0 := by decide +kernel

private theorem box27686_31_gram2943_run : box27686_31_gram2942_left.bind (run row27686Orientation.signs 6 0x403132a043a7a273a0727031) = box27686_31_gram2943_run0 :=
  box27686_31_gram2943_run0_eq

private def box27686_31_gram2943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2943_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2943_left : Option (Grid 12) := box27686_31_gram2943_leftRows.map Grid.ofRows
private theorem box27686_31_gram2943_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2943_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2943_left := by decide +kernel

private def box27686_31_gram2943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2943_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2943_right : Option (Grid 12) := box27686_31_gram2943_rightRows.map Grid.ofRows
private theorem box27686_31_gram2943_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2943_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2943_right := by decide +kernel

private def box27686_31_gram2944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2943_left.bind (run row27686Orientation.signs 32 0x6175b384217387a132a084a7a273817387a1762132a0a27382738173217387a1a051503132a0a27381739541534132a0b17587a3b783a073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2944_run0 : Option (Grid 12) := box27686_31_gram2944_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2944_run0_eq : (box27686_31_gram2943_left.bind (run row27686Orientation.signs 32 0x6175b384217387a132a084a7a273817387a1762132a0a27382738173217387a1a051503132a0a27381739541534132a0b17587a3b783a073507387a175a154a1a471a371)) = box27686_31_gram2944_run0 := by decide +kernel

private def box27686_31_gram2944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2944_run0.bind (run row27686Orientation.signs 2 0x6175b384))).map Grid.toRows)
private def box27686_31_gram2944_run32 : Option (Grid 12) := box27686_31_gram2944_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2944_run32_eq : (box27686_31_gram2944_run0.bind (run row27686Orientation.signs 2 0x6175b384)) = box27686_31_gram2944_run32 := by decide +kernel

private theorem box27686_31_gram2944_run : box27686_31_gram2943_left.bind (run row27686Orientation.signs 34 0x6175b384217387a132a084a7a273817387a1762132a0a27382738173217387a1a051503132a0a27381739541534132a0b17587a3b783a073507387a175a154a1a471a371) = box27686_31_gram2944_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x6175b384217387a132a084a7a273817387a1762132a0a27382738173217387a1a051503132a0a27381739541534132a0b17587a3b783a073507387a175a154a1a471a371 box27686_31_gram2944_run0_eq (box27686_31_gram2944_run32_eq)

private def box27686_31_gram2944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2944_run32 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2944_left : Option (Grid 12) := box27686_31_gram2944_leftRows.map Grid.ofRows
private theorem box27686_31_gram2944_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2944_run32 0 0 1 7 (-35863253350089) false = box27686_31_gram2944_left := by decide +kernel

private def box27686_31_gram2944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2944_run32 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2944_right : Option (Grid 12) := box27686_31_gram2944_rightRows.map Grid.ofRows
private theorem box27686_31_gram2944_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2944_run32 0 0 1 7 (-35863253350089) true = box27686_31_gram2944_right := by decide +kernel

private def box27686_31_gram2945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2944_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a27381732173a073914375a1a371437170317621))).map Grid.toRows)
private def box27686_31_gram2945_run0 : Option (Grid 12) := box27686_31_gram2945_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2945_run0_eq : (box27686_31_gram2944_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a27381732173a073914375a1a371437170317621)) = box27686_31_gram2945_run0 := by decide +kernel

private theorem box27686_31_gram2945_run : box27686_31_gram2944_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a27381732173a073914375a1a371437170317621) = box27686_31_gram2945_run0 :=
  box27686_31_gram2945_run0_eq

def box27686_31_gram2945 : Tree 12 := .close 26 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a27381732173a073914375a1a371437170317621
private theorem box27686_31_gram2945_checked : box27686_31_gram2945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2944_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2945_run (by decide +kernel)

private def box27686_31_gram2946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2944_right.bind (run row27686Orientation.signs 32 0xb265b593b2838273527382a1b571b37153719541534132a0b1766175b794b384b18487a3b193a2732173a073975395439143a07275a184a1b781a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_31_gram2946_run0 : Option (Grid 12) := box27686_31_gram2946_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2946_run0_eq : (box27686_31_gram2944_right.bind (run row27686Orientation.signs 32 0xb265b593b2838273527382a1b571b37153719541534132a0b1766175b794b384b18487a3b193a2732173a073975395439143a07275a184a1b781a4715471a3715371437170317621)) = box27686_31_gram2946_run0 := by decide +kernel

private def box27686_31_gram2946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2946_run0.bind (run row27686Orientation.signs 4 0xb265b593b2838273))).map Grid.toRows)
private def box27686_31_gram2946_run32 : Option (Grid 12) := box27686_31_gram2946_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2946_run32_eq : (box27686_31_gram2946_run0.bind (run row27686Orientation.signs 4 0xb265b593b2838273)) = box27686_31_gram2946_run32 := by decide +kernel

private theorem box27686_31_gram2946_run : box27686_31_gram2944_right.bind (run row27686Orientation.signs 36 0xb265b593b2838273527382a1b571b37153719541534132a0b1766175b794b384b18487a3b193a2732173a073975395439143a07275a184a1b781a4715471a3715371437170317621) = box27686_31_gram2946_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb265b593b2838273527382a1b571b37153719541534132a0b1766175b794b384b18487a3b193a2732173a073975395439143a07275a184a1b781a4715471a3715371437170317621 box27686_31_gram2946_run0_eq (box27686_31_gram2946_run32_eq)

def box27686_31_gram2946 : Tree 12 := .close 36 0xb265b593b2838273527382a1b571b37153719541534132a0b1766175b794b384b18487a3b193a2732173a073975395439143a07275a184a1b781a4715471a3715371437170317621
private theorem box27686_31_gram2946_checked : box27686_31_gram2946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2944_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2946_run (by decide +kernel)

def box27686_31_gram2944 : Tree 12 := .split 34 0x6175b384217387a132a084a7a273817387a1762132a0a27382738173217387a1a051503132a0a27381739541534132a0b17587a3b783a073507387a175a154a1a471a371 1 7 (-35863253350089) box27686_31_gram2945 box27686_31_gram2946
private theorem box27686_31_gram2944_checked : box27686_31_gram2944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2943_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2944_run box27686_31_gram2944_left_eq box27686_31_gram2944_right_eq box27686_31_gram2945_checked box27686_31_gram2946_checked

private def box27686_31_gram2947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2943_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b176b781b1756175b184b493b781b57184a7b184b19382735273817387a1b781762184a7b384b18487a3b1938173a37287a132a084a76175b38487a3a2738173a37287a1762132a084a7b79487a3a273817321739753a37287a132a087a3a27381739143a372a0519541503132a043a787a3a2739143a372534132a0a273a073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2947_run0 : Option (Grid 12) := box27686_31_gram2947_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2947_run0_eq : (box27686_31_gram2943_right.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b176b781b1756175b184b493b781b57184a7b184b19382735273817387a1b781762184a7b384b18487a3b1938173a37287a132a084a76175b38487a3a2738173a37287a1762132a084a7b79487a3a273817321739753a37287a132a087a3a27381739143a372a0519541503132a043a787a3a2739143a372534132a0a273a073507387a175a154a1a471a371)) = box27686_31_gram2947_run0 := by decide +kernel

private def box27686_31_gram2947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2947_run0.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b176b781b1756175b184b493b781b57184a7b184b19382735273817387a1b781762184a7b384b18487a3b1938173a37287a132a084a76175b38487a3a2738173a37287a1762132a084a7b794))).map Grid.toRows)
private def box27686_31_gram2947_run32 : Option (Grid 12) := box27686_31_gram2947_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2947_run32_eq : (box27686_31_gram2947_run0.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b371b176b781b1756175b184b493b781b57184a7b184b19382735273817387a1b781762184a7b384b18487a3b1938173a37287a132a084a76175b38487a3a2738173a37287a1762132a084a7b794)) = box27686_31_gram2947_run32 := by decide +kernel

private def box27686_31_gram2947_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2947_run32.bind (run row27686Orientation.signs 12 0x21b6b265b593b193b283b371b176b781b1756175b184b493))).map Grid.toRows)
private def box27686_31_gram2947_run64 : Option (Grid 12) := box27686_31_gram2947_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2947_run64_eq : (box27686_31_gram2947_run32.bind (run row27686Orientation.signs 12 0x21b6b265b593b193b283b371b176b781b1756175b184b493)) = box27686_31_gram2947_run64 := by decide +kernel

private theorem box27686_31_gram2947_run : box27686_31_gram2943_right.bind (run row27686Orientation.signs 76 0x21b6b265b593b193b283b371b176b781b1756175b184b493b781b57184a7b184b19382735273817387a1b781762184a7b384b18487a3b1938173a37287a132a084a76175b38487a3a2738173a37287a1762132a084a7b79487a3a273817321739753a37287a132a087a3a27381739143a372a0519541503132a043a787a3a2739143a372534132a0a273a073507387a175a154a1a471a371) = box27686_31_gram2947_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x21b6b265b593b193b283b371b176b781b1756175b184b493b781b57184a7b184b19382735273817387a1b781762184a7b384b18487a3b1938173a37287a132a084a76175b38487a3a2738173a37287a1762132a084a7b79487a3a273817321739753a37287a132a087a3a27381739143a372a0519541503132a043a787a3a2739143a372534132a0a273a073507387a175a154a1a471a371 box27686_31_gram2947_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x21b6b265b593b193b283b371b176b781b1756175b184b493b781b57184a7b184b19382735273817387a1b781762184a7b384b18487a3b1938173a37287a132a084a76175b38487a3a2738173a37287a1762132a084a7b794 box27686_31_gram2947_run32_eq (box27686_31_gram2947_run64_eq))

def box27686_31_gram2947 : Tree 12 := .close 76 0x21b6b265b593b193b283b371b176b781b1756175b184b493b781b57184a7b184b19382735273817387a1b781762184a7b384b18487a3b1938173a37287a132a084a76175b38487a3a2738173a37287a1762132a084a7b79487a3a273817321739753a37287a132a087a3a27381739143a372a0519541503132a043a787a3a2739143a372534132a0a273a073507387a175a154a1a471a371
private theorem box27686_31_gram2947_checked : box27686_31_gram2947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2943_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2947_run (by decide +kernel)

def box27686_31_gram2943 : Tree 12 := .split 6 0x403132a043a7a273a0727031 1 10 (136869301531349) box27686_31_gram2944 box27686_31_gram2947
private theorem box27686_31_gram2943_checked : box27686_31_gram2943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2942_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2943_run box27686_31_gram2943_left_eq box27686_31_gram2943_right_eq box27686_31_gram2944_checked box27686_31_gram2947_checked

private def box27686_31_gram2948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2942_right.bind (run row27686Orientation.signs 22 0x762132a0617587a3a273a372762132a0a2732173a073a372b794973132a043a7a273a0739143a072a3717031))).map Grid.toRows)
private def box27686_31_gram2948_run0 : Option (Grid 12) := box27686_31_gram2948_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2948_run0_eq : (box27686_31_gram2942_right.bind (run row27686Orientation.signs 22 0x762132a0617587a3a273a372762132a0a2732173a073a372b794973132a043a7a273a0739143a072a3717031)) = box27686_31_gram2948_run0 := by decide +kernel

private theorem box27686_31_gram2948_run : box27686_31_gram2942_right.bind (run row27686Orientation.signs 22 0x762132a0617587a3a273a372762132a0a2732173a073a372b794973132a043a7a273a0739143a072a3717031) = box27686_31_gram2948_run0 :=
  box27686_31_gram2948_run0_eq

private def box27686_31_gram2948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2948_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2948_left : Option (Grid 12) := box27686_31_gram2948_leftRows.map Grid.ofRows
private theorem box27686_31_gram2948_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2948_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2948_left := by decide +kernel

private def box27686_31_gram2948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2948_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2948_right : Option (Grid 12) := box27686_31_gram2948_rightRows.map Grid.ofRows
private theorem box27686_31_gram2948_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2948_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2948_right := by decide +kernel

private def box27686_31_gram2949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2948_left.bind (run row27686Orientation.signs 21 0x6175b384b184217332a084a721a787a182a1b175a27382738173b781954187a387a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2949_run0 : Option (Grid 12) := box27686_31_gram2949_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2949_run0_eq : (box27686_31_gram2948_left.bind (run row27686Orientation.signs 21 0x6175b384b184217332a084a721a787a182a1b175a27382738173b781954187a387a175a154a1a471a371)) = box27686_31_gram2949_run0 := by decide +kernel

private theorem box27686_31_gram2949_run : box27686_31_gram2948_left.bind (run row27686Orientation.signs 21 0x6175b384b184217332a084a721a787a182a1b175a27382738173b781954187a387a175a154a1a471a371) = box27686_31_gram2949_run0 :=
  box27686_31_gram2949_run0_eq

private def box27686_31_gram2949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2949_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2949_left : Option (Grid 12) := box27686_31_gram2949_leftRows.map Grid.ofRows
private theorem box27686_31_gram2949_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2949_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2949_left := by decide +kernel

private def box27686_31_gram2949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2949_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2949_right : Option (Grid 12) := box27686_31_gram2949_rightRows.map Grid.ofRows
private theorem box27686_31_gram2949_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2949_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2949_right := by decide +kernel

private def box27686_31_gram2950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2949_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b376b384b78196716371973186217621984084a721a7617587a382a380a3b193a27381732173a073807397539543914375a1a3715371437170317621))).map Grid.toRows)
private def box27686_31_gram2950_run0 : Option (Grid 12) := box27686_31_gram2950_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2950_run0_eq : (box27686_31_gram2949_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b376b384b78196716371973186217621984084a721a7617587a382a380a3b193a27381732173a073807397539543914375a1a3715371437170317621)) = box27686_31_gram2950_run0 := by decide +kernel

private def box27686_31_gram2950_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2950_run0.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_31_gram2950_run32 : Option (Grid 12) := box27686_31_gram2950_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2950_run32_eq : (box27686_31_gram2950_run0.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_31_gram2950_run32 := by decide +kernel

private theorem box27686_31_gram2950_run : box27686_31_gram2949_left.bind (run row27686Orientation.signs 33 0x63b996b898b6b376b384b78196716371973186217621984084a721a7617587a382a380a3b193a27381732173a073807397539543914375a1a3715371437170317621) = box27686_31_gram2950_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x63b996b898b6b376b384b78196716371973186217621984084a721a7617587a382a380a3b193a27381732173a073807397539543914375a1a3715371437170317621 box27686_31_gram2950_run0_eq (box27686_31_gram2950_run32_eq)

def box27686_31_gram2950 : Tree 12 := .close 33 0x63b996b898b6b376b384b78196716371973186217621984084a721a7617587a382a380a3b193a27381732173a073807397539543914375a1a3715371437170317621
private theorem box27686_31_gram2950_checked : box27686_31_gram2950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2949_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2950_run (by decide +kernel)

private def box27686_31_gram2951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2949_right.bind (run row27686Orientation.signs 32 0xb265b593b283827352739543b571b37153719541534132a043a782a732a7b1766175b794b384b18487a3b193a273a073975395439143a07287a175a184a1b781a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_31_gram2951_run0 : Option (Grid 12) := box27686_31_gram2951_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2951_run0_eq : (box27686_31_gram2949_right.bind (run row27686Orientation.signs 32 0xb265b593b283827352739543b571b37153719541534132a043a782a732a7b1766175b794b384b18487a3b193a273a073975395439143a07287a175a184a1b781a4715471a3715371437170317621)) = box27686_31_gram2951_run0 := by decide +kernel

private def box27686_31_gram2951_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2951_run0.bind (run row27686Orientation.signs 7 0xb265b593b283827352739543b571))).map Grid.toRows)
private def box27686_31_gram2951_run32 : Option (Grid 12) := box27686_31_gram2951_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2951_run32_eq : (box27686_31_gram2951_run0.bind (run row27686Orientation.signs 7 0xb265b593b283827352739543b571)) = box27686_31_gram2951_run32 := by decide +kernel

private theorem box27686_31_gram2951_run : box27686_31_gram2949_right.bind (run row27686Orientation.signs 39 0xb265b593b283827352739543b571b37153719541534132a043a782a732a7b1766175b794b384b18487a3b193a273a073975395439143a07287a175a184a1b781a4715471a3715371437170317621) = box27686_31_gram2951_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb265b593b283827352739543b571b37153719541534132a043a782a732a7b1766175b794b384b18487a3b193a273a073975395439143a07287a175a184a1b781a4715471a3715371437170317621 box27686_31_gram2951_run0_eq (box27686_31_gram2951_run32_eq)

def box27686_31_gram2951 : Tree 12 := .close 39 0xb265b593b283827352739543b571b37153719541534132a043a782a732a7b1766175b794b384b18487a3b193a273a073975395439143a07287a175a184a1b781a4715471a3715371437170317621
private theorem box27686_31_gram2951_checked : box27686_31_gram2951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2949_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2951_run (by decide +kernel)

def box27686_31_gram2949 : Tree 12 := .split 21 0x6175b384b184217332a084a721a787a182a1b175a27382738173b781954187a387a175a154a1a471a371 1 7 (-35863253350089) box27686_31_gram2950 box27686_31_gram2951
private theorem box27686_31_gram2949_checked : box27686_31_gram2949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2948_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2949_run box27686_31_gram2949_left_eq box27686_31_gram2949_right_eq box27686_31_gram2950_checked box27686_31_gram2951_checked

private def box27686_31_gram2952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2948_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba869675b384975363719541a6218621762163219840213084a721a761a5617587a382a380a3a273827381739143a37287a182a14031a621762132a0213043a732a721a7617587a3a2738173a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2952_run0 : Option (Grid 12) := box27686_31_gram2952_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2952_run0_eq : (box27686_31_gram2948_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba869675b384975363719541a6218621762163219840213084a721a761a5617587a382a380a3a273827381739143a37287a182a14031a621762132a0213043a732a721a7617587a3a2738173a07387a175a154a1a471a371)) = box27686_31_gram2952_run0 := by decide +kernel

private def box27686_31_gram2952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2952_run0.bind (run row27686Orientation.signs 16 0x63b996b898b6b3a6ba869675b384975363719541a62186217621632198402130))).map Grid.toRows)
private def box27686_31_gram2952_run32 : Option (Grid 12) := box27686_31_gram2952_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2952_run32_eq : (box27686_31_gram2952_run0.bind (run row27686Orientation.signs 16 0x63b996b898b6b3a6ba869675b384975363719541a62186217621632198402130)) = box27686_31_gram2952_run32 := by decide +kernel

private theorem box27686_31_gram2952_run : box27686_31_gram2948_right.bind (run row27686Orientation.signs 48 0x63b996b898b6b3a6ba869675b384975363719541a6218621762163219840213084a721a761a5617587a382a380a3a273827381739143a37287a182a14031a621762132a0213043a732a721a7617587a3a2738173a07387a175a154a1a471a371) = box27686_31_gram2952_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b996b898b6b3a6ba869675b384975363719541a6218621762163219840213084a721a761a5617587a382a380a3a273827381739143a37287a182a14031a621762132a0213043a732a721a7617587a3a2738173a07387a175a154a1a471a371 box27686_31_gram2952_run0_eq (box27686_31_gram2952_run32_eq)

def box27686_31_gram2952 : Tree 12 := .close 48 0x63b996b898b6b3a6ba869675b384975363719541a6218621762163219840213084a721a761a5617587a382a380a3a273827381739143a37287a182a14031a621762132a0213043a732a721a7617587a3a2738173a07387a175a154a1a471a371
private theorem box27686_31_gram2952_checked : box27686_31_gram2952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2948_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2952_run (by decide +kernel)

def box27686_31_gram2948 : Tree 12 := .split 22 0x762132a0617587a3a273a372762132a0a2732173a073a372b794973132a043a7a273a0739143a072a3717031 1 10 (136869301531349) box27686_31_gram2949 box27686_31_gram2952
private theorem box27686_31_gram2948_checked : box27686_31_gram2948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2942_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2948_run box27686_31_gram2948_left_eq box27686_31_gram2948_right_eq box27686_31_gram2949_checked box27686_31_gram2952_checked

def box27686_31_gram2942 : Tree 12 := .split 19 0x61a5a6537653635232a063203210a27352732173a073a072607275a1a3715371437170312130 3 7 (63243988010995) box27686_31_gram2943 box27686_31_gram2948
private theorem box27686_31_gram2942_checked : box27686_31_gram2942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2930_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2942_run box27686_31_gram2942_left_eq box27686_31_gram2942_right_eq box27686_31_gram2943_checked box27686_31_gram2948_checked

def box27686_31_gram2930 : Tree 12 := .split 4 0x43a775a1a471a371 1 7 (-41300402572187) box27686_31_gram2931 box27686_31_gram2942
theorem box27686_31_gram2930_checked : box27686_31_gram2930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2912_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2930_run box27686_31_gram2930_left_eq box27686_31_gram2930_right_eq box27686_31_gram2931_checked box27686_31_gram2942_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
