module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram2452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2424_right.bind (run row27686Orientation.signs 7 0x6320321021732130607276517031))).map Grid.toRows)
private def box27686_29_gram2452_run0 : Option (Grid 12) := box27686_29_gram2452_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2452_run0_eq : (box27686_29_gram2424_right.bind (run row27686Orientation.signs 7 0x6320321021732130607276517031)) = box27686_29_gram2452_run0 := by decide +kernel

private theorem box27686_29_gram2452_run : box27686_29_gram2424_right.bind (run row27686Orientation.signs 7 0x6320321021732130607276517031) = box27686_29_gram2452_run0 :=
  box27686_29_gram2452_run0_eq

private def box27686_29_gram2452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2452_run0 0 0 3 7 (33128308897353) false).map Grid.toRows)
private def box27686_29_gram2452_left : Option (Grid 12) := box27686_29_gram2452_leftRows.map Grid.ofRows
private theorem box27686_29_gram2452_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2452_run0 0 0 3 7 (33128308897353) false = box27686_29_gram2452_left := by decide +kernel

private def box27686_29_gram2452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2452_run0 0 0 3 7 (33128308897353) true).map Grid.toRows)
private def box27686_29_gram2452_right : Option (Grid 12) := box27686_29_gram2452_rightRows.map Grid.ofRows
private theorem box27686_29_gram2452_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2452_run0 0 0 3 7 (33128308897353) true = box27686_29_gram2452_right := by decide +kernel

private def box27686_29_gram2453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2452_left.bind (run row27686Orientation.signs 32 0x61a5a653635221303210527321732130321021737632a94091402130321090a321736352b384a0314031a9402130321084a743a781a787a375a371a390a35273a173217387a1a471a37163715371a9402130321081a775a371a3a1732173a07387a1a3715371a031703140312130321043a781a787a375a371a3a173217387a1a471a37153712130321075a371a32173a371))).map Grid.toRows)
private def box27686_29_gram2453_run0 : Option (Grid 12) := box27686_29_gram2453_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2453_run0_eq : (box27686_29_gram2452_left.bind (run row27686Orientation.signs 32 0x61a5a653635221303210527321732130321021737632a94091402130321090a321736352b384a0314031a9402130321084a743a781a787a375a371a390a35273a173217387a1a471a37163715371a9402130321081a775a371a3a1732173a07387a1a3715371a031703140312130321043a781a787a375a371a3a173217387a1a471a37153712130321075a371a32173a371)) = box27686_29_gram2453_run0 := by decide +kernel

private def box27686_29_gram2453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2453_run0.bind (run row27686Orientation.signs 32 0x61a5a653635221303210527321732130321021737632a94091402130321090a321736352b384a0314031a9402130321084a743a781a787a375a371a390a35273a173217387a1a471a37163715371a9402130))).map Grid.toRows)
private def box27686_29_gram2453_run32 : Option (Grid 12) := box27686_29_gram2453_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2453_run32_eq : (box27686_29_gram2453_run0.bind (run row27686Orientation.signs 32 0x61a5a653635221303210527321732130321021737632a94091402130321090a321736352b384a0314031a9402130321084a743a781a787a375a371a390a35273a173217387a1a471a37163715371a9402130)) = box27686_29_gram2453_run32 := by decide +kernel

private def box27686_29_gram2453_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2453_run32.bind (run row27686Orientation.signs 9 0x61a5a6536352213032105273217321303210))).map Grid.toRows)
private def box27686_29_gram2453_run64 : Option (Grid 12) := box27686_29_gram2453_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2453_run64_eq : (box27686_29_gram2453_run32.bind (run row27686Orientation.signs 9 0x61a5a6536352213032105273217321303210)) = box27686_29_gram2453_run64 := by decide +kernel

private theorem box27686_29_gram2453_run : box27686_29_gram2452_left.bind (run row27686Orientation.signs 73 0x61a5a653635221303210527321732130321021737632a94091402130321090a321736352b384a0314031a9402130321084a743a781a787a375a371a390a35273a173217387a1a471a37163715371a9402130321081a775a371a3a1732173a07387a1a3715371a031703140312130321043a781a787a375a371a3a173217387a1a471a37153712130321075a371a32173a371) = box27686_29_gram2453_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x61a5a653635221303210527321732130321021737632a94091402130321090a321736352b384a0314031a9402130321084a743a781a787a375a371a390a35273a173217387a1a471a37163715371a9402130321081a775a371a3a1732173a07387a1a3715371a031703140312130321043a781a787a375a371a3a173217387a1a471a37153712130321075a371a32173a371 box27686_29_gram2453_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x61a5a653635221303210527321732130321021737632a94091402130321090a321736352b384a0314031a9402130321084a743a781a787a375a371a390a35273a173217387a1a471a37163715371a9402130 box27686_29_gram2453_run32_eq (box27686_29_gram2453_run64_eq))

private def box27686_29_gram2453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2453_run64 0 0 1 7 (-42433943878265) false).map Grid.toRows)
private def box27686_29_gram2453_left : Option (Grid 12) := box27686_29_gram2453_leftRows.map Grid.ofRows
private theorem box27686_29_gram2453_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2453_run64 0 0 1 7 (-42433943878265) false = box27686_29_gram2453_left := by decide +kernel

private def box27686_29_gram2453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2453_run64 0 0 1 7 (-42433943878265) true).map Grid.toRows)
private def box27686_29_gram2453_right : Option (Grid 12) := box27686_29_gram2453_rightRows.map Grid.ofRows
private theorem box27686_29_gram2453_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2453_run64 0 0 1 7 (-42433943878265) true = box27686_29_gram2453_right := by decide +kernel

private def box27686_29_gram2454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2453_left.bind (run row27686Orientation.signs 32 0x10a881b66175b194b162763286217621b4902130b2a881a76175b265b06590a3b083b573a2738273527382a1b78163715031762132a0ba90a9402130b06575a390a380a350a3b193b083b573a273217380739143607263526052763287a1b78153717051a03150314031762132a0a94043a781a7b794b38487a375a390a350a3b193a2735273a173a0739143a471a3715371437197317031))).map Grid.toRows)
private def box27686_29_gram2454_run0 : Option (Grid 12) := box27686_29_gram2454_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2454_run0_eq : (box27686_29_gram2453_left.bind (run row27686Orientation.signs 32 0x10a881b66175b194b162763286217621b4902130b2a881a76175b265b06590a3b083b573a2738273527382a1b78163715031762132a0ba90a9402130b06575a390a380a350a3b193b083b573a273217380739143607263526052763287a1b78153717051a03150314031762132a0a94043a781a7b794b38487a375a390a350a3b193a2735273a173a0739143a471a3715371437197317031)) = box27686_29_gram2454_run0 := by decide +kernel

private def box27686_29_gram2454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2454_run0.bind (run row27686Orientation.signs 32 0x10a881b66175b194b162763286217621b4902130b2a881a76175b265b06590a3b083b573a2738273527382a1b78163715031762132a0ba90a9402130b06575a390a380a350a3b193b083b573a27321738073914360726352))).map Grid.toRows)
private def box27686_29_gram2454_run32 : Option (Grid 12) := box27686_29_gram2454_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2454_run32_eq : (box27686_29_gram2454_run0.bind (run row27686Orientation.signs 32 0x10a881b66175b194b162763286217621b4902130b2a881a76175b265b06590a3b083b573a2738273527382a1b78163715031762132a0ba90a9402130b06575a390a380a350a3b193b083b573a27321738073914360726352)) = box27686_29_gram2454_run32 := by decide +kernel

private def box27686_29_gram2454_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2454_run32.bind (run row27686Orientation.signs 12 0x10a881b66175b194b162763286217621b4902130b2a881a7))).map Grid.toRows)
private def box27686_29_gram2454_run64 : Option (Grid 12) := box27686_29_gram2454_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2454_run64_eq : (box27686_29_gram2454_run32.bind (run row27686Orientation.signs 12 0x10a881b66175b194b162763286217621b4902130b2a881a7)) = box27686_29_gram2454_run64 := by decide +kernel

private theorem box27686_29_gram2454_run : box27686_29_gram2453_left.bind (run row27686Orientation.signs 76 0x10a881b66175b194b162763286217621b4902130b2a881a76175b265b06590a3b083b573a2738273527382a1b78163715031762132a0ba90a9402130b06575a390a380a350a3b193b083b573a273217380739143607263526052763287a1b78153717051a03150314031762132a0a94043a781a7b794b38487a375a390a350a3b193a2735273a173a0739143a471a3715371437197317031) = box27686_29_gram2454_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x10a881b66175b194b162763286217621b4902130b2a881a76175b265b06590a3b083b573a2738273527382a1b78163715031762132a0ba90a9402130b06575a390a380a350a3b193b083b573a273217380739143607263526052763287a1b78153717051a03150314031762132a0a94043a781a7b794b38487a375a390a350a3b193a2735273a173a0739143a471a3715371437197317031 box27686_29_gram2454_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x10a881b66175b194b162763286217621b4902130b2a881a76175b265b06590a3b083b573a2738273527382a1b78163715031762132a0ba90a9402130b06575a390a380a350a3b193b083b573a27321738073914360726352 box27686_29_gram2454_run32_eq (box27686_29_gram2454_run64_eq))

def box27686_29_gram2454 : Tree 12 := .close 76 0x10a881b66175b194b162763286217621b4902130b2a881a76175b265b06590a3b083b573a2738273527382a1b78163715031762132a0ba90a9402130b06575a390a380a350a3b193b083b573a273217380739143607263526052763287a1b78153717051a03150314031762132a0a94043a781a7b794b38487a375a390a350a3b193a2735273a173a0739143a471a3715371437197317031
private theorem box27686_29_gram2454_checked : box27686_29_gram2454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2453_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2454_run (by decide +kernel)

private def box27686_29_gram2455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2453_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b175617575a371a3b193a1739143b16273a1b7818671a3715371a621762191402130321043a781a7b3756175b79487a375a371a390a3b193b783a1732173a0739143763287a173a1a471a37163715371973170317621))).map Grid.toRows)
private def box27686_29_gram2455_run0 : Option (Grid 12) := box27686_29_gram2455_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2455_run0_eq : (box27686_29_gram2453_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b175617575a371a3b193a1739143b16273a1b7818671a3715371a621762191402130321043a781a7b3756175b79487a375a371a390a3b193b783a1732173a0739143763287a173a1a471a37163715371973170317621)) = box27686_29_gram2455_run0 := by decide +kernel

private def box27686_29_gram2455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2455_run0.bind (run row27686Orientation.signs 14 0x81b6b17661a5b175617575a371a3b193a1739143b16273a1b7818671))).map Grid.toRows)
private def box27686_29_gram2455_run32 : Option (Grid 12) := box27686_29_gram2455_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2455_run32_eq : (box27686_29_gram2455_run0.bind (run row27686Orientation.signs 14 0x81b6b17661a5b175617575a371a3b193a1739143b16273a1b7818671)) = box27686_29_gram2455_run32 := by decide +kernel

private theorem box27686_29_gram2455_run : box27686_29_gram2453_right.bind (run row27686Orientation.signs 46 0x81b6b17661a5b175617575a371a3b193a1739143b16273a1b7818671a3715371a621762191402130321043a781a7b3756175b79487a375a371a390a3b193b783a1732173a0739143763287a173a1a471a37163715371973170317621) = box27686_29_gram2455_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x81b6b17661a5b175617575a371a3b193a1739143b16273a1b7818671a3715371a621762191402130321043a781a7b3756175b79487a375a371a390a3b193b783a1732173a0739143763287a173a1a471a37163715371973170317621 box27686_29_gram2455_run0_eq (box27686_29_gram2455_run32_eq)

def box27686_29_gram2455 : Tree 12 := .close 46 0x81b6b17661a5b175617575a371a3b193a1739143b16273a1b7818671a3715371a621762191402130321043a781a7b3756175b79487a375a371a390a3b193b783a1732173a0739143763287a173a1a471a37163715371973170317621
private theorem box27686_29_gram2455_checked : box27686_29_gram2455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2453_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2455_run (by decide +kernel)

def box27686_29_gram2453 : Tree 12 := .split 73 0x61a5a653635221303210527321732130321021737632a94091402130321090a321736352b384a0314031a9402130321084a743a781a787a375a371a390a35273a173217387a1a471a37163715371a9402130321081a775a371a3a1732173a07387a1a3715371a031703140312130321043a781a787a375a371a3a173217387a1a471a37153712130321075a371a32173a371 1 7 (-42433943878265) box27686_29_gram2454 box27686_29_gram2455
private theorem box27686_29_gram2453_checked : box27686_29_gram2453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2452_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2453_run box27686_29_gram2453_left_eq box27686_29_gram2453_right_eq box27686_29_gram2454_checked box27686_29_gram2455_checked

private def box27686_29_gram2456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2452_right.bind (run row27686Orientation.signs 27 0x2130321061a5b794a2732173a6536352973132105273914353712130321043a775a32173a4715371321087a375a32173a072a3712130))).map Grid.toRows)
private def box27686_29_gram2456_run0 : Option (Grid 12) := box27686_29_gram2456_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2456_run0_eq : (box27686_29_gram2452_right.bind (run row27686Orientation.signs 27 0x2130321061a5b794a2732173a6536352973132105273914353712130321043a775a32173a4715371321087a375a32173a072a3712130)) = box27686_29_gram2456_run0 := by decide +kernel

private theorem box27686_29_gram2456_run : box27686_29_gram2452_right.bind (run row27686Orientation.signs 27 0x2130321061a5b794a2732173a6536352973132105273914353712130321043a775a32173a4715371321087a375a32173a072a3712130) = box27686_29_gram2456_run0 :=
  box27686_29_gram2456_run0_eq

private def box27686_29_gram2456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2456_run0 0 0 1 10 (152901264996723) false).map Grid.toRows)
private def box27686_29_gram2456_left : Option (Grid 12) := box27686_29_gram2456_leftRows.map Grid.ofRows
private theorem box27686_29_gram2456_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2456_run0 0 0 1 10 (152901264996723) false = box27686_29_gram2456_left := by decide +kernel

private def box27686_29_gram2456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2456_run0 0 0 1 10 (152901264996723) true).map Grid.toRows)
private def box27686_29_gram2456_right : Option (Grid 12) := box27686_29_gram2456_rightRows.map Grid.ofRows
private theorem box27686_29_gram2456_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2456_run0 0 0 1 10 (152901264996723) true = box27686_29_gram2456_right := by decide +kernel

private def box27686_29_gram2457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2456_left.bind (run row27686Orientation.signs 7 0xa940403161a554a1a471a031a621))).map Grid.toRows)
private def box27686_29_gram2457_run0 : Option (Grid 12) := box27686_29_gram2457_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2457_run0_eq : (box27686_29_gram2456_left.bind (run row27686Orientation.signs 7 0xa940403161a554a1a471a031a621)) = box27686_29_gram2457_run0 := by decide +kernel

private theorem box27686_29_gram2457_run : box27686_29_gram2456_left.bind (run row27686Orientation.signs 7 0xa940403161a554a1a471a031a621) = box27686_29_gram2457_run0 :=
  box27686_29_gram2457_run0_eq

private def box27686_29_gram2457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2457_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2457_left : Option (Grid 12) := box27686_29_gram2457_leftRows.map Grid.ofRows
private theorem box27686_29_gram2457_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2457_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2457_left := by decide +kernel

private def box27686_29_gram2457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2457_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2457_right : Option (Grid 12) := box27686_29_gram2457_rightRows.map Grid.ofRows
private theorem box27686_29_gram2457_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2457_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2457_right := by decide +kernel

private def box27686_29_gram2458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2457_left.bind (run row27686Orientation.signs 11 0x84a787a1817387a1a031403143a787a3a471a3714371))).map Grid.toRows)
private def box27686_29_gram2458_run0 : Option (Grid 12) := box27686_29_gram2458_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2458_run0_eq : (box27686_29_gram2457_left.bind (run row27686Orientation.signs 11 0x84a787a1817387a1a031403143a787a3a471a3714371)) = box27686_29_gram2458_run0 := by decide +kernel

private theorem box27686_29_gram2458_run : box27686_29_gram2457_left.bind (run row27686Orientation.signs 11 0x84a787a1817387a1a031403143a787a3a471a3714371) = box27686_29_gram2458_run0 :=
  box27686_29_gram2458_run0_eq

private def box27686_29_gram2458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2458_run0 0 0 3 7 (39001679325525) false).map Grid.toRows)
private def box27686_29_gram2458_left : Option (Grid 12) := box27686_29_gram2458_leftRows.map Grid.ofRows
private theorem box27686_29_gram2458_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2458_run0 0 0 3 7 (39001679325525) false = box27686_29_gram2458_left := by decide +kernel

private def box27686_29_gram2458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2458_run0 0 0 3 7 (39001679325525) true).map Grid.toRows)
private def box27686_29_gram2458_right : Option (Grid 12) := box27686_29_gram2458_rightRows.map Grid.ofRows
private theorem box27686_29_gram2458_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2458_run0 0 0 3 7 (39001679325525) true = box27686_29_gram2458_right := by decide +kernel

private def box27686_29_gram2459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2458_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b341b4909540b06590a3b0836072b1626052b571705150317621a940b2a8b375617590a3b1935273217380735073b16282a1b781547153717051762132a0ba90a9409140b3756175b265b06575a390a3b193b083a273827352738173217350736072605287a1b781b571537170515031762132a0a9409140b375b794b18475a390a3b193a273527381732173507387a1b78153717051973132a0a940914084a7b38475a390a380a3b193a27381735073914387a15371a031403132a0a940914084a743a7b384957487a375a390a3a2738173a073a371537143717031))).map Grid.toRows)
private def box27686_29_gram2459_run0 : Option (Grid 12) := box27686_29_gram2459_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2459_run0_eq : (box27686_29_gram2458_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b341b4909540b06590a3b0836072b1626052b571705150317621a940b2a8b375617590a3b1935273217380735073b16282a1b781547153717051762132a0ba90a9409140b3756175b265b06575a390a3b193b083a273827352738173217350736072605287a1b781b571537170515031762132a0a9409140b375b794b18475a390a3b193a273527381732173507387a1b78153717051973132a0a940914084a7b38475a390a380a3b193a27381735073914387a15371a031403132a0a940914084a743a7b384957487a375a390a3a2738173a073a371537143717031)) = box27686_29_gram2459_run0 := by decide +kernel

private def box27686_29_gram2459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2459_run0.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b341b4909540b06590a3b0836072b1626052b571705150317621a940b2a8b375617590a3b1935273217380735073b16282a1b781547153717051762132a0ba90a9409140b3756175b265b06575a390a3b193b083a273827352738173217350736072605287a1b781b571537170515031762132a0a9409140b375b794b18475a390a3b193a273527381732173507387a1b78153717051973132a0a940))).map Grid.toRows)
private def box27686_29_gram2459_run32 : Option (Grid 12) := box27686_29_gram2459_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2459_run32_eq : (box27686_29_gram2459_run0.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b341b4909540b06590a3b0836072b1626052b571705150317621a940b2a8b375617590a3b1935273217380735073b16282a1b781547153717051762132a0ba90a9409140b3756175b265b06575a390a3b193b083a273827352738173217350736072605287a1b781b571537170515031762132a0a9409140b375b794b18475a390a3b193a273527381732173507387a1b78153717051973132a0a940)) = box27686_29_gram2459_run32 := by decide +kernel

private def box27686_29_gram2459_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2459_run32.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b341b4909540b06590a3b0836072b1626052b571705150317621a940b2a8b375617590a3b1935273217380735073b16282a1b781547153717051762132a0ba90a9409140b3756175b265b06575a390a3b193b083a273827352738173))).map Grid.toRows)
private def box27686_29_gram2459_run64 : Option (Grid 12) := box27686_29_gram2459_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2459_run64_eq : (box27686_29_gram2459_run32.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b283b341b4909540b06590a3b0836072b1626052b571705150317621a940b2a8b375617590a3b1935273217380735073b16282a1b781547153717051762132a0ba90a9409140b3756175b265b06575a390a3b193b083a273827352738173)) = box27686_29_gram2459_run64 := by decide +kernel

private def box27686_29_gram2459_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2459_run64.bind (run row27686Orientation.signs 19 0x21b6b265b593b193b283b341b4909540b06590a3b0836072b1626052b571705150317621a940))).map Grid.toRows)
private def box27686_29_gram2459_run96 : Option (Grid 12) := box27686_29_gram2459_run96Rows.map Grid.ofRows
private theorem box27686_29_gram2459_run96_eq : (box27686_29_gram2459_run64.bind (run row27686Orientation.signs 19 0x21b6b265b593b193b283b341b4909540b06590a3b0836072b1626052b571705150317621a940)) = box27686_29_gram2459_run96 := by decide +kernel

private theorem box27686_29_gram2459_run : box27686_29_gram2458_left.bind (run row27686Orientation.signs 115 0x21b6b265b593b193b283b341b4909540b06590a3b0836072b1626052b571705150317621a940b2a8b375617590a3b1935273217380735073b16282a1b781547153717051762132a0ba90a9409140b3756175b265b06575a390a3b193b083a273827352738173217350736072605287a1b781b571537170515031762132a0a9409140b375b794b18475a390a3b193a273527381732173507387a1b78153717051973132a0a940914084a7b38475a390a380a3b193a27381735073914387a15371a031403132a0a940914084a743a7b384957487a375a390a3a2738173a073a371537143717031) = box27686_29_gram2459_run96 :=
  run_from_eq row27686Orientation.signs 32 83 0x21b6b265b593b193b283b341b4909540b06590a3b0836072b1626052b571705150317621a940b2a8b375617590a3b1935273217380735073b16282a1b781547153717051762132a0ba90a9409140b3756175b265b06575a390a3b193b083a273827352738173217350736072605287a1b781b571537170515031762132a0a9409140b375b794b18475a390a3b193a273527381732173507387a1b78153717051973132a0a940914084a7b38475a390a380a3b193a27381735073914387a15371a031403132a0a940914084a743a7b384957487a375a390a3a2738173a073a371537143717031 box27686_29_gram2459_run0_eq (run_from_eq row27686Orientation.signs 32 51 0x21b6b265b593b193b283b341b4909540b06590a3b0836072b1626052b571705150317621a940b2a8b375617590a3b1935273217380735073b16282a1b781547153717051762132a0ba90a9409140b3756175b265b06575a390a3b193b083a273827352738173217350736072605287a1b781b571537170515031762132a0a9409140b375b794b18475a390a3b193a273527381732173507387a1b78153717051973132a0a940 box27686_29_gram2459_run32_eq (run_from_eq row27686Orientation.signs 32 19 0x21b6b265b593b193b283b341b4909540b06590a3b0836072b1626052b571705150317621a940b2a8b375617590a3b1935273217380735073b16282a1b781547153717051762132a0ba90a9409140b3756175b265b06575a390a3b193b083a273827352738173 box27686_29_gram2459_run64_eq (box27686_29_gram2459_run96_eq)))

def box27686_29_gram2459 : Tree 12 := .close 115 0x21b6b265b593b193b283b341b4909540b06590a3b0836072b1626052b571705150317621a940b2a8b375617590a3b1935273217380735073b16282a1b781547153717051762132a0ba90a9409140b3756175b265b06575a390a3b193b083a273827352738173217350736072605287a1b781b571537170515031762132a0a9409140b375b794b18475a390a3b193a273527381732173507387a1b78153717051973132a0a940914084a7b38475a390a380a3b193a27381735073914387a15371a031403132a0a940914084a743a7b384957487a375a390a3a2738173a073a371537143717031
private theorem box27686_29_gram2459_checked : box27686_29_gram2459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2458_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2459_run (by decide +kernel)

private def box27686_29_gram2460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2458_right.bind (run row27686Orientation.signs 13 0x32a0b193a273817332a0b384957487a39143a072a37143717031))).map Grid.toRows)
private def box27686_29_gram2460_run0 : Option (Grid 12) := box27686_29_gram2460_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2460_run0_eq : (box27686_29_gram2458_right.bind (run row27686Orientation.signs 13 0x32a0b193a273817332a0b384957487a39143a072a37143717031)) = box27686_29_gram2460_run0 := by decide +kernel

private theorem box27686_29_gram2460_run : box27686_29_gram2458_right.bind (run row27686Orientation.signs 13 0x32a0b193a273817332a0b384957487a39143a072a37143717031) = box27686_29_gram2460_run0 :=
  box27686_29_gram2460_run0_eq

private def box27686_29_gram2460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2460_run0 0 0 1 10 (147364912667364) false).map Grid.toRows)
private def box27686_29_gram2460_left : Option (Grid 12) := box27686_29_gram2460_leftRows.map Grid.ofRows
private theorem box27686_29_gram2460_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2460_run0 0 0 1 10 (147364912667364) false = box27686_29_gram2460_left := by decide +kernel

private def box27686_29_gram2460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2460_run0 0 0 1 10 (147364912667364) true).map Grid.toRows)
private def box27686_29_gram2460_right : Option (Grid 12) := box27686_29_gram2460_rightRows.map Grid.ofRows
private theorem box27686_29_gram2460_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2460_run0 0 0 1 10 (147364912667364) true = box27686_29_gram2460_right := by decide +kernel

private def box27686_29_gram2461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2460_left.bind (run row27686Orientation.signs 26 0x862132a0a940914061a590a38573a2738273817321735073a62132a0a940a27321735371403143a761a587a175a1a471a031a621))).map Grid.toRows)
private def box27686_29_gram2461_run0 : Option (Grid 12) := box27686_29_gram2461_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2461_run0_eq : (box27686_29_gram2460_left.bind (run row27686Orientation.signs 26 0x862132a0a940914061a590a38573a2738273817321735073a62132a0a940a27321735371403143a761a587a175a1a471a031a621)) = box27686_29_gram2461_run0 := by decide +kernel

private theorem box27686_29_gram2461_run : box27686_29_gram2460_left.bind (run row27686Orientation.signs 26 0x862132a0a940914061a590a38573a2738273817321735073a62132a0a940a27321735371403143a761a587a175a1a471a031a621) = box27686_29_gram2461_run0 :=
  box27686_29_gram2461_run0_eq

private def box27686_29_gram2461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2461_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2461_left : Option (Grid 12) := box27686_29_gram2461_leftRows.map Grid.ofRows
private theorem box27686_29_gram2461_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2461_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2461_left := by decide +kernel

private def box27686_29_gram2461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2461_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2461_right : Option (Grid 12) := box27686_29_gram2461_rightRows.map Grid.ofRows
private theorem box27686_29_gram2461_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2461_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2461_right := by decide +kernel

private def box27686_29_gram2462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2461_left.bind (run row27686Orientation.signs 32 0x63a996b898b66375967153719731a62186217621a940984086b984a798b696756175957487a390a381732173a07380739853975395439143a07275a19671a4715471a371537143717051973170317621))).map Grid.toRows)
private def box27686_29_gram2462_run0 : Option (Grid 12) := box27686_29_gram2462_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2462_run0_eq : (box27686_29_gram2461_left.bind (run row27686Orientation.signs 32 0x63a996b898b66375967153719731a62186217621a940984086b984a798b696756175957487a390a381732173a07380739853975395439143a07275a19671a4715471a371537143717051973170317621)) = box27686_29_gram2462_run0 := by decide +kernel

private def box27686_29_gram2462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2462_run0.bind (run row27686Orientation.signs 8 0x63a996b898b66375967153719731a621))).map Grid.toRows)
private def box27686_29_gram2462_run32 : Option (Grid 12) := box27686_29_gram2462_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2462_run32_eq : (box27686_29_gram2462_run0.bind (run row27686Orientation.signs 8 0x63a996b898b66375967153719731a621)) = box27686_29_gram2462_run32 := by decide +kernel

private theorem box27686_29_gram2462_run : box27686_29_gram2461_left.bind (run row27686Orientation.signs 40 0x63a996b898b66375967153719731a62186217621a940984086b984a798b696756175957487a390a381732173a07380739853975395439143a07275a19671a4715471a371537143717051973170317621) = box27686_29_gram2462_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63a996b898b66375967153719731a62186217621a940984086b984a798b696756175957487a390a381732173a07380739853975395439143a07275a19671a4715471a371537143717051973170317621 box27686_29_gram2462_run0_eq (box27686_29_gram2462_run32_eq)

def box27686_29_gram2462 : Tree 12 := .close 40 0x63a996b898b66375967153719731a62186217621a940984086b984a798b696756175957487a390a381732173a07380739853975395439143a07275a19671a4715471a371537143717051973170317621
private theorem box27686_29_gram2462_checked : box27686_29_gram2462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2461_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2462_run (by decide +kernel)

private def box27686_29_gram2463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2461_right.bind (run row27686Orientation.signs 22 0x81b6b176b1756175b794b193b162b781973186217621b38484a3b5732173914387a175a1b781a471a3714371))).map Grid.toRows)
private def box27686_29_gram2463_run0 : Option (Grid 12) := box27686_29_gram2463_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2463_run0_eq : (box27686_29_gram2461_right.bind (run row27686Orientation.signs 22 0x81b6b176b1756175b794b193b162b781973186217621b38484a3b5732173914387a175a1b781a471a3714371)) = box27686_29_gram2463_run0 := by decide +kernel

private theorem box27686_29_gram2463_run : box27686_29_gram2461_right.bind (run row27686Orientation.signs 22 0x81b6b176b1756175b794b193b162b781973186217621b38484a3b5732173914387a175a1b781a471a3714371) = box27686_29_gram2463_run0 :=
  box27686_29_gram2463_run0_eq

def box27686_29_gram2463 : Tree 12 := .close 22 0x81b6b176b1756175b794b193b162b781973186217621b38484a3b5732173914387a175a1b781a471a3714371
private theorem box27686_29_gram2463_checked : box27686_29_gram2463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2461_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2463_run (by decide +kernel)

def box27686_29_gram2461 : Tree 12 := .split 26 0x862132a0a940914061a590a38573a2738273817321735073a62132a0a940a27321735371403143a761a587a175a1a471a031a621 1 7 (-45873244227345) box27686_29_gram2462 box27686_29_gram2463
private theorem box27686_29_gram2461_checked : box27686_29_gram2461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2460_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2461_run box27686_29_gram2461_left_eq box27686_29_gram2461_right_eq box27686_29_gram2462_checked box27686_29_gram2463_checked

private def box27686_29_gram2464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2460_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193b781a62186217621914061a5b175b794b384b18497a375a390a3b573a273827381732173914387a1b78153714031a62132a0a94084a743a781a787a375a390a3a27387a1a471a371a031))).map Grid.toRows)
private def box27686_29_gram2464_run0 : Option (Grid 12) := box27686_29_gram2464_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2464_run0_eq : (box27686_29_gram2460_right.bind (run row27686Orientation.signs 32 0x81b6b17661a5b193b781a62186217621914061a5b175b794b384b18497a375a390a3b573a273827381732173914387a1b78153714031a62132a0a94084a743a781a787a375a390a3a27387a1a471a371a031)) = box27686_29_gram2464_run0 := by decide +kernel

private def box27686_29_gram2464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2464_run0.bind (run row27686Orientation.signs 9 0x81b6b17661a5b193b781a621862176219140))).map Grid.toRows)
private def box27686_29_gram2464_run32 : Option (Grid 12) := box27686_29_gram2464_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2464_run32_eq : (box27686_29_gram2464_run0.bind (run row27686Orientation.signs 9 0x81b6b17661a5b193b781a621862176219140)) = box27686_29_gram2464_run32 := by decide +kernel

private theorem box27686_29_gram2464_run : box27686_29_gram2460_right.bind (run row27686Orientation.signs 41 0x81b6b17661a5b193b781a62186217621914061a5b175b794b384b18497a375a390a3b573a273827381732173914387a1b78153714031a62132a0a94084a743a781a787a375a390a3a27387a1a471a371a031) = box27686_29_gram2464_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x81b6b17661a5b193b781a62186217621914061a5b175b794b384b18497a375a390a3b573a273827381732173914387a1b78153714031a62132a0a94084a743a781a787a375a390a3a27387a1a471a371a031 box27686_29_gram2464_run0_eq (box27686_29_gram2464_run32_eq)

def box27686_29_gram2464 : Tree 12 := .close 41 0x81b6b17661a5b193b781a62186217621914061a5b175b794b384b18497a375a390a3b573a273827381732173914387a1b78153714031a62132a0a94084a743a781a787a375a390a3a27387a1a471a371a031
private theorem box27686_29_gram2464_checked : box27686_29_gram2464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2460_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2464_run (by decide +kernel)

def box27686_29_gram2460 : Tree 12 := .split 13 0x32a0b193a273817332a0b384957487a39143a072a37143717031 1 10 (147364912667364) box27686_29_gram2461 box27686_29_gram2464
private theorem box27686_29_gram2460_checked : box27686_29_gram2460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2458_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2460_run box27686_29_gram2460_left_eq box27686_29_gram2460_right_eq box27686_29_gram2461_checked box27686_29_gram2464_checked

def box27686_29_gram2458 : Tree 12 := .split 11 0x84a787a1817387a1a031403143a787a3a471a3714371 3 7 (39001679325525) box27686_29_gram2459 box27686_29_gram2460
private theorem box27686_29_gram2458_checked : box27686_29_gram2458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2457_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2458_run box27686_29_gram2458_left_eq box27686_29_gram2458_right_eq box27686_29_gram2459_checked box27686_29_gram2460_checked

private def box27686_29_gram2465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2457_right.bind (run row27686Orientation.signs 32 0xb871b76187317621213061b881b6b17661a56175b794b18497a375a3b193a6537632b781637153718621762132a0a940213063b981a796756175b384957497a396a395a375a391a390a3a2738273217397539543914387a153715341a0314031a621762132a0a9402130321084a743a781a7957487a375a390a3a2732173a07287a1a4715471a371637153717031))).map Grid.toRows)
private def box27686_29_gram2465_run0 : Option (Grid 12) := box27686_29_gram2465_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2465_run0_eq : (box27686_29_gram2457_right.bind (run row27686Orientation.signs 32 0xb871b76187317621213061b881b6b17661a56175b794b18497a375a3b193a6537632b781637153718621762132a0a940213063b981a796756175b384957497a396a395a375a391a390a3a2738273217397539543914387a153715341a0314031a621762132a0a9402130321084a743a781a7957487a375a390a3a2732173a07287a1a4715471a371637153717031)) = box27686_29_gram2465_run0 := by decide +kernel

private def box27686_29_gram2465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2465_run0.bind (run row27686Orientation.signs 32 0xb871b76187317621213061b881b6b17661a56175b794b18497a375a3b193a6537632b781637153718621762132a0a940213063b981a796756175b384957497a396a395a375a391a390a3a2738273))).map Grid.toRows)
private def box27686_29_gram2465_run32 : Option (Grid 12) := box27686_29_gram2465_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2465_run32_eq : (box27686_29_gram2465_run0.bind (run row27686Orientation.signs 32 0xb871b76187317621213061b881b6b17661a56175b794b18497a375a3b193a6537632b781637153718621762132a0a940213063b981a796756175b384957497a396a395a375a391a390a3a2738273)) = box27686_29_gram2465_run32 := by decide +kernel

private def box27686_29_gram2465_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2465_run32.bind (run row27686Orientation.signs 7 0xb871b76187317621213061b881b6))).map Grid.toRows)
private def box27686_29_gram2465_run64 : Option (Grid 12) := box27686_29_gram2465_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2465_run64_eq : (box27686_29_gram2465_run32.bind (run row27686Orientation.signs 7 0xb871b76187317621213061b881b6)) = box27686_29_gram2465_run64 := by decide +kernel

private theorem box27686_29_gram2465_run : box27686_29_gram2457_right.bind (run row27686Orientation.signs 71 0xb871b76187317621213061b881b6b17661a56175b794b18497a375a3b193a6537632b781637153718621762132a0a940213063b981a796756175b384957497a396a395a375a391a390a3a2738273217397539543914387a153715341a0314031a621762132a0a9402130321084a743a781a7957487a375a390a3a2732173a07287a1a4715471a371637153717031) = box27686_29_gram2465_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0xb871b76187317621213061b881b6b17661a56175b794b18497a375a3b193a6537632b781637153718621762132a0a940213063b981a796756175b384957497a396a395a375a391a390a3a2738273217397539543914387a153715341a0314031a621762132a0a9402130321084a743a781a7957487a375a390a3a2732173a07287a1a4715471a371637153717031 box27686_29_gram2465_run0_eq (run_from_eq row27686Orientation.signs 32 7 0xb871b76187317621213061b881b6b17661a56175b794b18497a375a3b193a6537632b781637153718621762132a0a940213063b981a796756175b384957497a396a395a375a391a390a3a2738273 box27686_29_gram2465_run32_eq (box27686_29_gram2465_run64_eq))

def box27686_29_gram2465 : Tree 12 := .close 71 0xb871b76187317621213061b881b6b17661a56175b794b18497a375a3b193a6537632b781637153718621762132a0a940213063b981a796756175b384957497a396a395a375a391a390a3a2738273217397539543914387a153715341a0314031a621762132a0a9402130321084a743a781a7957487a375a390a3a2732173a07287a1a4715471a371637153717031
private theorem box27686_29_gram2465_checked : box27686_29_gram2465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2457_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2465_run (by decide +kernel)

def box27686_29_gram2457 : Tree 12 := .split 7 0xa940403161a554a1a471a031a621 1 7 (-40357871039510) box27686_29_gram2458 box27686_29_gram2465
private theorem box27686_29_gram2457_checked : box27686_29_gram2457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2456_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2457_run box27686_29_gram2457_left_eq box27686_29_gram2457_right_eq box27686_29_gram2458_checked box27686_29_gram2465_checked

private def box27686_29_gram2466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2456_right.bind (run row27686Orientation.signs 32 0x81b6b176b1756175b794b18497a375a384a3b193a9439143b781a471a3715371437186217621a94081a7b1a5b37587a375a371a321a3b7838273a17387a173a1a471a371a031))).map Grid.toRows)
private def box27686_29_gram2466_run0 : Option (Grid 12) := box27686_29_gram2466_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2466_run0_eq : (box27686_29_gram2456_right.bind (run row27686Orientation.signs 32 0x81b6b176b1756175b794b18497a375a384a3b193a9439143b781a471a3715371437186217621a94081a7b1a5b37587a375a371a321a3b7838273a17387a173a1a471a371a031)) = box27686_29_gram2466_run0 := by decide +kernel

private def box27686_29_gram2466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2466_run0.bind (run row27686Orientation.signs 3 0x81b6b176b175))).map Grid.toRows)
private def box27686_29_gram2466_run32 : Option (Grid 12) := box27686_29_gram2466_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2466_run32_eq : (box27686_29_gram2466_run0.bind (run row27686Orientation.signs 3 0x81b6b176b175)) = box27686_29_gram2466_run32 := by decide +kernel

private theorem box27686_29_gram2466_run : box27686_29_gram2456_right.bind (run row27686Orientation.signs 35 0x81b6b176b1756175b794b18497a375a384a3b193a9439143b781a471a3715371437186217621a94081a7b1a5b37587a375a371a321a3b7838273a17387a173a1a471a371a031) = box27686_29_gram2466_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x81b6b176b1756175b794b18497a375a384a3b193a9439143b781a471a3715371437186217621a94081a7b1a5b37587a375a371a321a3b7838273a17387a173a1a471a371a031 box27686_29_gram2466_run0_eq (box27686_29_gram2466_run32_eq)

def box27686_29_gram2466 : Tree 12 := .close 35 0x81b6b176b1756175b794b18497a375a384a3b193a9439143b781a471a3715371437186217621a94081a7b1a5b37587a375a371a321a3b7838273a17387a173a1a471a371a031
private theorem box27686_29_gram2466_checked : box27686_29_gram2466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2456_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2466_run (by decide +kernel)

def box27686_29_gram2456 : Tree 12 := .split 27 0x2130321061a5b794a2732173a6536352973132105273914353712130321043a775a32173a4715371321087a375a32173a072a3712130 1 10 (152901264996723) box27686_29_gram2457 box27686_29_gram2466
private theorem box27686_29_gram2456_checked : box27686_29_gram2456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2452_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2456_run box27686_29_gram2456_left_eq box27686_29_gram2456_right_eq box27686_29_gram2457_checked box27686_29_gram2466_checked

def box27686_29_gram2452 : Tree 12 := .split 7 0x6320321021732130607276517031 3 7 (33128308897353) box27686_29_gram2453 box27686_29_gram2456
theorem box27686_29_gram2452_checked : box27686_29_gram2452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2424_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2452_run box27686_29_gram2452_left_eq box27686_29_gram2452_right_eq box27686_29_gram2453_checked box27686_29_gram2456_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
