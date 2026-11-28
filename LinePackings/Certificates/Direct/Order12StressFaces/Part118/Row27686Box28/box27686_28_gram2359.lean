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
private def box27686_28_gram2359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2347_right.bind (run row27686Orientation.signs 14 0x61a5a653765363523210527321735371321043a775a1a471a3712130))).map Grid.toRows)
private def box27686_28_gram2359_run0 : Option (Grid 12) := box27686_28_gram2359_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2359_run0_eq : (box27686_28_gram2347_right.bind (run row27686Orientation.signs 14 0x61a5a653765363523210527321735371321043a775a1a471a3712130)) = box27686_28_gram2359_run0 := by decide +kernel

private theorem box27686_28_gram2359_run : box27686_28_gram2347_right.bind (run row27686Orientation.signs 14 0x61a5a653765363523210527321735371321043a775a1a471a3712130) = box27686_28_gram2359_run0 :=
  box27686_28_gram2359_run0_eq

private def box27686_28_gram2359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2359_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2359_left : Option (Grid 12) := box27686_28_gram2359_leftRows.map Grid.ofRows
private theorem box27686_28_gram2359_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2359_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram2359_left := by decide +kernel

private def box27686_28_gram2359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2359_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2359_right : Option (Grid 12) := box27686_28_gram2359_rightRows.map Grid.ofRows
private theorem box27686_28_gram2359_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2359_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram2359_right := by decide +kernel

private def box27686_28_gram2360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2359_left.bind (run row27686Orientation.signs 5 0x61a5a653765363525371))).map Grid.toRows)
private def box27686_28_gram2360_run0 : Option (Grid 12) := box27686_28_gram2360_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2360_run0_eq : (box27686_28_gram2359_left.bind (run row27686Orientation.signs 5 0x61a5a653765363525371)) = box27686_28_gram2360_run0 := by decide +kernel

private theorem box27686_28_gram2360_run : box27686_28_gram2359_left.bind (run row27686Orientation.signs 5 0x61a5a653765363525371) = box27686_28_gram2360_run0 :=
  box27686_28_gram2360_run0_eq

private def box27686_28_gram2360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2360_run0 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2360_left : Option (Grid 12) := box27686_28_gram2360_leftRows.map Grid.ofRows
private theorem box27686_28_gram2360_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2360_run0 0 0 3 7 (50360198565897) false = box27686_28_gram2360_left := by decide +kernel

private def box27686_28_gram2360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2360_run0 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2360_right : Option (Grid 12) := box27686_28_gram2360_rightRows.map Grid.ofRows
private theorem box27686_28_gram2360_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2360_run0 0 0 3 7 (50360198565897) true = box27686_28_gram2360_right := by decide +kernel

private def box27686_28_gram2361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2360_left.bind (run row27686Orientation.signs 13 0x2173321021733210217332a087a3a273a073a072a37143717031))).map Grid.toRows)
private def box27686_28_gram2361_run0 : Option (Grid 12) := box27686_28_gram2361_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2361_run0_eq : (box27686_28_gram2360_left.bind (run row27686Orientation.signs 13 0x2173321021733210217332a087a3a273a073a072a37143717031)) = box27686_28_gram2361_run0 := by decide +kernel

private theorem box27686_28_gram2361_run : box27686_28_gram2360_left.bind (run row27686Orientation.signs 13 0x2173321021733210217332a087a3a273a073a072a37143717031) = box27686_28_gram2361_run0 :=
  box27686_28_gram2361_run0_eq

private def box27686_28_gram2361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2361_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2361_left : Option (Grid 12) := box27686_28_gram2361_leftRows.map Grid.ofRows
private theorem box27686_28_gram2361_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2361_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2361_left := by decide +kernel

private def box27686_28_gram2361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2361_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2361_right : Option (Grid 12) := box27686_28_gram2361_rightRows.map Grid.ofRows
private theorem box27686_28_gram2361_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2361_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2361_right := by decide +kernel

private def box27686_28_gram2362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2361_left.bind (run row27686Orientation.signs 32 0x8621613086b963b960a996b8b39898b6605296718261a62186217621a940984086b996b884a798b661a581732173807387a19671a051705197315031a621862176219840321084a761a582a3a2738273527381732173807350739143904387a182a153714031a621321043a7617587a3a2738173217387a175a1a471a37176213210))).map Grid.toRows)
private def box27686_28_gram2362_run0 : Option (Grid 12) := box27686_28_gram2362_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2362_run0_eq : (box27686_28_gram2361_left.bind (run row27686Orientation.signs 32 0x8621613086b963b960a996b8b39898b6605296718261a62186217621a940984086b996b884a798b661a581732173807387a19671a051705197315031a621862176219840321084a761a582a3a2738273527381732173807350739143904387a182a153714031a621321043a7617587a3a2738173217387a175a1a471a37176213210)) = box27686_28_gram2362_run0 := by decide +kernel

private def box27686_28_gram2362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2362_run0.bind (run row27686Orientation.signs 32 0x8621613086b963b960a996b8b39898b6605296718261a62186217621a940984086b996b884a798b661a581732173807387a19671a051705197315031a62186217621))).map Grid.toRows)
private def box27686_28_gram2362_run32 : Option (Grid 12) := box27686_28_gram2362_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2362_run32_eq : (box27686_28_gram2362_run0.bind (run row27686Orientation.signs 32 0x8621613086b963b960a996b8b39898b6605296718261a62186217621a940984086b996b884a798b661a581732173807387a19671a051705197315031a62186217621)) = box27686_28_gram2362_run32 := by decide +kernel

private def box27686_28_gram2362_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2362_run32.bind (run row27686Orientation.signs 1 0x8621))).map Grid.toRows)
private def box27686_28_gram2362_run64 : Option (Grid 12) := box27686_28_gram2362_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2362_run64_eq : (box27686_28_gram2362_run32.bind (run row27686Orientation.signs 1 0x8621)) = box27686_28_gram2362_run64 := by decide +kernel

private theorem box27686_28_gram2362_run : box27686_28_gram2361_left.bind (run row27686Orientation.signs 65 0x8621613086b963b960a996b8b39898b6605296718261a62186217621a940984086b996b884a798b661a581732173807387a19671a051705197315031a621862176219840321084a761a582a3a2738273527381732173807350739143904387a182a153714031a621321043a7617587a3a2738173217387a175a1a471a37176213210) = box27686_28_gram2362_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x8621613086b963b960a996b8b39898b6605296718261a62186217621a940984086b996b884a798b661a581732173807387a19671a051705197315031a621862176219840321084a761a582a3a2738273527381732173807350739143904387a182a153714031a621321043a7617587a3a2738173217387a175a1a471a37176213210 box27686_28_gram2362_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x8621613086b963b960a996b8b39898b6605296718261a62186217621a940984086b996b884a798b661a581732173807387a19671a051705197315031a62186217621 box27686_28_gram2362_run32_eq (box27686_28_gram2362_run64_eq))

def box27686_28_gram2362 : Tree 12 := .close 65 0x8621613086b963b960a996b8b39898b6605296718261a62186217621a940984086b996b884a798b661a581732173807387a19671a051705197315031a621862176219840321084a761a582a3a2738273527381732173807350739143904387a182a153714031a621321043a7617587a3a2738173217387a175a1a471a37176213210
private theorem box27686_28_gram2362_checked : box27686_28_gram2362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2361_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2362_run (by decide +kernel)

private def box27686_28_gram2363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2361_right.bind (run row27686Orientation.signs 12 0x32a061a5a2738173217387a14031a62132a0a273a073a371))).map Grid.toRows)
private def box27686_28_gram2363_run0 : Option (Grid 12) := box27686_28_gram2363_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2363_run0_eq : (box27686_28_gram2361_right.bind (run row27686Orientation.signs 12 0x32a061a5a2738173217387a14031a62132a0a273a073a371)) = box27686_28_gram2363_run0 := by decide +kernel

private theorem box27686_28_gram2363_run : box27686_28_gram2361_right.bind (run row27686Orientation.signs 12 0x32a061a5a2738173217387a14031a62132a0a273a073a371) = box27686_28_gram2363_run0 :=
  box27686_28_gram2363_run0_eq

private def box27686_28_gram2363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2363_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram2363_left : Option (Grid 12) := box27686_28_gram2363_leftRows.map Grid.ofRows
private theorem box27686_28_gram2363_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2363_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram2363_left := by decide +kernel

private def box27686_28_gram2363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2363_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram2363_right : Option (Grid 12) := box27686_28_gram2363_rightRows.map Grid.ofRows
private theorem box27686_28_gram2363_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2363_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram2363_right := by decide +kernel

private def box27686_28_gram2364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2363_left.bind (run row27686Orientation.signs 20 0x96b898b698739671867197317621984084a7617587a380a32173a073914375a1a471a37143717621))).map Grid.toRows)
private def box27686_28_gram2364_run0 : Option (Grid 12) := box27686_28_gram2364_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2364_run0_eq : (box27686_28_gram2363_left.bind (run row27686Orientation.signs 20 0x96b898b698739671867197317621984084a7617587a380a32173a073914375a1a471a37143717621)) = box27686_28_gram2364_run0 := by decide +kernel

private theorem box27686_28_gram2364_run : box27686_28_gram2363_left.bind (run row27686Orientation.signs 20 0x96b898b698739671867197317621984084a7617587a380a32173a073914375a1a471a37143717621) = box27686_28_gram2364_run0 :=
  box27686_28_gram2364_run0_eq

def box27686_28_gram2364 : Tree 12 := .close 20 0x96b898b698739671867197317621984084a7617587a380a32173a073914375a1a471a37143717621
private theorem box27686_28_gram2364_checked : box27686_28_gram2364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2363_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2364_run (by decide +kernel)

private def box27686_28_gram2365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2363_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6617582a3a27382738173217382a1967186719731762132a0984084a7617587a380a3a27381732173a073807391439043a07287a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_28_gram2365_run0 : Option (Grid 12) := box27686_28_gram2365_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2365_run0_eq : (box27686_28_gram2363_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6617582a3a27382738173217382a1967186719731762132a0984084a7617587a380a3a27381732173a073807391439043a07287a175a1a471a371437170317621)) = box27686_28_gram2365_run0 := by decide +kernel

private def box27686_28_gram2365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2365_run0.bind (run row27686Orientation.signs 4 0x862186b996b898b6))).map Grid.toRows)
private def box27686_28_gram2365_run32 : Option (Grid 12) := box27686_28_gram2365_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2365_run32_eq : (box27686_28_gram2365_run0.bind (run row27686Orientation.signs 4 0x862186b996b898b6)) = box27686_28_gram2365_run32 := by decide +kernel

private theorem box27686_28_gram2365_run : box27686_28_gram2363_right.bind (run row27686Orientation.signs 36 0x862186b996b898b6617582a3a27382738173217382a1967186719731762132a0984084a7617587a380a3a27381732173a073807391439043a07287a175a1a471a371437170317621) = box27686_28_gram2365_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x862186b996b898b6617582a3a27382738173217382a1967186719731762132a0984084a7617587a380a3a27381732173a073807391439043a07287a175a1a471a371437170317621 box27686_28_gram2365_run0_eq (box27686_28_gram2365_run32_eq)

def box27686_28_gram2365 : Tree 12 := .close 36 0x862186b996b898b6617582a3a27382738173217382a1967186719731762132a0984084a7617587a380a3a27381732173a073807391439043a07287a175a1a471a371437170317621
private theorem box27686_28_gram2365_checked : box27686_28_gram2365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2363_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2365_run (by decide +kernel)

def box27686_28_gram2363 : Tree 12 := .split 12 0x32a061a5a2738173217387a14031a62132a0a273a073a371 1 7 (-45441405010381) box27686_28_gram2364 box27686_28_gram2365
private theorem box27686_28_gram2363_checked : box27686_28_gram2363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2361_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2363_run box27686_28_gram2363_left_eq box27686_28_gram2363_right_eq box27686_28_gram2364_checked box27686_28_gram2365_checked

def box27686_28_gram2361 : Tree 12 := .split 13 0x2173321021733210217332a087a3a273a073a072a37143717031 1 10 (135870877542342) box27686_28_gram2362 box27686_28_gram2363
private theorem box27686_28_gram2361_checked : box27686_28_gram2361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2360_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2361_run box27686_28_gram2361_left_eq box27686_28_gram2361_right_eq box27686_28_gram2362_checked box27686_28_gram2363_checked

private def box27686_28_gram2366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2360_right.bind (run row27686Orientation.signs 18 0x762161752173762132a0a273217332a0a27332a0a2739731a0739143a072a37143717031))).map Grid.toRows)
private def box27686_28_gram2366_run0 : Option (Grid 12) := box27686_28_gram2366_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2366_run0_eq : (box27686_28_gram2360_right.bind (run row27686Orientation.signs 18 0x762161752173762132a0a273217332a0a27332a0a2739731a0739143a072a37143717031)) = box27686_28_gram2366_run0 := by decide +kernel

private theorem box27686_28_gram2366_run : box27686_28_gram2360_right.bind (run row27686Orientation.signs 18 0x762161752173762132a0a273217332a0a27332a0a2739731a0739143a072a37143717031) = box27686_28_gram2366_run0 :=
  box27686_28_gram2366_run0_eq

private def box27686_28_gram2366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2366_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2366_left : Option (Grid 12) := box27686_28_gram2366_leftRows.map Grid.ofRows
private theorem box27686_28_gram2366_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2366_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2366_left := by decide +kernel

private def box27686_28_gram2366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2366_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2366_right : Option (Grid 12) := box27686_28_gram2366_rightRows.map Grid.ofRows
private theorem box27686_28_gram2366_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2366_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2366_right := by decide +kernel

private def box27686_28_gram2367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2366_left.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a07380a2a382873296718261862132a0a940984086b996b884a798b66175a2738173a07387a19671a051705197315031862176219840827381732173807350739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram2367_run0 : Option (Grid 12) := box27686_28_gram2367_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2367_run0_eq : (box27686_28_gram2366_left.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a07380a2a382873296718261862132a0a940984086b996b884a798b66175a2738173a07387a19671a051705197315031862176219840827381732173807350739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371)) = box27686_28_gram2367_run0 := by decide +kernel

private def box27686_28_gram2367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2367_run0.bind (run row27686Orientation.signs 24 0x409884a798b687a390a380a3a07380a2a382873296718261862132a0a940984086b996b884a798b66175a2738173a073))).map Grid.toRows)
private def box27686_28_gram2367_run32 : Option (Grid 12) := box27686_28_gram2367_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2367_run32_eq : (box27686_28_gram2367_run0.bind (run row27686Orientation.signs 24 0x409884a798b687a390a380a3a07380a2a382873296718261862132a0a940984086b996b884a798b66175a2738173a073)) = box27686_28_gram2367_run32 := by decide +kernel

private theorem box27686_28_gram2367_run : box27686_28_gram2366_left.bind (run row27686Orientation.signs 56 0x409884a798b687a390a380a3a07380a2a382873296718261862132a0a940984086b996b884a798b66175a2738173a07387a19671a051705197315031862176219840827381732173807350739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371) = box27686_28_gram2367_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x409884a798b687a390a380a3a07380a2a382873296718261862132a0a940984086b996b884a798b66175a2738173a07387a19671a051705197315031862176219840827381732173807350739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371 box27686_28_gram2367_run0_eq (box27686_28_gram2367_run32_eq)

def box27686_28_gram2367 : Tree 12 := .close 56 0x409884a798b687a390a380a3a07380a2a382873296718261862132a0a940984086b996b884a798b66175a2738173a07387a19671a051705197315031862176219840827381732173807350739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371
private theorem box27686_28_gram2367_checked : box27686_28_gram2367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2366_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2367_run (by decide +kernel)

private def box27686_28_gram2368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2366_right.bind (run row27686Orientation.signs 23 0x86216175857382738173217387a1762132a0a27321735371403132a06175957487a3a273a07375a154a182a1a371))).map Grid.toRows)
private def box27686_28_gram2368_run0 : Option (Grid 12) := box27686_28_gram2368_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2368_run0_eq : (box27686_28_gram2366_right.bind (run row27686Orientation.signs 23 0x86216175857382738173217387a1762132a0a27321735371403132a06175957487a3a273a07375a154a182a1a371)) = box27686_28_gram2368_run0 := by decide +kernel

private theorem box27686_28_gram2368_run : box27686_28_gram2366_right.bind (run row27686Orientation.signs 23 0x86216175857382738173217387a1762132a0a27321735371403132a06175957487a3a273a07375a154a182a1a371) = box27686_28_gram2368_run0 :=
  box27686_28_gram2368_run0_eq

private def box27686_28_gram2368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2368_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram2368_left : Option (Grid 12) := box27686_28_gram2368_leftRows.map Grid.ofRows
private theorem box27686_28_gram2368_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2368_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram2368_left := by decide +kernel

private def box27686_28_gram2368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2368_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram2368_right : Option (Grid 12) := box27686_28_gram2368_rightRows.map Grid.ofRows
private theorem box27686_28_gram2368_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2368_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram2368_right := by decide +kernel

private def box27686_28_gram2369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2368_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637598739671867197317621984086b984a781a798b69675617587a3217380739853975395439143904375a19671a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_28_gram2369_run0 : Option (Grid 12) := box27686_28_gram2369_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2369_run0_eq : (box27686_28_gram2368_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637598739671867197317621984086b984a781a798b69675617587a3217380739853975395439143904375a19671a4715471a37153714371973170317621)) = box27686_28_gram2369_run0 := by decide +kernel

private def box27686_28_gram2369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2369_run0.bind (run row27686Orientation.signs 2 0x63b8b398))).map Grid.toRows)
private def box27686_28_gram2369_run32 : Option (Grid 12) := box27686_28_gram2369_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2369_run32_eq : (box27686_28_gram2369_run0.bind (run row27686Orientation.signs 2 0x63b8b398)) = box27686_28_gram2369_run32 := by decide +kernel

private theorem box27686_28_gram2369_run : box27686_28_gram2368_left.bind (run row27686Orientation.signs 34 0x63b8b39898b6637598739671867197317621984086b984a781a798b69675617587a3217380739853975395439143904375a19671a4715471a37153714371973170317621) = box27686_28_gram2369_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63b8b39898b6637598739671867197317621984086b984a781a798b69675617587a3217380739853975395439143904375a19671a4715471a37153714371973170317621 box27686_28_gram2369_run0_eq (box27686_28_gram2369_run32_eq)

def box27686_28_gram2369 : Tree 12 := .close 34 0x63b8b39898b6637598739671867197317621984086b984a781a798b69675617587a3217380739853975395439143904375a19671a4715471a37153714371973170317621
private theorem box27686_28_gram2369_checked : box27686_28_gram2369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2368_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2369_run (by decide +kernel)

private def box27686_28_gram2370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2368_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b696718671637197317621984084a781a7617587a380a32173a07380739143904387a175a1a471a3714371))).map Grid.toRows)
private def box27686_28_gram2370_run0 : Option (Grid 12) := box27686_28_gram2370_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2370_run0_eq : (box27686_28_gram2368_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b696718671637197317621984084a781a7617587a380a32173a07380739143904387a175a1a471a3714371)) = box27686_28_gram2370_run0 := by decide +kernel

private theorem box27686_28_gram2370_run : box27686_28_gram2368_right.bind (run row27686Orientation.signs 25 0x63b996b8b39898b696718671637197317621984084a781a7617587a380a32173a07380739143904387a175a1a471a3714371) = box27686_28_gram2370_run0 :=
  box27686_28_gram2370_run0_eq

def box27686_28_gram2370 : Tree 12 := .close 25 0x63b996b8b39898b696718671637197317621984084a781a7617587a380a32173a07380739143904387a175a1a471a3714371
private theorem box27686_28_gram2370_checked : box27686_28_gram2370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2368_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2370_run (by decide +kernel)

def box27686_28_gram2368 : Tree 12 := .split 23 0x86216175857382738173217387a1762132a0a27321735371403132a06175957487a3a273a07375a154a182a1a371 1 7 (-45441405010381) box27686_28_gram2369 box27686_28_gram2370
private theorem box27686_28_gram2368_checked : box27686_28_gram2368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2366_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2368_run box27686_28_gram2368_left_eq box27686_28_gram2368_right_eq box27686_28_gram2369_checked box27686_28_gram2370_checked

def box27686_28_gram2366 : Tree 12 := .split 18 0x762161752173762132a0a273217332a0a27332a0a2739731a0739143a072a37143717031 1 10 (135870877542342) box27686_28_gram2367 box27686_28_gram2368
private theorem box27686_28_gram2366_checked : box27686_28_gram2366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2360_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2366_run box27686_28_gram2366_left_eq box27686_28_gram2366_right_eq box27686_28_gram2367_checked box27686_28_gram2368_checked

def box27686_28_gram2360 : Tree 12 := .split 5 0x61a5a653765363525371 3 7 (50360198565897) box27686_28_gram2361 box27686_28_gram2366
private theorem box27686_28_gram2360_checked : box27686_28_gram2360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2359_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2360_run box27686_28_gram2360_left_eq box27686_28_gram2360_right_eq box27686_28_gram2361_checked box27686_28_gram2366_checked

private def box27686_28_gram2371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2359_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_28_gram2371_run0 : Option (Grid 12) := box27686_28_gram2371_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2371_run0_eq : (box27686_28_gram2359_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_28_gram2371_run0 := by decide +kernel

private theorem box27686_28_gram2371_run : box27686_28_gram2359_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_28_gram2371_run0 :=
  box27686_28_gram2371_run0_eq

private def box27686_28_gram2371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2371_run0 0 0 3 7 (50360198565897) false).map Grid.toRows)
private def box27686_28_gram2371_left : Option (Grid 12) := box27686_28_gram2371_leftRows.map Grid.ofRows
private theorem box27686_28_gram2371_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2371_run0 0 0 3 7 (50360198565897) false = box27686_28_gram2371_left := by decide +kernel

private def box27686_28_gram2371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2371_run0 0 0 3 7 (50360198565897) true).map Grid.toRows)
private def box27686_28_gram2371_right : Option (Grid 12) := box27686_28_gram2371_rightRows.map Grid.ofRows
private theorem box27686_28_gram2371_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2371_run0 0 0 3 7 (50360198565897) true = box27686_28_gram2371_right := by decide +kernel

private def box27686_28_gram2372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2371_left.bind (run row27686Orientation.signs 16 0x64a16471a621617575a3a273403176212130321043a72173a072a37153717031))).map Grid.toRows)
private def box27686_28_gram2372_run0 : Option (Grid 12) := box27686_28_gram2372_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2372_run0_eq : (box27686_28_gram2371_left.bind (run row27686Orientation.signs 16 0x64a16471a621617575a3a273403176212130321043a72173a072a37153717031)) = box27686_28_gram2372_run0 := by decide +kernel

private theorem box27686_28_gram2372_run : box27686_28_gram2371_left.bind (run row27686Orientation.signs 16 0x64a16471a621617575a3a273403176212130321043a72173a072a37153717031) = box27686_28_gram2372_run0 :=
  box27686_28_gram2372_run0_eq

private def box27686_28_gram2372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2372_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2372_left : Option (Grid 12) := box27686_28_gram2372_leftRows.map Grid.ofRows
private theorem box27686_28_gram2372_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2372_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2372_left := by decide +kernel

private def box27686_28_gram2372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2372_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2372_right : Option (Grid 12) := box27686_28_gram2372_rightRows.map Grid.ofRows
private theorem box27686_28_gram2372_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2372_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2372_right := by decide +kernel

private def box27686_28_gram2373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2372_left.bind (run row27686Orientation.signs 19 0xb384a273827342738173217395415341321084a787a3217387a175a154a182a1a471a3713210))).map Grid.toRows)
private def box27686_28_gram2373_run0 : Option (Grid 12) := box27686_28_gram2373_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2373_run0_eq : (box27686_28_gram2372_left.bind (run row27686Orientation.signs 19 0xb384a273827342738173217395415341321084a787a3217387a175a154a182a1a471a3713210)) = box27686_28_gram2373_run0 := by decide +kernel

private theorem box27686_28_gram2373_run : box27686_28_gram2372_left.bind (run row27686Orientation.signs 19 0xb384a273827342738173217395415341321084a787a3217387a175a154a182a1a471a3713210) = box27686_28_gram2373_run0 :=
  box27686_28_gram2373_run0_eq

private def box27686_28_gram2373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2373_run0 0 0 1 7 (-34332709842601) false).map Grid.toRows)
private def box27686_28_gram2373_left : Option (Grid 12) := box27686_28_gram2373_leftRows.map Grid.ofRows
private theorem box27686_28_gram2373_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2373_run0 0 0 1 7 (-34332709842601) false = box27686_28_gram2373_left := by decide +kernel

private def box27686_28_gram2373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2373_run0 0 0 1 7 (-34332709842601) true).map Grid.toRows)
private def box27686_28_gram2373_right : Option (Grid 12) := box27686_28_gram2373_rightRows.map Grid.ofRows
private theorem box27686_28_gram2373_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2373_run0 0 0 1 7 (-34332709842601) true = box27686_28_gram2373_right := by decide +kernel

private def box27686_28_gram2374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2373_left.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a3a2732173a073807391439043a371437170317621))).map Grid.toRows)
private def box27686_28_gram2374_run0 : Option (Grid 12) := box27686_28_gram2374_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2374_run0_eq : (box27686_28_gram2373_left.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a3a2732173a073807391439043a371437170317621)) = box27686_28_gram2374_run0 := by decide +kernel

private theorem box27686_28_gram2374_run : box27686_28_gram2373_left.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a3a2732173a073807391439043a371437170317621) = box27686_28_gram2374_run0 :=
  box27686_28_gram2374_run0_eq

def box27686_28_gram2374 : Tree 12 := .close 27 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a3a2732173a073807391439043a371437170317621
private theorem box27686_28_gram2374_checked : box27686_28_gram2374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2373_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2374_run (by decide +kernel)

private def box27686_28_gram2375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2373_right.bind (run row27686Orientation.signs 27 0xb265b593b28382735273b571b371b1766175b794b18487a384a3b19397539543914384a275a1b781a4715471a3715371437142717621))).map Grid.toRows)
private def box27686_28_gram2375_run0 : Option (Grid 12) := box27686_28_gram2375_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2375_run0_eq : (box27686_28_gram2373_right.bind (run row27686Orientation.signs 27 0xb265b593b28382735273b571b371b1766175b794b18487a384a3b19397539543914384a275a1b781a4715471a3715371437142717621)) = box27686_28_gram2375_run0 := by decide +kernel

private theorem box27686_28_gram2375_run : box27686_28_gram2373_right.bind (run row27686Orientation.signs 27 0xb265b593b28382735273b571b371b1766175b794b18487a384a3b19397539543914384a275a1b781a4715471a3715371437142717621) = box27686_28_gram2375_run0 :=
  box27686_28_gram2375_run0_eq

def box27686_28_gram2375 : Tree 12 := .close 27 0xb265b593b28382735273b571b371b1766175b794b18487a384a3b19397539543914384a275a1b781a4715471a3715371437142717621
private theorem box27686_28_gram2375_checked : box27686_28_gram2375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2373_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2375_run (by decide +kernel)

def box27686_28_gram2373 : Tree 12 := .split 19 0xb384a273827342738173217395415341321084a787a3217387a175a154a182a1a471a3713210 1 7 (-34332709842601) box27686_28_gram2374 box27686_28_gram2375
private theorem box27686_28_gram2373_checked : box27686_28_gram2373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2372_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2373_run box27686_28_gram2373_left_eq box27686_28_gram2373_right_eq box27686_28_gram2374_checked box27686_28_gram2375_checked

private def box27686_28_gram2376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2372_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5b193b781a621b384b193217332a0a94084a7b794b384b184a273605287a1a0519731503132a09574a27352738173507397539543914353715341a031403132a084a743a7957487a387a175a154a1a471a371a031))).map Grid.toRows)
private def box27686_28_gram2376_run0 : Option (Grid 12) := box27686_28_gram2376_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2376_run0_eq : (box27686_28_gram2372_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5b193b781a621b384b193217332a0a94084a7b794b384b184a273605287a1a0519731503132a09574a27352738173507397539543914353715341a031403132a084a743a7957487a387a175a154a1a471a371a031)) = box27686_28_gram2376_run0 := by decide +kernel

private def box27686_28_gram2376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2376_run0.bind (run row27686Orientation.signs 13 0x61a5a62161a5b193b781a621b384b193217332a0a94084a7b794))).map Grid.toRows)
private def box27686_28_gram2376_run32 : Option (Grid 12) := box27686_28_gram2376_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2376_run32_eq : (box27686_28_gram2376_run0.bind (run row27686Orientation.signs 13 0x61a5a62161a5b193b781a621b384b193217332a0a94084a7b794)) = box27686_28_gram2376_run32 := by decide +kernel

private theorem box27686_28_gram2376_run : box27686_28_gram2372_right.bind (run row27686Orientation.signs 45 0x61a5a62161a5b193b781a621b384b193217332a0a94084a7b794b384b184a273605287a1a0519731503132a09574a27352738173507397539543914353715341a031403132a084a743a7957487a387a175a154a1a471a371a031) = box27686_28_gram2376_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x61a5a62161a5b193b781a621b384b193217332a0a94084a7b794b384b184a273605287a1a0519731503132a09574a27352738173507397539543914353715341a031403132a084a743a7957487a387a175a154a1a471a371a031 box27686_28_gram2376_run0_eq (box27686_28_gram2376_run32_eq)

private def box27686_28_gram2376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2376_run32 0 0 1 7 (-34332709842601) false).map Grid.toRows)
private def box27686_28_gram2376_left : Option (Grid 12) := box27686_28_gram2376_leftRows.map Grid.ofRows
private theorem box27686_28_gram2376_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2376_run32 0 0 1 7 (-34332709842601) false = box27686_28_gram2376_left := by decide +kernel

private def box27686_28_gram2376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2376_run32 0 0 1 7 (-34332709842601) true).map Grid.toRows)
private def box27686_28_gram2376_right : Option (Grid 12) := box27686_28_gram2376_rightRows.map Grid.ofRows
private theorem box27686_28_gram2376_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2376_run32 0 0 1 7 (-34332709842601) true = box27686_28_gram2376_right := by decide +kernel

private def box27686_28_gram2377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2376_left.bind (run row27686Orientation.signs 32 0x21b6b1766175b294b194b764b26492a3a27342732173762132a0b490a94042a76475b06590a3b083a2732173a073807350739143a072607275a1b571a47164715471a3715371437170317621))).map Grid.toRows)
private def box27686_28_gram2377_run0 : Option (Grid 12) := box27686_28_gram2377_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2377_run0_eq : (box27686_28_gram2376_left.bind (run row27686Orientation.signs 32 0x21b6b1766175b294b194b764b26492a3a27342732173762132a0b490a94042a76475b06590a3b083a2732173a073807350739143a072607275a1b571a47164715471a3715371437170317621)) = box27686_28_gram2377_run0 := by decide +kernel

private def box27686_28_gram2377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2377_run0.bind (run row27686Orientation.signs 6 0x21b6b1766175b294b194b764))).map Grid.toRows)
private def box27686_28_gram2377_run32 : Option (Grid 12) := box27686_28_gram2377_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2377_run32_eq : (box27686_28_gram2377_run0.bind (run row27686Orientation.signs 6 0x21b6b1766175b294b194b764)) = box27686_28_gram2377_run32 := by decide +kernel

private theorem box27686_28_gram2377_run : box27686_28_gram2376_left.bind (run row27686Orientation.signs 38 0x21b6b1766175b294b194b764b26492a3a27342732173762132a0b490a94042a76475b06590a3b083a2732173a073807350739143a072607275a1b571a47164715471a3715371437170317621) = box27686_28_gram2377_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x21b6b1766175b294b194b764b26492a3a27342732173762132a0b490a94042a76475b06590a3b083a2732173a073807350739143a072607275a1b571a47164715471a3715371437170317621 box27686_28_gram2377_run0_eq (box27686_28_gram2377_run32_eq)

def box27686_28_gram2377 : Tree 12 := .close 38 0x21b6b1766175b294b194b764b26492a3a27342732173762132a0b490a94042a76475b06590a3b083a2732173a073807350739143a072607275a1b571a47164715471a3715371437170317621
private theorem box27686_28_gram2377_checked : box27686_28_gram2377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2376_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2377_run (by decide +kernel)

private def box27686_28_gram2378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2376_right.bind (run row27686Orientation.signs 31 0xb432b371b761b261b43132a043a742a7b1766175b265b794b593b493b193a2732173a073975395439143a072b571a4715471a37153714371754170317621))).map Grid.toRows)
private def box27686_28_gram2378_run0 : Option (Grid 12) := box27686_28_gram2378_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2378_run0_eq : (box27686_28_gram2376_right.bind (run row27686Orientation.signs 31 0xb432b371b761b261b43132a043a742a7b1766175b265b794b593b493b193a2732173a073975395439143a072b571a4715471a37153714371754170317621)) = box27686_28_gram2378_run0 := by decide +kernel

private theorem box27686_28_gram2378_run : box27686_28_gram2376_right.bind (run row27686Orientation.signs 31 0xb432b371b761b261b43132a043a742a7b1766175b265b794b593b493b193a2732173a073975395439143a072b571a4715471a37153714371754170317621) = box27686_28_gram2378_run0 :=
  box27686_28_gram2378_run0_eq

def box27686_28_gram2378 : Tree 12 := .close 31 0xb432b371b761b261b43132a043a742a7b1766175b265b794b593b493b193a2732173a073975395439143a072b571a4715471a37153714371754170317621
private theorem box27686_28_gram2378_checked : box27686_28_gram2378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2376_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2378_run (by decide +kernel)

def box27686_28_gram2376 : Tree 12 := .split 45 0x61a5a62161a5b193b781a621b384b193217332a0a94084a7b794b384b184a273605287a1a0519731503132a09574a27352738173507397539543914353715341a031403132a084a743a7957487a387a175a154a1a471a371a031 1 7 (-34332709842601) box27686_28_gram2377 box27686_28_gram2378
private theorem box27686_28_gram2376_checked : box27686_28_gram2376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2372_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2376_run box27686_28_gram2376_left_eq box27686_28_gram2376_right_eq box27686_28_gram2377_checked box27686_28_gram2378_checked

def box27686_28_gram2372 : Tree 12 := .split 16 0x64a16471a621617575a3a273403176212130321043a72173a072a37153717031 1 10 (135870877542342) box27686_28_gram2373 box27686_28_gram2376
private theorem box27686_28_gram2372_checked : box27686_28_gram2372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2371_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2372_run box27686_28_gram2372_left_eq box27686_28_gram2372_right_eq box27686_28_gram2373_checked box27686_28_gram2376_checked

private def box27686_28_gram2379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2371_right.bind (run row27686Orientation.signs 6 0x403143a7a072a37143717031))).map Grid.toRows)
private def box27686_28_gram2379_run0 : Option (Grid 12) := box27686_28_gram2379_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2379_run0_eq : (box27686_28_gram2371_right.bind (run row27686Orientation.signs 6 0x403143a7a072a37143717031)) = box27686_28_gram2379_run0 := by decide +kernel

private theorem box27686_28_gram2379_run : box27686_28_gram2371_right.bind (run row27686Orientation.signs 6 0x403143a7a072a37143717031) = box27686_28_gram2379_run0 :=
  box27686_28_gram2379_run0_eq

private def box27686_28_gram2379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2379_run0 0 0 1 10 (135870877542342) false).map Grid.toRows)
private def box27686_28_gram2379_left : Option (Grid 12) := box27686_28_gram2379_leftRows.map Grid.ofRows
private theorem box27686_28_gram2379_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2379_run0 0 0 1 10 (135870877542342) false = box27686_28_gram2379_left := by decide +kernel

private def box27686_28_gram2379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2379_run0 0 0 1 10 (135870877542342) true).map Grid.toRows)
private def box27686_28_gram2379_right : Option (Grid 12) := box27686_28_gram2379_rightRows.map Grid.ofRows
private theorem box27686_28_gram2379_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2379_run0 0 0 1 10 (135870877542342) true = box27686_28_gram2379_right := by decide +kernel

private def box27686_28_gram2380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2379_left.bind (run row27686Orientation.signs 30 0x8273217387a132a0a9406175b38490a3a273a051762132a0a94084a7a27381732173507353719541534132a087a3a273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram2380_run0 : Option (Grid 12) := box27686_28_gram2380_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2380_run0_eq : (box27686_28_gram2379_left.bind (run row27686Orientation.signs 30 0x8273217387a132a0a9406175b38490a3a273a051762132a0a94084a7a27381732173507353719541534132a087a3a273a07387a175a154a1a471a371)) = box27686_28_gram2380_run0 := by decide +kernel

private theorem box27686_28_gram2380_run : box27686_28_gram2379_left.bind (run row27686Orientation.signs 30 0x8273217387a132a0a9406175b38490a3a273a051762132a0a94084a7a27381732173507353719541534132a087a3a273a07387a175a154a1a471a371) = box27686_28_gram2380_run0 :=
  box27686_28_gram2380_run0_eq

private def box27686_28_gram2380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2380_run0 0 0 1 7 (-34332709842601) false).map Grid.toRows)
private def box27686_28_gram2380_left : Option (Grid 12) := box27686_28_gram2380_leftRows.map Grid.ofRows
private theorem box27686_28_gram2380_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2380_run0 0 0 1 7 (-34332709842601) false = box27686_28_gram2380_left := by decide +kernel

private def box27686_28_gram2380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2380_run0 0 0 1 7 (-34332709842601) true).map Grid.toRows)
private def box27686_28_gram2380_right : Option (Grid 12) := box27686_28_gram2380_rightRows.map Grid.ofRows
private theorem box27686_28_gram2380_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2380_run0 0 0 1 7 (-34332709842601) true = box27686_28_gram2380_right := by decide +kernel

private def box27686_28_gram2381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2380_left.bind (run row27686Orientation.signs 25 0x96b898b69671973186217621984084a7617587a382a390a380a3a27381732173a07380739143a07275a1a371437170317621))).map Grid.toRows)
private def box27686_28_gram2381_run0 : Option (Grid 12) := box27686_28_gram2381_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2381_run0_eq : (box27686_28_gram2380_left.bind (run row27686Orientation.signs 25 0x96b898b69671973186217621984084a7617587a382a390a380a3a27381732173a07380739143a07275a1a371437170317621)) = box27686_28_gram2381_run0 := by decide +kernel

private theorem box27686_28_gram2381_run : box27686_28_gram2380_left.bind (run row27686Orientation.signs 25 0x96b898b69671973186217621984084a7617587a382a390a380a3a27381732173a07380739143a07275a1a371437170317621) = box27686_28_gram2381_run0 :=
  box27686_28_gram2381_run0_eq

def box27686_28_gram2381 : Tree 12 := .close 25 0x96b898b69671973186217621984084a7617587a382a390a380a3a27381732173a07380739143a07275a1a371437170317621
private theorem box27686_28_gram2381_checked : box27686_28_gram2381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2380_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2381_run (by decide +kernel)

private def box27686_28_gram2382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2380_right.bind (run row27686Orientation.signs 23 0xb265b593b283b571b371b1766175b794b18484a382a3b1935273975395439143b781a4715471a371537143717621))).map Grid.toRows)
private def box27686_28_gram2382_run0 : Option (Grid 12) := box27686_28_gram2382_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2382_run0_eq : (box27686_28_gram2380_right.bind (run row27686Orientation.signs 23 0xb265b593b283b571b371b1766175b794b18484a382a3b1935273975395439143b781a4715471a371537143717621)) = box27686_28_gram2382_run0 := by decide +kernel

private theorem box27686_28_gram2382_run : box27686_28_gram2380_right.bind (run row27686Orientation.signs 23 0xb265b593b283b571b371b1766175b794b18484a382a3b1935273975395439143b781a4715471a371537143717621) = box27686_28_gram2382_run0 :=
  box27686_28_gram2382_run0_eq

def box27686_28_gram2382 : Tree 12 := .close 23 0xb265b593b283b571b371b1766175b794b18484a382a3b1935273975395439143b781a4715471a371537143717621
private theorem box27686_28_gram2382_checked : box27686_28_gram2382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2380_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2382_run (by decide +kernel)

def box27686_28_gram2380 : Tree 12 := .split 30 0x8273217387a132a0a9406175b38490a3a273a051762132a0a94084a7a27381732173507353719541534132a087a3a273a07387a175a154a1a471a371 1 7 (-34332709842601) box27686_28_gram2381 box27686_28_gram2382
private theorem box27686_28_gram2380_checked : box27686_28_gram2380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2379_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2380_run box27686_28_gram2380_left_eq box27686_28_gram2380_right_eq box27686_28_gram2381_checked box27686_28_gram2382_checked

private def box27686_28_gram2383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2379_right.bind (run row27686Orientation.signs 32 0x6175b384b1932173762132a084a76175b384a27387a1a05195415031762132a0a273817321735073534132a084a743a787a3a273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram2383_run0 : Option (Grid 12) := box27686_28_gram2383_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2383_run0_eq : (box27686_28_gram2379_right.bind (run row27686Orientation.signs 32 0x6175b384b1932173762132a084a76175b384a27387a1a05195415031762132a0a273817321735073534132a084a743a787a3a273a07387a175a154a1a471a371)) = box27686_28_gram2383_run0 := by decide +kernel

private theorem box27686_28_gram2383_run : box27686_28_gram2379_right.bind (run row27686Orientation.signs 32 0x6175b384b1932173762132a084a76175b384a27387a1a05195415031762132a0a273817321735073534132a084a743a787a3a273a07387a175a154a1a471a371) = box27686_28_gram2383_run0 :=
  box27686_28_gram2383_run0_eq

private def box27686_28_gram2383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2383_run0 0 0 1 7 (-34332709842601) false).map Grid.toRows)
private def box27686_28_gram2383_left : Option (Grid 12) := box27686_28_gram2383_leftRows.map Grid.ofRows
private theorem box27686_28_gram2383_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2383_run0 0 0 1 7 (-34332709842601) false = box27686_28_gram2383_left := by decide +kernel

private def box27686_28_gram2383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2383_run0 0 0 1 7 (-34332709842601) true).map Grid.toRows)
private def box27686_28_gram2383_right : Option (Grid 12) := box27686_28_gram2383_rightRows.map Grid.ofRows
private theorem box27686_28_gram2383_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2383_run0 0 0 1 7 (-34332709842601) true = box27686_28_gram2383_right := by decide +kernel

private def box27686_28_gram2384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2383_left.bind (run row27686Orientation.signs 32 0x86b1862186b998b681b6b17661a56175b79482a3b193a27382732173b162b781967186719731a621762132a098406175b38487a380a3a27381732173a0739143a07275a1a371437170317621))).map Grid.toRows)
private def box27686_28_gram2384_run0 : Option (Grid 12) := box27686_28_gram2384_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2384_run0_eq : (box27686_28_gram2383_left.bind (run row27686Orientation.signs 32 0x86b1862186b998b681b6b17661a56175b79482a3b193a27382732173b162b781967186719731a621762132a098406175b38487a380a3a27381732173a0739143a07275a1a371437170317621)) = box27686_28_gram2384_run0 := by decide +kernel

private def box27686_28_gram2384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2384_run0.bind (run row27686Orientation.signs 6 0x86b1862186b998b681b6b176))).map Grid.toRows)
private def box27686_28_gram2384_run32 : Option (Grid 12) := box27686_28_gram2384_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2384_run32_eq : (box27686_28_gram2384_run0.bind (run row27686Orientation.signs 6 0x86b1862186b998b681b6b176)) = box27686_28_gram2384_run32 := by decide +kernel

private theorem box27686_28_gram2384_run : box27686_28_gram2383_left.bind (run row27686Orientation.signs 38 0x86b1862186b998b681b6b17661a56175b79482a3b193a27382732173b162b781967186719731a621762132a098406175b38487a380a3a27381732173a0739143a07275a1a371437170317621) = box27686_28_gram2384_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b1862186b998b681b6b17661a56175b79482a3b193a27382732173b162b781967186719731a621762132a098406175b38487a380a3a27381732173a0739143a07275a1a371437170317621 box27686_28_gram2384_run0_eq (box27686_28_gram2384_run32_eq)

def box27686_28_gram2384 : Tree 12 := .close 38 0x86b1862186b998b681b6b17661a56175b79482a3b193a27382732173b162b781967186719731a621762132a098406175b38487a380a3a27381732173a0739143a07275a1a371437170317621
private theorem box27686_28_gram2384_checked : box27686_28_gram2384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2383_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2384_run (by decide +kernel)

private def box27686_28_gram2385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2383_right.bind (run row27686Orientation.signs 32 0x763276b16371b761b731763132a063b9b376b176967563756175b794b384b184957484a3b193a273a073975395439143a072b781a4715471a37153714371754170317621))).map Grid.toRows)
private def box27686_28_gram2385_run0 : Option (Grid 12) := box27686_28_gram2385_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2385_run0_eq : (box27686_28_gram2383_right.bind (run row27686Orientation.signs 32 0x763276b16371b761b731763132a063b9b376b176967563756175b794b384b184957484a3b193a273a073975395439143a072b781a4715471a37153714371754170317621)) = box27686_28_gram2385_run0 := by decide +kernel

private def box27686_28_gram2385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2385_run0.bind (run row27686Orientation.signs 2 0x763276b1))).map Grid.toRows)
private def box27686_28_gram2385_run32 : Option (Grid 12) := box27686_28_gram2385_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2385_run32_eq : (box27686_28_gram2385_run0.bind (run row27686Orientation.signs 2 0x763276b1)) = box27686_28_gram2385_run32 := by decide +kernel

private theorem box27686_28_gram2385_run : box27686_28_gram2383_right.bind (run row27686Orientation.signs 34 0x763276b16371b761b731763132a063b9b376b176967563756175b794b384b184957484a3b193a273a073975395439143a072b781a4715471a37153714371754170317621) = box27686_28_gram2385_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x763276b16371b761b731763132a063b9b376b176967563756175b794b384b184957484a3b193a273a073975395439143a072b781a4715471a37153714371754170317621 box27686_28_gram2385_run0_eq (box27686_28_gram2385_run32_eq)

def box27686_28_gram2385 : Tree 12 := .close 34 0x763276b16371b761b731763132a063b9b376b176967563756175b794b384b184957484a3b193a273a073975395439143a072b781a4715471a37153714371754170317621
private theorem box27686_28_gram2385_checked : box27686_28_gram2385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2383_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2385_run (by decide +kernel)

def box27686_28_gram2383 : Tree 12 := .split 32 0x6175b384b1932173762132a084a76175b384a27387a1a05195415031762132a0a273817321735073534132a084a743a787a3a273a07387a175a154a1a471a371 1 7 (-34332709842601) box27686_28_gram2384 box27686_28_gram2385
private theorem box27686_28_gram2383_checked : box27686_28_gram2383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2379_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2383_run box27686_28_gram2383_left_eq box27686_28_gram2383_right_eq box27686_28_gram2384_checked box27686_28_gram2385_checked

def box27686_28_gram2379 : Tree 12 := .split 6 0x403143a7a072a37143717031 1 10 (135870877542342) box27686_28_gram2380 box27686_28_gram2383
private theorem box27686_28_gram2379_checked : box27686_28_gram2379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2371_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2379_run box27686_28_gram2379_left_eq box27686_28_gram2379_right_eq box27686_28_gram2380_checked box27686_28_gram2383_checked

def box27686_28_gram2371 : Tree 12 := .split 1 0x4371 3 7 (50360198565897) box27686_28_gram2372 box27686_28_gram2379
private theorem box27686_28_gram2371_checked : box27686_28_gram2371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2359_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2371_run box27686_28_gram2371_left_eq box27686_28_gram2371_right_eq box27686_28_gram2372_checked box27686_28_gram2379_checked

def box27686_28_gram2359 : Tree 12 := .split 14 0x61a5a653765363523210527321735371321043a775a1a471a3712130 1 7 (-39887057426491) box27686_28_gram2360 box27686_28_gram2371
theorem box27686_28_gram2359_checked : box27686_28_gram2359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2347_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2359_run box27686_28_gram2359_left_eq box27686_28_gram2359_right_eq box27686_28_gram2360_checked box27686_28_gram2371_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
