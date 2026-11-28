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
private def box27686_29_gram2531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2519_right.bind (run row27686Orientation.signs 6 0x321043a775a1a471a3712130))).map Grid.toRows)
private def box27686_29_gram2531_run0 : Option (Grid 12) := box27686_29_gram2531_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2531_run0_eq : (box27686_29_gram2519_right.bind (run row27686Orientation.signs 6 0x321043a775a1a471a3712130)) = box27686_29_gram2531_run0 := by decide +kernel

private theorem box27686_29_gram2531_run : box27686_29_gram2519_right.bind (run row27686Orientation.signs 6 0x321043a775a1a471a3712130) = box27686_29_gram2531_run0 :=
  box27686_29_gram2531_run0_eq

private def box27686_29_gram2531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2531_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2531_left : Option (Grid 12) := box27686_29_gram2531_leftRows.map Grid.ofRows
private theorem box27686_29_gram2531_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2531_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2531_left := by decide +kernel

private def box27686_29_gram2531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2531_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2531_right : Option (Grid 12) := box27686_29_gram2531_rightRows.map Grid.ofRows
private theorem box27686_29_gram2531_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2531_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2531_right := by decide +kernel

private def box27686_29_gram2532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2531_left.bind (run row27686Orientation.signs 7 0x61a5a65376536352527375a15371))).map Grid.toRows)
private def box27686_29_gram2532_run0 : Option (Grid 12) := box27686_29_gram2532_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2532_run0_eq : (box27686_29_gram2531_left.bind (run row27686Orientation.signs 7 0x61a5a65376536352527375a15371)) = box27686_29_gram2532_run0 := by decide +kernel

private theorem box27686_29_gram2532_run : box27686_29_gram2531_left.bind (run row27686Orientation.signs 7 0x61a5a65376536352527375a15371) = box27686_29_gram2532_run0 :=
  box27686_29_gram2532_run0_eq

private def box27686_29_gram2532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2532_run0 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2532_left : Option (Grid 12) := box27686_29_gram2532_leftRows.map Grid.ofRows
private theorem box27686_29_gram2532_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2532_run0 0 0 3 7 (50748420181868) false = box27686_29_gram2532_left := by decide +kernel

private def box27686_29_gram2532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2532_run0 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2532_right : Option (Grid 12) := box27686_29_gram2532_rightRows.map Grid.ofRows
private theorem box27686_29_gram2532_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2532_run0 0 0 3 7 (50748420181868) true = box27686_29_gram2532_right := by decide +kernel

private def box27686_29_gram2533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2532_left.bind (run row27686Orientation.signs 20 0x2173321021733210217332102173321021733210217332102173321087a32173a371537143717031))).map Grid.toRows)
private def box27686_29_gram2533_run0 : Option (Grid 12) := box27686_29_gram2533_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2533_run0_eq : (box27686_29_gram2532_left.bind (run row27686Orientation.signs 20 0x2173321021733210217332102173321021733210217332102173321087a32173a371537143717031)) = box27686_29_gram2533_run0 := by decide +kernel

private theorem box27686_29_gram2533_run : box27686_29_gram2532_left.bind (run row27686Orientation.signs 20 0x2173321021733210217332102173321021733210217332102173321087a32173a371537143717031) = box27686_29_gram2533_run0 :=
  box27686_29_gram2533_run0_eq

private def box27686_29_gram2533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2533_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2533_left : Option (Grid 12) := box27686_29_gram2533_leftRows.map Grid.ofRows
private theorem box27686_29_gram2533_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2533_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2533_left := by decide +kernel

private def box27686_29_gram2533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2533_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2533_right : Option (Grid 12) := box27686_29_gram2533_rightRows.map Grid.ofRows
private theorem box27686_29_gram2533_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2533_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2533_right := by decide +kernel

private def box27686_29_gram2534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2533_left.bind (run row27686Orientation.signs 32 0x7165617475a3649376536453a3827632826132a086b963b996b8b39898b66375a05186217621984086b996b884a798b682a3a273817321738073507387a186219840321086b996b884a798b661a581732173807387a19671705197315031a621862176219840321084a761a582a3a273827381732173807350739143904387a164a182a1537170514031a621321043a764a5617587a3a27381732173507387a175a154a1a471a37176213210))).map Grid.toRows)
private def box27686_29_gram2534_run0 : Option (Grid 12) := box27686_29_gram2534_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2534_run0_eq : (box27686_29_gram2533_left.bind (run row27686Orientation.signs 32 0x7165617475a3649376536453a3827632826132a086b963b996b8b39898b66375a05186217621984086b996b884a798b682a3a273817321738073507387a186219840321086b996b884a798b661a581732173807387a19671705197315031a621862176219840321084a761a582a3a273827381732173807350739143904387a164a182a1537170514031a621321043a764a5617587a3a27381732173507387a175a154a1a471a37176213210)) = box27686_29_gram2534_run0 := by decide +kernel

private def box27686_29_gram2534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2534_run0.bind (run row27686Orientation.signs 32 0x7165617475a3649376536453a3827632826132a086b963b996b8b39898b66375a05186217621984086b996b884a798b682a3a273817321738073507387a186219840321086b996b884a798b661a581732173807387a19671705197315031a621862176219840321084a761a5))).map Grid.toRows)
private def box27686_29_gram2534_run32 : Option (Grid 12) := box27686_29_gram2534_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2534_run32_eq : (box27686_29_gram2534_run0.bind (run row27686Orientation.signs 32 0x7165617475a3649376536453a3827632826132a086b963b996b8b39898b66375a05186217621984086b996b884a798b682a3a273817321738073507387a186219840321086b996b884a798b661a581732173807387a19671705197315031a621862176219840321084a761a5)) = box27686_29_gram2534_run32 := by decide +kernel

private def box27686_29_gram2534_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2534_run32.bind (run row27686Orientation.signs 22 0x7165617475a3649376536453a3827632826132a086b963b996b8b39898b66375a05186217621984086b996b8))).map Grid.toRows)
private def box27686_29_gram2534_run64 : Option (Grid 12) := box27686_29_gram2534_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2534_run64_eq : (box27686_29_gram2534_run32.bind (run row27686Orientation.signs 22 0x7165617475a3649376536453a3827632826132a086b963b996b8b39898b66375a05186217621984086b996b8)) = box27686_29_gram2534_run64 := by decide +kernel

private theorem box27686_29_gram2534_run : box27686_29_gram2533_left.bind (run row27686Orientation.signs 86 0x7165617475a3649376536453a3827632826132a086b963b996b8b39898b66375a05186217621984086b996b884a798b682a3a273817321738073507387a186219840321086b996b884a798b661a581732173807387a19671705197315031a621862176219840321084a761a582a3a273827381732173807350739143904387a164a182a1537170514031a621321043a764a5617587a3a27381732173507387a175a154a1a471a37176213210) = box27686_29_gram2534_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x7165617475a3649376536453a3827632826132a086b963b996b8b39898b66375a05186217621984086b996b884a798b682a3a273817321738073507387a186219840321086b996b884a798b661a581732173807387a19671705197315031a621862176219840321084a761a582a3a273827381732173807350739143904387a164a182a1537170514031a621321043a764a5617587a3a27381732173507387a175a154a1a471a37176213210 box27686_29_gram2534_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x7165617475a3649376536453a3827632826132a086b963b996b8b39898b66375a05186217621984086b996b884a798b682a3a273817321738073507387a186219840321086b996b884a798b661a581732173807387a19671705197315031a621862176219840321084a761a5 box27686_29_gram2534_run32_eq (box27686_29_gram2534_run64_eq))

def box27686_29_gram2534 : Tree 12 := .close 86 0x7165617475a3649376536453a3827632826132a086b963b996b8b39898b66375a05186217621984086b996b884a798b682a3a273817321738073507387a186219840321086b996b884a798b661a581732173807387a19671705197315031a621862176219840321084a761a582a3a273827381732173807350739143904387a164a182a1537170514031a621321043a764a5617587a3a27381732173507387a175a154a1a471a37176213210
private theorem box27686_29_gram2534_checked : box27686_29_gram2534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2533_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2534_run (by decide +kernel)

private def box27686_29_gram2535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2533_right.bind (run row27686Orientation.signs 13 0x217332a06175a273a051503153714031507387a175a1a3717621))).map Grid.toRows)
private def box27686_29_gram2535_run0 : Option (Grid 12) := box27686_29_gram2535_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2535_run0_eq : (box27686_29_gram2533_right.bind (run row27686Orientation.signs 13 0x217332a06175a273a051503153714031507387a175a1a3717621)) = box27686_29_gram2535_run0 := by decide +kernel

private theorem box27686_29_gram2535_run : box27686_29_gram2533_right.bind (run row27686Orientation.signs 13 0x217332a06175a273a051503153714031507387a175a1a3717621) = box27686_29_gram2535_run0 :=
  box27686_29_gram2535_run0_eq

private def box27686_29_gram2535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2535_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2535_left : Option (Grid 12) := box27686_29_gram2535_leftRows.map Grid.ofRows
private theorem box27686_29_gram2535_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2535_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2535_left := by decide +kernel

private def box27686_29_gram2535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2535_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2535_right : Option (Grid 12) := box27686_29_gram2535_rightRows.map Grid.ofRows
private theorem box27686_29_gram2535_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2535_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2535_right := by decide +kernel

private def box27686_29_gram2536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2535_left.bind (run row27686Orientation.signs 22 0x96b898b698739671867197317621984084a781a7617587a380a3217380739143904375a1a471a37143717621))).map Grid.toRows)
private def box27686_29_gram2536_run0 : Option (Grid 12) := box27686_29_gram2536_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2536_run0_eq : (box27686_29_gram2535_left.bind (run row27686Orientation.signs 22 0x96b898b698739671867197317621984084a781a7617587a380a3217380739143904375a1a471a37143717621)) = box27686_29_gram2536_run0 := by decide +kernel

private theorem box27686_29_gram2536_run : box27686_29_gram2535_left.bind (run row27686Orientation.signs 22 0x96b898b698739671867197317621984084a781a7617587a380a3217380739143904375a1a471a37143717621) = box27686_29_gram2536_run0 :=
  box27686_29_gram2536_run0_eq

def box27686_29_gram2536 : Tree 12 := .close 22 0x96b898b698739671867197317621984084a781a7617587a380a3217380739143904375a1a471a37143717621
private theorem box27686_29_gram2536_checked : box27686_29_gram2536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2535_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2536_run (by decide +kernel)

private def box27686_29_gram2537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2535_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b193b7928621762186b998b6b296b794b38492a3827381732173b16282a196718671973132a0a940984084a7617587a380a3a2732173a0739143a07287a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_29_gram2537_run0 : Option (Grid 12) := box27686_29_gram2537_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2537_run0_eq : (box27686_29_gram2535_right.bind (run row27686Orientation.signs 32 0x81b6b1766175b193b7928621762186b998b6b296b794b38492a3827381732173b16282a196718671973132a0a940984084a7617587a380a3a2732173a0739143a07287a175a1a471a371437170317621)) = box27686_29_gram2537_run0 := by decide +kernel

private def box27686_29_gram2537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2537_run0.bind (run row27686Orientation.signs 8 0x81b6b1766175b193b7928621762186b9))).map Grid.toRows)
private def box27686_29_gram2537_run32 : Option (Grid 12) := box27686_29_gram2537_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2537_run32_eq : (box27686_29_gram2537_run0.bind (run row27686Orientation.signs 8 0x81b6b1766175b193b7928621762186b9)) = box27686_29_gram2537_run32 := by decide +kernel

private theorem box27686_29_gram2537_run : box27686_29_gram2535_right.bind (run row27686Orientation.signs 40 0x81b6b1766175b193b7928621762186b998b6b296b794b38492a3827381732173b16282a196718671973132a0a940984084a7617587a380a3a2732173a0739143a07287a175a1a471a371437170317621) = box27686_29_gram2537_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x81b6b1766175b193b7928621762186b998b6b296b794b38492a3827381732173b16282a196718671973132a0a940984084a7617587a380a3a2732173a0739143a07287a175a1a471a371437170317621 box27686_29_gram2537_run0_eq (box27686_29_gram2537_run32_eq)

def box27686_29_gram2537 : Tree 12 := .close 40 0x81b6b1766175b193b7928621762186b998b6b296b794b38492a3827381732173b16282a196718671973132a0a940984084a7617587a380a3a2732173a0739143a07287a175a1a471a371437170317621
private theorem box27686_29_gram2537_checked : box27686_29_gram2537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2535_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2537_run (by decide +kernel)

def box27686_29_gram2535 : Tree 12 := .split 13 0x217332a06175a273a051503153714031507387a175a1a3717621 1 7 (-45873244227345) box27686_29_gram2536 box27686_29_gram2537
private theorem box27686_29_gram2535_checked : box27686_29_gram2535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2533_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2535_run box27686_29_gram2535_left_eq box27686_29_gram2535_right_eq box27686_29_gram2536_checked box27686_29_gram2537_checked

def box27686_29_gram2533 : Tree 12 := .split 20 0x2173321021733210217332102173321021733210217332102173321087a32173a371537143717031 1 10 (136203488554297) box27686_29_gram2534 box27686_29_gram2535
private theorem box27686_29_gram2533_checked : box27686_29_gram2533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2532_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2533_run box27686_29_gram2533_left_eq box27686_29_gram2533_right_eq box27686_29_gram2534_checked box27686_29_gram2535_checked

private def box27686_29_gram2538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2532_right.bind (run row27686Orientation.signs 15 0x76216175762132a0a273217332a0a27332102173a073a072a37143717031))).map Grid.toRows)
private def box27686_29_gram2538_run0 : Option (Grid 12) := box27686_29_gram2538_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2538_run0_eq : (box27686_29_gram2532_right.bind (run row27686Orientation.signs 15 0x76216175762132a0a273217332a0a27332102173a073a072a37143717031)) = box27686_29_gram2538_run0 := by decide +kernel

private theorem box27686_29_gram2538_run : box27686_29_gram2532_right.bind (run row27686Orientation.signs 15 0x76216175762132a0a273217332a0a27332102173a073a072a37143717031) = box27686_29_gram2538_run0 :=
  box27686_29_gram2538_run0_eq

private def box27686_29_gram2538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2538_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2538_left : Option (Grid 12) := box27686_29_gram2538_leftRows.map Grid.ofRows
private theorem box27686_29_gram2538_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2538_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2538_left := by decide +kernel

private def box27686_29_gram2538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2538_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2538_right : Option (Grid 12) := box27686_29_gram2538_rightRows.map Grid.ofRows
private theorem box27686_29_gram2538_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2538_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2538_right := by decide +kernel

private def box27686_29_gram2539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2538_left.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b6605296716471a62186217621a940984086b996b884a798b6617582a3a273527381732173a073807387a182a196717051973150318621762132a0984082a3a273827381732173a073807350739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2539_run0 : Option (Grid 12) := box27686_29_gram2539_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2539_run0_eq : (box27686_29_gram2538_left.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b6605296716471a62186217621a940984086b996b884a798b6617582a3a273527381732173a073807387a182a196717051973150318621762132a0984082a3a273827381732173a073807350739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371)) = box27686_29_gram2539_run0 := by decide +kernel

private def box27686_29_gram2539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2539_run0.bind (run row27686Orientation.signs 31 0x6431649063b960a996b8b39898b6605296716471a62186217621a940984086b996b884a798b6617582a3a273527381732173a073807387a182a196717051))).map Grid.toRows)
private def box27686_29_gram2539_run32 : Option (Grid 12) := box27686_29_gram2539_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2539_run32_eq : (box27686_29_gram2539_run0.bind (run row27686Orientation.signs 31 0x6431649063b960a996b8b39898b6605296716471a62186217621a940984086b996b884a798b6617582a3a273527381732173a073807387a182a196717051)) = box27686_29_gram2539_run32 := by decide +kernel

private theorem box27686_29_gram2539_run : box27686_29_gram2538_left.bind (run row27686Orientation.signs 63 0x6431649063b960a996b8b39898b6605296716471a62186217621a940984086b996b884a798b6617582a3a273527381732173a073807387a182a196717051973150318621762132a0984082a3a273827381732173a073807350739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371) = box27686_29_gram2539_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x6431649063b960a996b8b39898b6605296716471a62186217621a940984086b996b884a798b6617582a3a273527381732173a073807387a182a196717051973150318621762132a0984082a3a273827381732173a073807350739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371 box27686_29_gram2539_run0_eq (box27686_29_gram2539_run32_eq)

def box27686_29_gram2539 : Tree 12 := .close 63 0x6431649063b960a996b8b39898b6605296716471a62186217621a940984086b996b884a798b6617582a3a273527381732173a073807387a182a196717051973150318621762132a0984082a3a273827381732173a073807350739143904353717051403132a084a743a7617587a3a273a073507387a175a182a1a471a371
private theorem box27686_29_gram2539_checked : box27686_29_gram2539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2538_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2539_run (by decide +kernel)

private def box27686_29_gram2540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2538_right.bind (run row27686Orientation.signs 18 0x32a0a27381732173a0737051403132a043a7617587a3a273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_29_gram2540_run0 : Option (Grid 12) := box27686_29_gram2540_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2540_run0_eq : (box27686_29_gram2538_right.bind (run row27686Orientation.signs 18 0x32a0a27381732173a0737051403132a043a7617587a3a273a073507387a175a1a471a371)) = box27686_29_gram2540_run0 := by decide +kernel

private theorem box27686_29_gram2540_run : box27686_29_gram2538_right.bind (run row27686Orientation.signs 18 0x32a0a27381732173a0737051403132a043a7617587a3a273a073507387a175a1a471a371) = box27686_29_gram2540_run0 :=
  box27686_29_gram2540_run0_eq

private def box27686_29_gram2540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2540_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2540_left : Option (Grid 12) := box27686_29_gram2540_leftRows.map Grid.ofRows
private theorem box27686_29_gram2540_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2540_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2540_left := by decide +kernel

private def box27686_29_gram2540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2540_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2540_right : Option (Grid 12) := box27686_29_gram2540_rightRows.map Grid.ofRows
private theorem box27686_29_gram2540_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2540_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2540_right := by decide +kernel

private def box27686_29_gram2541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2540_left.bind (run row27686Orientation.signs 17 0x96b898b698739671867197317621984084a781a787a380a321739143a471a3714371))).map Grid.toRows)
private def box27686_29_gram2541_run0 : Option (Grid 12) := box27686_29_gram2541_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2541_run0_eq : (box27686_29_gram2540_left.bind (run row27686Orientation.signs 17 0x96b898b698739671867197317621984084a781a787a380a321739143a471a3714371)) = box27686_29_gram2541_run0 := by decide +kernel

private theorem box27686_29_gram2541_run : box27686_29_gram2540_left.bind (run row27686Orientation.signs 17 0x96b898b698739671867197317621984084a781a787a380a321739143a471a3714371) = box27686_29_gram2541_run0 :=
  box27686_29_gram2541_run0_eq

def box27686_29_gram2541 : Tree 12 := .close 17 0x96b898b698739671867197317621984084a781a787a380a321739143a471a3714371
private theorem box27686_29_gram2541_checked : box27686_29_gram2541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2540_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2541_run (by decide +kernel)

private def box27686_29_gram2542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2540_right.bind (run row27686Orientation.signs 25 0x86b996b898b69671867197317621984084a781a7617587a380a32173a07380739143904387a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_29_gram2542_run0 : Option (Grid 12) := box27686_29_gram2542_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2542_run0_eq : (box27686_29_gram2540_right.bind (run row27686Orientation.signs 25 0x86b996b898b69671867197317621984084a781a7617587a380a32173a07380739143904387a175a1a471a371437170317621)) = box27686_29_gram2542_run0 := by decide +kernel

private theorem box27686_29_gram2542_run : box27686_29_gram2540_right.bind (run row27686Orientation.signs 25 0x86b996b898b69671867197317621984084a781a7617587a380a32173a07380739143904387a175a1a471a371437170317621) = box27686_29_gram2542_run0 :=
  box27686_29_gram2542_run0_eq

def box27686_29_gram2542 : Tree 12 := .close 25 0x86b996b898b69671867197317621984084a781a7617587a380a32173a07380739143904387a175a1a471a371437170317621
private theorem box27686_29_gram2542_checked : box27686_29_gram2542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2540_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2542_run (by decide +kernel)

def box27686_29_gram2540 : Tree 12 := .split 18 0x32a0a27381732173a0737051403132a043a7617587a3a273a073507387a175a1a471a371 1 7 (-45873244227345) box27686_29_gram2541 box27686_29_gram2542
private theorem box27686_29_gram2540_checked : box27686_29_gram2540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2538_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2540_run box27686_29_gram2540_left_eq box27686_29_gram2540_right_eq box27686_29_gram2541_checked box27686_29_gram2542_checked

def box27686_29_gram2538 : Tree 12 := .split 15 0x76216175762132a0a273217332a0a27332102173a073a072a37143717031 1 10 (136203488554297) box27686_29_gram2539 box27686_29_gram2540
private theorem box27686_29_gram2538_checked : box27686_29_gram2538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2532_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2538_run box27686_29_gram2538_left_eq box27686_29_gram2538_right_eq box27686_29_gram2539_checked box27686_29_gram2540_checked

def box27686_29_gram2532 : Tree 12 := .split 7 0x61a5a65376536352527375a15371 3 7 (50748420181868) box27686_29_gram2533 box27686_29_gram2538
private theorem box27686_29_gram2532_checked : box27686_29_gram2532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2531_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2532_run box27686_29_gram2532_left_eq box27686_29_gram2532_right_eq box27686_29_gram2533_checked box27686_29_gram2538_checked

private def box27686_29_gram2543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2531_right.bind (run row27686Orientation.signs 9 0x61522130321052732173765375a153714371))).map Grid.toRows)
private def box27686_29_gram2543_run0 : Option (Grid 12) := box27686_29_gram2543_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2543_run0_eq : (box27686_29_gram2531_right.bind (run row27686Orientation.signs 9 0x61522130321052732173765375a153714371)) = box27686_29_gram2543_run0 := by decide +kernel

private theorem box27686_29_gram2543_run : box27686_29_gram2531_right.bind (run row27686Orientation.signs 9 0x61522130321052732173765375a153714371) = box27686_29_gram2543_run0 :=
  box27686_29_gram2543_run0_eq

private def box27686_29_gram2543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2543_run0 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2543_left : Option (Grid 12) := box27686_29_gram2543_leftRows.map Grid.ofRows
private theorem box27686_29_gram2543_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2543_run0 0 0 3 7 (50748420181868) false = box27686_29_gram2543_left := by decide +kernel

private def box27686_29_gram2543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2543_run0 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2543_right : Option (Grid 12) := box27686_29_gram2543_rightRows.map Grid.ofRows
private theorem box27686_29_gram2543_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2543_run0 0 0 3 7 (50748420181868) true = box27686_29_gram2543_right := by decide +kernel

private def box27686_29_gram2544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2543_left.bind (run row27686Orientation.signs 5 0x403143a7a072a3717031))).map Grid.toRows)
private def box27686_29_gram2544_run0 : Option (Grid 12) := box27686_29_gram2544_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2544_run0_eq : (box27686_29_gram2543_left.bind (run row27686Orientation.signs 5 0x403143a7a072a3717031)) = box27686_29_gram2544_run0 := by decide +kernel

private theorem box27686_29_gram2544_run : box27686_29_gram2543_left.bind (run row27686Orientation.signs 5 0x403143a7a072a3717031) = box27686_29_gram2544_run0 :=
  box27686_29_gram2544_run0_eq

private def box27686_29_gram2544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2544_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2544_left : Option (Grid 12) := box27686_29_gram2544_leftRows.map Grid.ofRows
private theorem box27686_29_gram2544_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2544_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2544_left := by decide +kernel

private def box27686_29_gram2544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2544_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2544_right : Option (Grid 12) := box27686_29_gram2544_rightRows.map Grid.ofRows
private theorem box27686_29_gram2544_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2544_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2544_right := by decide +kernel

private def box27686_29_gram2545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2544_left.bind (run row27686Orientation.signs 19 0x6175b384762184a7217387a132108173217395415341321087a3217387a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2545_run0 : Option (Grid 12) := box27686_29_gram2545_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2545_run0_eq : (box27686_29_gram2544_left.bind (run row27686Orientation.signs 19 0x6175b384762184a7217387a132108173217395415341321087a3217387a175a154a1a471a371)) = box27686_29_gram2545_run0 := by decide +kernel

private theorem box27686_29_gram2545_run : box27686_29_gram2544_left.bind (run row27686Orientation.signs 19 0x6175b384762184a7217387a132108173217395415341321087a3217387a175a154a1a471a371) = box27686_29_gram2545_run0 :=
  box27686_29_gram2545_run0_eq

private def box27686_29_gram2545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2545_run0 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram2545_left : Option (Grid 12) := box27686_29_gram2545_leftRows.map Grid.ofRows
private theorem box27686_29_gram2545_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2545_run0 0 0 1 7 (-34842497851675) false = box27686_29_gram2545_left := by decide +kernel

private def box27686_29_gram2545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2545_run0 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram2545_right : Option (Grid 12) := box27686_29_gram2545_rightRows.map Grid.ofRows
private theorem box27686_29_gram2545_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2545_run0 0 0 1 7 (-34842497851675) true = box27686_29_gram2545_right := by decide +kernel

private def box27686_29_gram2546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2545_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6617582a3a27382738173217387a1967186719731762132a0984084a781a7617587a380a3a2732173a073807391439043a07275a1a371437170317621))).map Grid.toRows)
private def box27686_29_gram2546_run0 : Option (Grid 12) := box27686_29_gram2546_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2546_run0_eq : (box27686_29_gram2545_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6617582a3a27382738173217387a1967186719731762132a0984084a781a7617587a380a3a2732173a073807391439043a07275a1a371437170317621)) = box27686_29_gram2546_run0 := by decide +kernel

private def box27686_29_gram2546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2546_run0.bind (run row27686Orientation.signs 2 0x862186b9))).map Grid.toRows)
private def box27686_29_gram2546_run32 : Option (Grid 12) := box27686_29_gram2546_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2546_run32_eq : (box27686_29_gram2546_run0.bind (run row27686Orientation.signs 2 0x862186b9)) = box27686_29_gram2546_run32 := by decide +kernel

private theorem box27686_29_gram2546_run : box27686_29_gram2545_left.bind (run row27686Orientation.signs 34 0x862186b996b898b6617582a3a27382738173217387a1967186719731762132a0984084a781a7617587a380a3a2732173a073807391439043a07275a1a371437170317621) = box27686_29_gram2546_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x862186b996b898b6617582a3a27382738173217387a1967186719731762132a0984084a781a7617587a380a3a2732173a073807391439043a07275a1a371437170317621 box27686_29_gram2546_run0_eq (box27686_29_gram2546_run32_eq)

def box27686_29_gram2546 : Tree 12 := .close 34 0x862186b996b898b6617582a3a27382738173217387a1967186719731762132a0984084a781a7617587a380a3a2732173a073807391439043a07275a1a371437170317621
private theorem box27686_29_gram2546_checked : box27686_29_gram2546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2545_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2546_run (by decide +kernel)

private def box27686_29_gram2547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2545_right.bind (run row27686Orientation.signs 27 0xb265b593b28382735273b571b3715371b1766175b794b184957487a384a3b19397539543914375a1b781a4715471a371537143717621))).map Grid.toRows)
private def box27686_29_gram2547_run0 : Option (Grid 12) := box27686_29_gram2547_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2547_run0_eq : (box27686_29_gram2545_right.bind (run row27686Orientation.signs 27 0xb265b593b28382735273b571b3715371b1766175b794b184957487a384a3b19397539543914375a1b781a4715471a371537143717621)) = box27686_29_gram2547_run0 := by decide +kernel

private theorem box27686_29_gram2547_run : box27686_29_gram2545_right.bind (run row27686Orientation.signs 27 0xb265b593b28382735273b571b3715371b1766175b794b184957487a384a3b19397539543914375a1b781a4715471a371537143717621) = box27686_29_gram2547_run0 :=
  box27686_29_gram2547_run0_eq

def box27686_29_gram2547 : Tree 12 := .close 27 0xb265b593b28382735273b571b3715371b1766175b794b184957487a384a3b19397539543914375a1b781a4715471a371537143717621
private theorem box27686_29_gram2547_checked : box27686_29_gram2547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2545_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2547_run (by decide +kernel)

def box27686_29_gram2545 : Tree 12 := .split 19 0x6175b384762184a7217387a132108173217395415341321087a3217387a175a154a1a471a371 1 7 (-34842497851675) box27686_29_gram2546 box27686_29_gram2547
private theorem box27686_29_gram2545_checked : box27686_29_gram2545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2544_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2545_run box27686_29_gram2545_left_eq box27686_29_gram2545_right_eq box27686_29_gram2546_checked box27686_29_gram2547_checked

private def box27686_29_gram2548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2544_right.bind (run row27686Orientation.signs 32 0x6175b384b184b493b193827381732173762132a084a76175b794b384a273217387a182a1a05197315031762132a081732173507391435341a03132a084a743a787a3b783a27387a175a154a1a471a371a0313210))).map Grid.toRows)
private def box27686_29_gram2548_run0 : Option (Grid 12) := box27686_29_gram2548_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2548_run0_eq : (box27686_29_gram2544_right.bind (run row27686Orientation.signs 32 0x6175b384b184b493b193827381732173762132a084a76175b794b384a273217387a182a1a05197315031762132a081732173507391435341a03132a084a743a787a3b783a27387a175a154a1a471a371a0313210)) = box27686_29_gram2548_run0 := by decide +kernel

private def box27686_29_gram2548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2548_run0.bind (run row27686Orientation.signs 10 0x6175b384b184b493b193827381732173762132a0))).map Grid.toRows)
private def box27686_29_gram2548_run32 : Option (Grid 12) := box27686_29_gram2548_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2548_run32_eq : (box27686_29_gram2548_run0.bind (run row27686Orientation.signs 10 0x6175b384b184b493b193827381732173762132a0)) = box27686_29_gram2548_run32 := by decide +kernel

private theorem box27686_29_gram2548_run : box27686_29_gram2544_right.bind (run row27686Orientation.signs 42 0x6175b384b184b493b193827381732173762132a084a76175b794b384a273217387a182a1a05197315031762132a081732173507391435341a03132a084a743a787a3b783a27387a175a154a1a471a371a0313210) = box27686_29_gram2548_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x6175b384b184b493b193827381732173762132a084a76175b794b384a273217387a182a1a05197315031762132a081732173507391435341a03132a084a743a787a3b783a27387a175a154a1a471a371a0313210 box27686_29_gram2548_run0_eq (box27686_29_gram2548_run32_eq)

private def box27686_29_gram2548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2548_run32 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram2548_left : Option (Grid 12) := box27686_29_gram2548_leftRows.map Grid.ofRows
private theorem box27686_29_gram2548_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2548_run32 0 0 1 7 (-34842497851675) false = box27686_29_gram2548_left := by decide +kernel

private def box27686_29_gram2548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2548_run32 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram2548_right : Option (Grid 12) := box27686_29_gram2548_rightRows.map Grid.ofRows
private theorem box27686_29_gram2548_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2548_run32 0 0 1 7 (-34842497851675) true = box27686_29_gram2548_right := by decide +kernel

private def box27686_29_gram2549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2548_left.bind (run row27686Orientation.signs 23 0xb753b562b2815371b271b7617621b176b1756175b794b193527381732173914375a1b781b5715371437197317621))).map Grid.toRows)
private def box27686_29_gram2549_run0 : Option (Grid 12) := box27686_29_gram2549_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2549_run0_eq : (box27686_29_gram2548_left.bind (run row27686Orientation.signs 23 0xb753b562b2815371b271b7617621b176b1756175b794b193527381732173914375a1b781b5715371437197317621)) = box27686_29_gram2549_run0 := by decide +kernel

private theorem box27686_29_gram2549_run : box27686_29_gram2548_left.bind (run row27686Orientation.signs 23 0xb753b562b2815371b271b7617621b176b1756175b794b193527381732173914375a1b781b5715371437197317621) = box27686_29_gram2549_run0 :=
  box27686_29_gram2549_run0_eq

def box27686_29_gram2549 : Tree 12 := .close 23 0xb753b562b2815371b271b7617621b176b1756175b794b193527381732173914375a1b781b5715371437197317621
private theorem box27686_29_gram2549_checked : box27686_29_gram2549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2548_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2549_run (by decide +kernel)

private def box27686_29_gram2550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2548_right.bind (run row27686Orientation.signs 27 0x763276b1b781b761762132a063b9b376b17696756175b794b3849574b493b193974395439143a0728432637143714271754170317621))).map Grid.toRows)
private def box27686_29_gram2550_run0 : Option (Grid 12) := box27686_29_gram2550_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2550_run0_eq : (box27686_29_gram2548_right.bind (run row27686Orientation.signs 27 0x763276b1b781b761762132a063b9b376b17696756175b794b3849574b493b193974395439143a0728432637143714271754170317621)) = box27686_29_gram2550_run0 := by decide +kernel

private theorem box27686_29_gram2550_run : box27686_29_gram2548_right.bind (run row27686Orientation.signs 27 0x763276b1b781b761762132a063b9b376b17696756175b794b3849574b493b193974395439143a0728432637143714271754170317621) = box27686_29_gram2550_run0 :=
  box27686_29_gram2550_run0_eq

def box27686_29_gram2550 : Tree 12 := .close 27 0x763276b1b781b761762132a063b9b376b17696756175b794b3849574b493b193974395439143a0728432637143714271754170317621
private theorem box27686_29_gram2550_checked : box27686_29_gram2550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2548_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2550_run (by decide +kernel)

def box27686_29_gram2548 : Tree 12 := .split 42 0x6175b384b184b493b193827381732173762132a084a76175b794b384a273217387a182a1a05197315031762132a081732173507391435341a03132a084a743a787a3b783a27387a175a154a1a471a371a0313210 1 7 (-34842497851675) box27686_29_gram2549 box27686_29_gram2550
private theorem box27686_29_gram2548_checked : box27686_29_gram2548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2544_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2548_run box27686_29_gram2548_left_eq box27686_29_gram2548_right_eq box27686_29_gram2549_checked box27686_29_gram2550_checked

def box27686_29_gram2544 : Tree 12 := .split 5 0x403143a7a072a3717031 1 10 (136203488554297) box27686_29_gram2545 box27686_29_gram2548
private theorem box27686_29_gram2544_checked : box27686_29_gram2544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2543_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2544_run box27686_29_gram2544_left_eq box27686_29_gram2544_right_eq box27686_29_gram2545_checked box27686_29_gram2548_checked

private def box27686_29_gram2551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2543_right.bind (run row27686Orientation.signs 5 0x403143a7a072a3717031))).map Grid.toRows)
private def box27686_29_gram2551_run0 : Option (Grid 12) := box27686_29_gram2551_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2551_run0_eq : (box27686_29_gram2543_right.bind (run row27686Orientation.signs 5 0x403143a7a072a3717031)) = box27686_29_gram2551_run0 := by decide +kernel

private theorem box27686_29_gram2551_run : box27686_29_gram2543_right.bind (run row27686Orientation.signs 5 0x403143a7a072a3717031) = box27686_29_gram2551_run0 :=
  box27686_29_gram2551_run0_eq

private def box27686_29_gram2551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2551_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2551_left : Option (Grid 12) := box27686_29_gram2551_leftRows.map Grid.ofRows
private theorem box27686_29_gram2551_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2551_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2551_left := by decide +kernel

private def box27686_29_gram2551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2551_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2551_right : Option (Grid 12) := box27686_29_gram2551_rightRows.map Grid.ofRows
private theorem box27686_29_gram2551_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2551_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2551_right := by decide +kernel

private def box27686_29_gram2552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2551_left.bind (run row27686Orientation.signs 16 0x6175b384762182732173954132a084a787a3a273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2552_run0 : Option (Grid 12) := box27686_29_gram2552_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2552_run0_eq : (box27686_29_gram2551_left.bind (run row27686Orientation.signs 16 0x6175b384762182732173954132a084a787a3a273a07387a175a154a1a471a371)) = box27686_29_gram2552_run0 := by decide +kernel

private theorem box27686_29_gram2552_run : box27686_29_gram2551_left.bind (run row27686Orientation.signs 16 0x6175b384762182732173954132a084a787a3a273a07387a175a154a1a471a371) = box27686_29_gram2552_run0 :=
  box27686_29_gram2552_run0_eq

private def box27686_29_gram2552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2552_run0 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram2552_left : Option (Grid 12) := box27686_29_gram2552_leftRows.map Grid.ofRows
private theorem box27686_29_gram2552_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2552_run0 0 0 1 7 (-34842497851675) false = box27686_29_gram2552_left := by decide +kernel

private def box27686_29_gram2552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2552_run0 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram2552_right : Option (Grid 12) := box27686_29_gram2552_rightRows.map Grid.ofRows
private theorem box27686_29_gram2552_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2552_run0 0 0 1 7 (-34842497851675) true = box27686_29_gram2552_right := by decide +kernel

private def box27686_29_gram2553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2552_left.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a3a2732173a073807391439043a371437170317621))).map Grid.toRows)
private def box27686_29_gram2553_run0 : Option (Grid 12) := box27686_29_gram2553_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2553_run0_eq : (box27686_29_gram2552_left.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a3a2732173a073807391439043a371437170317621)) = box27686_29_gram2553_run0 := by decide +kernel

private theorem box27686_29_gram2553_run : box27686_29_gram2552_left.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a3a2732173a073807391439043a371437170317621) = box27686_29_gram2553_run0 :=
  box27686_29_gram2553_run0_eq

def box27686_29_gram2553 : Tree 12 := .close 27 0x63b996b8b39898b6637596715371973186217621984084a781a7617587a382a380a3a2732173a073807391439043a371437170317621
private theorem box27686_29_gram2553_checked : box27686_29_gram2553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2552_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2553_run (by decide +kernel)

private def box27686_29_gram2554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2552_right.bind (run row27686Orientation.signs 29 0xb265b593b283527382a1b571b37195415341b1766175b794b18484a382a3b193a273217397539543914375a1b781a4715471a371537143717621))).map Grid.toRows)
private def box27686_29_gram2554_run0 : Option (Grid 12) := box27686_29_gram2554_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2554_run0_eq : (box27686_29_gram2552_right.bind (run row27686Orientation.signs 29 0xb265b593b283527382a1b571b37195415341b1766175b794b18484a382a3b193a273217397539543914375a1b781a4715471a371537143717621)) = box27686_29_gram2554_run0 := by decide +kernel

private theorem box27686_29_gram2554_run : box27686_29_gram2552_right.bind (run row27686Orientation.signs 29 0xb265b593b283527382a1b571b37195415341b1766175b794b18484a382a3b193a273217397539543914375a1b781a4715471a371537143717621) = box27686_29_gram2554_run0 :=
  box27686_29_gram2554_run0_eq

def box27686_29_gram2554 : Tree 12 := .close 29 0xb265b593b283527382a1b571b37195415341b1766175b794b18484a382a3b193a273217397539543914375a1b781a4715471a371537143717621
private theorem box27686_29_gram2554_checked : box27686_29_gram2554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2552_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2554_run (by decide +kernel)

def box27686_29_gram2552 : Tree 12 := .split 16 0x6175b384762182732173954132a084a787a3a273a07387a175a154a1a471a371 1 7 (-34842497851675) box27686_29_gram2553 box27686_29_gram2554
private theorem box27686_29_gram2552_checked : box27686_29_gram2552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2551_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2552_run box27686_29_gram2552_left_eq box27686_29_gram2552_right_eq box27686_29_gram2553_checked box27686_29_gram2554_checked

private def box27686_29_gram2555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2551_right.bind (run row27686Orientation.signs 32 0x32a0a94084a76175b38490a3a273217387a1762132a0a94084a76175a2738173217387a1a05195415031762132a0a27381732173507387a15341403132a043a787a3a27375a154a1a471a371a031))).map Grid.toRows)
private def box27686_29_gram2555_run0 : Option (Grid 12) := box27686_29_gram2555_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2555_run0_eq : (box27686_29_gram2551_right.bind (run row27686Orientation.signs 32 0x32a0a94084a76175b38490a3a273217387a1762132a0a94084a76175a2738173217387a1a05195415031762132a0a27381732173507387a15341403132a043a787a3a27375a154a1a471a371a031)) = box27686_29_gram2555_run0 := by decide +kernel

private def box27686_29_gram2555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2555_run0.bind (run row27686Orientation.signs 7 0x32a0a94084a76175b38490a3a273))).map Grid.toRows)
private def box27686_29_gram2555_run32 : Option (Grid 12) := box27686_29_gram2555_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2555_run32_eq : (box27686_29_gram2555_run0.bind (run row27686Orientation.signs 7 0x32a0a94084a76175b38490a3a273)) = box27686_29_gram2555_run32 := by decide +kernel

private theorem box27686_29_gram2555_run : box27686_29_gram2551_right.bind (run row27686Orientation.signs 39 0x32a0a94084a76175b38490a3a273217387a1762132a0a94084a76175a2738173217387a1a05195415031762132a0a27381732173507387a15341403132a043a787a3a27375a154a1a471a371a031) = box27686_29_gram2555_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x32a0a94084a76175b38490a3a273217387a1762132a0a94084a76175a2738173217387a1a05195415031762132a0a27381732173507387a15341403132a043a787a3a27375a154a1a471a371a031 box27686_29_gram2555_run0_eq (box27686_29_gram2555_run32_eq)

private def box27686_29_gram2555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2555_run32 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram2555_left : Option (Grid 12) := box27686_29_gram2555_leftRows.map Grid.ofRows
private theorem box27686_29_gram2555_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2555_run32 0 0 1 7 (-34842497851675) false = box27686_29_gram2555_left := by decide +kernel

private def box27686_29_gram2555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2555_run32 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram2555_right : Option (Grid 12) := box27686_29_gram2555_rightRows.map Grid.ofRows
private theorem box27686_29_gram2555_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2555_run32 0 0 1 7 (-34842497851675) true = box27686_29_gram2555_right := by decide +kernel

private def box27686_29_gram2556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2555_left.bind (run row27686Orientation.signs 32 0xb732b781b371b761b261b296b17661a56175b794b19381732173b162b78196719731a621762192a032a0a9406175b38487a390a3b493b193a2732173a073975395439143a07275a1a3715371437170317621))).map Grid.toRows)
private def box27686_29_gram2556_run0 : Option (Grid 12) := box27686_29_gram2556_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2556_run0_eq : (box27686_29_gram2555_left.bind (run row27686Orientation.signs 32 0xb732b781b371b761b261b296b17661a56175b794b19381732173b162b78196719731a621762192a032a0a9406175b38487a390a3b493b193a2732173a073975395439143a07275a1a3715371437170317621)) = box27686_29_gram2556_run0 := by decide +kernel

private def box27686_29_gram2556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2556_run0.bind (run row27686Orientation.signs 9 0xb732b781b371b761b261b296b17661a56175))).map Grid.toRows)
private def box27686_29_gram2556_run32 : Option (Grid 12) := box27686_29_gram2556_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2556_run32_eq : (box27686_29_gram2556_run0.bind (run row27686Orientation.signs 9 0xb732b781b371b761b261b296b17661a56175)) = box27686_29_gram2556_run32 := by decide +kernel

private theorem box27686_29_gram2556_run : box27686_29_gram2555_left.bind (run row27686Orientation.signs 41 0xb732b781b371b761b261b296b17661a56175b794b19381732173b162b78196719731a621762192a032a0a9406175b38487a390a3b493b193a2732173a073975395439143a07275a1a3715371437170317621) = box27686_29_gram2556_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb732b781b371b761b261b296b17661a56175b794b19381732173b162b78196719731a621762192a032a0a9406175b38487a390a3b493b193a2732173a073975395439143a07275a1a3715371437170317621 box27686_29_gram2556_run0_eq (box27686_29_gram2556_run32_eq)

def box27686_29_gram2556 : Tree 12 := .close 41 0xb732b781b371b761b261b296b17661a56175b794b19381732173b162b78196719731a621762192a032a0a9406175b38487a390a3b493b193a2732173a073975395439143a07275a1a3715371437170317621
private theorem box27686_29_gram2556_checked : box27686_29_gram2556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2555_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2556_run (by decide +kernel)

private def box27686_29_gram2557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2555_right.bind (run row27686Orientation.signs 22 0x536232a063b9b37696756375b794b38484a3527397539543a072b781a4715471a37153714371754170317621))).map Grid.toRows)
private def box27686_29_gram2557_run0 : Option (Grid 12) := box27686_29_gram2557_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2557_run0_eq : (box27686_29_gram2555_right.bind (run row27686Orientation.signs 22 0x536232a063b9b37696756375b794b38484a3527397539543a072b781a4715471a37153714371754170317621)) = box27686_29_gram2557_run0 := by decide +kernel

private theorem box27686_29_gram2557_run : box27686_29_gram2555_right.bind (run row27686Orientation.signs 22 0x536232a063b9b37696756375b794b38484a3527397539543a072b781a4715471a37153714371754170317621) = box27686_29_gram2557_run0 :=
  box27686_29_gram2557_run0_eq

def box27686_29_gram2557 : Tree 12 := .close 22 0x536232a063b9b37696756375b794b38484a3527397539543a072b781a4715471a37153714371754170317621
private theorem box27686_29_gram2557_checked : box27686_29_gram2557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2555_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2557_run (by decide +kernel)

def box27686_29_gram2555 : Tree 12 := .split 39 0x32a0a94084a76175b38490a3a273217387a1762132a0a94084a76175a2738173217387a1a05195415031762132a0a27381732173507387a15341403132a043a787a3a27375a154a1a471a371a031 1 7 (-34842497851675) box27686_29_gram2556 box27686_29_gram2557
private theorem box27686_29_gram2555_checked : box27686_29_gram2555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2551_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2555_run box27686_29_gram2555_left_eq box27686_29_gram2555_right_eq box27686_29_gram2556_checked box27686_29_gram2557_checked

def box27686_29_gram2551 : Tree 12 := .split 5 0x403143a7a072a3717031 1 10 (136203488554297) box27686_29_gram2552 box27686_29_gram2555
private theorem box27686_29_gram2551_checked : box27686_29_gram2551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2543_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2551_run box27686_29_gram2551_left_eq box27686_29_gram2551_right_eq box27686_29_gram2552_checked box27686_29_gram2555_checked

def box27686_29_gram2543 : Tree 12 := .split 9 0x61522130321052732173765375a153714371 3 7 (50748420181868) box27686_29_gram2544 box27686_29_gram2551
private theorem box27686_29_gram2543_checked : box27686_29_gram2543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2531_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2543_run box27686_29_gram2543_left_eq box27686_29_gram2543_right_eq box27686_29_gram2544_checked box27686_29_gram2551_checked

def box27686_29_gram2531 : Tree 12 := .split 6 0x321043a775a1a471a3712130 1 7 (-40357871039510) box27686_29_gram2532 box27686_29_gram2543
theorem box27686_29_gram2531_checked : box27686_29_gram2531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2519_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2531_run box27686_29_gram2531_left_eq box27686_29_gram2531_right_eq box27686_29_gram2532_checked box27686_29_gram2543_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
