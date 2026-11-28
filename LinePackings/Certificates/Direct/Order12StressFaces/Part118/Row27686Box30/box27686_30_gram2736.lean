module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram2736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2720_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_30_gram2736_run0 : Option (Grid 12) := box27686_30_gram2736_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2736_run0_eq : (box27686_30_gram2720_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_30_gram2736_run0 := by decide +kernel

private theorem box27686_30_gram2736_run : box27686_30_gram2720_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_30_gram2736_run0 :=
  box27686_30_gram2736_run0_eq

private def box27686_30_gram2736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2736_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram2736_left : Option (Grid 12) := box27686_30_gram2736_leftRows.map Grid.ofRows
private theorem box27686_30_gram2736_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2736_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram2736_left := by decide +kernel

private def box27686_30_gram2736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2736_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram2736_right : Option (Grid 12) := box27686_30_gram2736_rightRows.map Grid.ofRows
private theorem box27686_30_gram2736_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2736_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram2736_right := by decide +kernel

private def box27686_30_gram2737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2736_left.bind (run row27686Orientation.signs 9 0x63525273637253719541327075a154717031))).map Grid.toRows)
private def box27686_30_gram2737_run0 : Option (Grid 12) := box27686_30_gram2737_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2737_run0_eq : (box27686_30_gram2736_left.bind (run row27686Orientation.signs 9 0x63525273637253719541327075a154717031)) = box27686_30_gram2737_run0 := by decide +kernel

private theorem box27686_30_gram2737_run : box27686_30_gram2736_left.bind (run row27686Orientation.signs 9 0x63525273637253719541327075a154717031) = box27686_30_gram2737_run0 :=
  box27686_30_gram2737_run0_eq

private def box27686_30_gram2737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2737_run0 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram2737_left : Option (Grid 12) := box27686_30_gram2737_leftRows.map Grid.ofRows
private theorem box27686_30_gram2737_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2737_run0 0 0 3 7 (62869152204140) false = box27686_30_gram2737_left := by decide +kernel

private def box27686_30_gram2737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2737_run0 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram2737_right : Option (Grid 12) := box27686_30_gram2737_rightRows.map Grid.ofRows
private theorem box27686_30_gram2737_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2737_run0 0 0 3 7 (62869152204140) true = box27686_30_gram2737_right := by decide +kernel

private def box27686_30_gram2738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2737_left.bind (run row27686Orientation.signs 22 0x762161752173762132a06175a273762132a0a2732173327061a5a073a6537653a0726352a371537143717031))).map Grid.toRows)
private def box27686_30_gram2738_run0 : Option (Grid 12) := box27686_30_gram2738_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2738_run0_eq : (box27686_30_gram2737_left.bind (run row27686Orientation.signs 22 0x762161752173762132a06175a273762132a0a2732173327061a5a073a6537653a0726352a371537143717031)) = box27686_30_gram2738_run0 := by decide +kernel

private theorem box27686_30_gram2738_run : box27686_30_gram2737_left.bind (run row27686Orientation.signs 22 0x762161752173762132a06175a273762132a0a2732173327061a5a073a6537653a0726352a371537143717031) = box27686_30_gram2738_run0 :=
  box27686_30_gram2738_run0_eq

private def box27686_30_gram2738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2738_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2738_left : Option (Grid 12) := box27686_30_gram2738_leftRows.map Grid.ofRows
private theorem box27686_30_gram2738_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2738_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2738_left := by decide +kernel

private def box27686_30_gram2738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2738_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2738_right : Option (Grid 12) := box27686_30_gram2738_rightRows.map Grid.ofRows
private theorem box27686_30_gram2738_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2738_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2738_right := by decide +kernel

private def box27686_30_gram2739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2738_left.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b6647561756052967186217621a940984086b996b884a798b661758273527381732173a073807387a196717051973150318621762132a09840a273827381732173a0738073975395439143904353717051403132a084a743a7a675617587a3a273a073507387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2739_run0 : Option (Grid 12) := box27686_30_gram2739_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2739_run0_eq : (box27686_30_gram2738_left.bind (run row27686Orientation.signs 32 0x6431649063b960a996b8b39898b6647561756052967186217621a940984086b996b884a798b661758273527381732173a073807387a196717051973150318621762132a09840a273827381732173a0738073975395439143904353717051403132a084a743a7a675617587a3a273a073507387a175a154a182a1a471a371)) = box27686_30_gram2739_run0 := by decide +kernel

private def box27686_30_gram2739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2739_run0.bind (run row27686Orientation.signs 31 0x6431649063b960a996b8b39898b6647561756052967186217621a940984086b996b884a798b661758273527381732173a073807387a19671705197315031))).map Grid.toRows)
private def box27686_30_gram2739_run32 : Option (Grid 12) := box27686_30_gram2739_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2739_run32_eq : (box27686_30_gram2739_run0.bind (run row27686Orientation.signs 31 0x6431649063b960a996b8b39898b6647561756052967186217621a940984086b996b884a798b661758273527381732173a073807387a19671705197315031)) = box27686_30_gram2739_run32 := by decide +kernel

private theorem box27686_30_gram2739_run : box27686_30_gram2738_left.bind (run row27686Orientation.signs 63 0x6431649063b960a996b8b39898b6647561756052967186217621a940984086b996b884a798b661758273527381732173a073807387a196717051973150318621762132a09840a273827381732173a0738073975395439143904353717051403132a084a743a7a675617587a3a273a073507387a175a154a182a1a471a371) = box27686_30_gram2739_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x6431649063b960a996b8b39898b6647561756052967186217621a940984086b996b884a798b661758273527381732173a073807387a196717051973150318621762132a09840a273827381732173a0738073975395439143904353717051403132a084a743a7a675617587a3a273a073507387a175a154a182a1a471a371 box27686_30_gram2739_run0_eq (box27686_30_gram2739_run32_eq)

def box27686_30_gram2739 : Tree 12 := .close 63 0x6431649063b960a996b8b39898b6647561756052967186217621a940984086b996b884a798b661758273527381732173a073807387a196717051973150318621762132a09840a273827381732173a0738073975395439143904353717051403132a084a743a7a675617587a3a273a073507387a175a154a182a1a471a371
private theorem box27686_30_gram2739_checked : box27686_30_gram2739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2738_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2739_run (by decide +kernel)

private def box27686_30_gram2740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2738_right.bind (run row27686Orientation.signs 15 0x32a061752173a0517051503132a0a273a07350735371403132a075a1a371))).map Grid.toRows)
private def box27686_30_gram2740_run0 : Option (Grid 12) := box27686_30_gram2740_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2740_run0_eq : (box27686_30_gram2738_right.bind (run row27686Orientation.signs 15 0x32a061752173a0517051503132a0a273a07350735371403132a075a1a371)) = box27686_30_gram2740_run0 := by decide +kernel

private theorem box27686_30_gram2740_run : box27686_30_gram2738_right.bind (run row27686Orientation.signs 15 0x32a061752173a0517051503132a0a273a07350735371403132a075a1a371) = box27686_30_gram2740_run0 :=
  box27686_30_gram2740_run0_eq

private def box27686_30_gram2740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2740_run0 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2740_left : Option (Grid 12) := box27686_30_gram2740_leftRows.map Grid.ofRows
private theorem box27686_30_gram2740_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2740_run0 0 0 1 7 (-46305293228487) false = box27686_30_gram2740_left := by decide +kernel

private def box27686_30_gram2740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2740_run0 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2740_right : Option (Grid 12) := box27686_30_gram2740_rightRows.map Grid.ofRows
private theorem box27686_30_gram2740_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2740_run0 0 0 1 7 (-46305293228487) true = box27686_30_gram2740_right := by decide +kernel

private def box27686_30_gram2741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2740_left.bind (run row27686Orientation.signs 20 0x96b898b6987398439671867184719731984084a781a7617587a380a391439043a471a37143717621))).map Grid.toRows)
private def box27686_30_gram2741_run0 : Option (Grid 12) := box27686_30_gram2741_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2741_run0_eq : (box27686_30_gram2740_left.bind (run row27686Orientation.signs 20 0x96b898b6987398439671867184719731984084a781a7617587a380a391439043a471a37143717621)) = box27686_30_gram2741_run0 := by decide +kernel

private theorem box27686_30_gram2741_run : box27686_30_gram2740_left.bind (run row27686Orientation.signs 20 0x96b898b6987398439671867184719731984084a781a7617587a380a391439043a471a37143717621) = box27686_30_gram2741_run0 :=
  box27686_30_gram2741_run0_eq

def box27686_30_gram2741 : Tree 12 := .close 20 0x96b898b6987398439671867184719731984084a781a7617587a380a391439043a471a37143717621
private theorem box27686_30_gram2741_checked : box27686_30_gram2741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2740_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2741_run (by decide +kernel)

private def box27686_30_gram2742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2740_right.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69671867163719731762198a0a94081a7617587a380a32173a073807391439043a07287a175a1a471a371437170317621))).map Grid.toRows)
private def box27686_30_gram2742_run0 : Option (Grid 12) := box27686_30_gram2742_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2742_run0_eq : (box27686_30_gram2740_right.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69671867163719731762198a0a94081a7617587a380a32173a073807391439043a07287a175a1a471a371437170317621)) = box27686_30_gram2742_run0 := by decide +kernel

private theorem box27686_30_gram2742_run : box27686_30_gram2740_right.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69671867163719731762198a0a94081a7617587a380a32173a073807391439043a07287a175a1a471a371437170317621) = box27686_30_gram2742_run0 :=
  box27686_30_gram2742_run0_eq

def box27686_30_gram2742 : Tree 12 := .close 28 0x63b996b8b39898b69671867163719731762198a0a94081a7617587a380a32173a073807391439043a07287a175a1a471a371437170317621
private theorem box27686_30_gram2742_checked : box27686_30_gram2742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2740_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2742_run (by decide +kernel)

def box27686_30_gram2740 : Tree 12 := .split 15 0x32a061752173a0517051503132a0a273a07350735371403132a075a1a371 1 7 (-46305293228487) box27686_30_gram2741 box27686_30_gram2742
private theorem box27686_30_gram2740_checked : box27686_30_gram2740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2738_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2740_run box27686_30_gram2740_left_eq box27686_30_gram2740_right_eq box27686_30_gram2741_checked box27686_30_gram2742_checked

def box27686_30_gram2738 : Tree 12 := .split 22 0x762161752173762132a06175a273762132a0a2732173327061a5a073a6537653a0726352a371537143717031 1 10 (136536296550634) box27686_30_gram2739 box27686_30_gram2740
private theorem box27686_30_gram2738_checked : box27686_30_gram2738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2737_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2738_run box27686_30_gram2738_left_eq box27686_30_gram2738_right_eq box27686_30_gram2739_checked box27686_30_gram2740_checked

private def box27686_30_gram2743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2737_right.bind (run row27686Orientation.signs 14 0x2173762132a0a2732173a073327061a5a6537653a072a37143717031))).map Grid.toRows)
private def box27686_30_gram2743_run0 : Option (Grid 12) := box27686_30_gram2743_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2743_run0_eq : (box27686_30_gram2737_right.bind (run row27686Orientation.signs 14 0x2173762132a0a2732173a073327061a5a6537653a072a37143717031)) = box27686_30_gram2743_run0 := by decide +kernel

private theorem box27686_30_gram2743_run : box27686_30_gram2737_right.bind (run row27686Orientation.signs 14 0x2173762132a0a2732173a073327061a5a6537653a072a37143717031) = box27686_30_gram2743_run0 :=
  box27686_30_gram2743_run0_eq

private def box27686_30_gram2743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2743_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2743_left : Option (Grid 12) := box27686_30_gram2743_leftRows.map Grid.ofRows
private theorem box27686_30_gram2743_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2743_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2743_left := by decide +kernel

private def box27686_30_gram2743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2743_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2743_right : Option (Grid 12) := box27686_30_gram2743_rightRows.map Grid.ofRows
private theorem box27686_30_gram2743_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2743_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2743_right := by decide +kernel

private def box27686_30_gram2744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2743_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621984086b996b884a798b6617582738073975387a1967170519541973150318621762132a098406175a273827381732173a07380735073914353714031762132a084a743a7617587a3a27387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2744_run0 : Option (Grid 12) := box27686_30_gram2744_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2744_run0_eq : (box27686_30_gram2743_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621984086b996b884a798b6617582738073975387a1967170519541973150318621762132a098406175a273827381732173a07380735073914353714031762132a084a743a7617587a3a27387a175a154a182a1a471a371)) = box27686_30_gram2744_run0 := by decide +kernel

private def box27686_30_gram2744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2744_run0.bind (run row27686Orientation.signs 16 0x86b996b898b696718621984086b996b884a798b6617582738073975387a19671))).map Grid.toRows)
private def box27686_30_gram2744_run32 : Option (Grid 12) := box27686_30_gram2744_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2744_run32_eq : (box27686_30_gram2744_run0.bind (run row27686Orientation.signs 16 0x86b996b898b696718621984086b996b884a798b6617582738073975387a19671)) = box27686_30_gram2744_run32 := by decide +kernel

private theorem box27686_30_gram2744_run : box27686_30_gram2743_left.bind (run row27686Orientation.signs 48 0x86b996b898b696718621984086b996b884a798b6617582738073975387a1967170519541973150318621762132a098406175a273827381732173a07380735073914353714031762132a084a743a7617587a3a27387a175a154a182a1a471a371) = box27686_30_gram2744_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b996b898b696718621984086b996b884a798b6617582738073975387a1967170519541973150318621762132a098406175a273827381732173a07380735073914353714031762132a084a743a7617587a3a27387a175a154a182a1a471a371 box27686_30_gram2744_run0_eq (box27686_30_gram2744_run32_eq)

def box27686_30_gram2744 : Tree 12 := .close 48 0x86b996b898b696718621984086b996b884a798b6617582738073975387a1967170519541973150318621762132a098406175a273827381732173a07380735073914353714031762132a084a743a7617587a3a27387a175a154a182a1a471a371
private theorem box27686_30_gram2744_checked : box27686_30_gram2744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2743_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2744_run (by decide +kernel)

private def box27686_30_gram2745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2743_right.bind (run row27686Orientation.signs 32 0x217382a1862132a021a761758573a27382738173217387a182a1a0515031762132a0a27381732173a073914387a153717051403132a021a7617587a3a273a073507375a1a371))).map Grid.toRows)
private def box27686_30_gram2745_run0 : Option (Grid 12) := box27686_30_gram2745_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2745_run0_eq : (box27686_30_gram2743_right.bind (run row27686Orientation.signs 32 0x217382a1862132a021a761758573a27382738173217387a182a1a0515031762132a0a27381732173a073914387a153717051403132a021a7617587a3a273a073507375a1a371)) = box27686_30_gram2745_run0 := by decide +kernel

private def box27686_30_gram2745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2745_run0.bind (run row27686Orientation.signs 3 0x217382a18621))).map Grid.toRows)
private def box27686_30_gram2745_run32 : Option (Grid 12) := box27686_30_gram2745_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2745_run32_eq : (box27686_30_gram2745_run0.bind (run row27686Orientation.signs 3 0x217382a18621)) = box27686_30_gram2745_run32 := by decide +kernel

private theorem box27686_30_gram2745_run : box27686_30_gram2743_right.bind (run row27686Orientation.signs 35 0x217382a1862132a021a761758573a27382738173217387a182a1a0515031762132a0a27381732173a073914387a153717051403132a021a7617587a3a273a073507375a1a371) = box27686_30_gram2745_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x217382a1862132a021a761758573a27382738173217387a182a1a0515031762132a0a27381732173a073914387a153717051403132a021a7617587a3a273a073507375a1a371 box27686_30_gram2745_run0_eq (box27686_30_gram2745_run32_eq)

private def box27686_30_gram2745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2745_run32 0 0 1 7 (-46305293228487) false).map Grid.toRows)
private def box27686_30_gram2745_left : Option (Grid 12) := box27686_30_gram2745_leftRows.map Grid.ofRows
private theorem box27686_30_gram2745_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2745_run32 0 0 1 7 (-46305293228487) false = box27686_30_gram2745_left := by decide +kernel

private def box27686_30_gram2745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2745_run32 0 0 1 7 (-46305293228487) true).map Grid.toRows)
private def box27686_30_gram2745_right : Option (Grid 12) := box27686_30_gram2745_rightRows.map Grid.ofRows
private theorem box27686_30_gram2745_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2745_run32 0 0 1 7 (-46305293228487) true = box27686_30_gram2745_right := by decide +kernel

private def box27686_30_gram2746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2745_left.bind (run row27686Orientation.signs 32 0x90a898b68073967170519731503186217621a94086b981a721a798b69675617587a382a3a2732173a07398539753954391439043a07275a1a4715471a371537143717051973170317621))).map Grid.toRows)
private def box27686_30_gram2746_run0 : Option (Grid 12) := box27686_30_gram2746_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2746_run0_eq : (box27686_30_gram2745_left.bind (run row27686Orientation.signs 32 0x90a898b68073967170519731503186217621a94086b981a721a798b69675617587a382a3a2732173a07398539753954391439043a07275a1a4715471a371537143717051973170317621)) = box27686_30_gram2746_run0 := by decide +kernel

private def box27686_30_gram2746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2746_run0.bind (run row27686Orientation.signs 5 0x90a898b6807396717051))).map Grid.toRows)
private def box27686_30_gram2746_run32 : Option (Grid 12) := box27686_30_gram2746_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2746_run32_eq : (box27686_30_gram2746_run0.bind (run row27686Orientation.signs 5 0x90a898b6807396717051)) = box27686_30_gram2746_run32 := by decide +kernel

private theorem box27686_30_gram2746_run : box27686_30_gram2745_left.bind (run row27686Orientation.signs 37 0x90a898b68073967170519731503186217621a94086b981a721a798b69675617587a382a3a2732173a07398539753954391439043a07275a1a4715471a371537143717051973170317621) = box27686_30_gram2746_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x90a898b68073967170519731503186217621a94086b981a721a798b69675617587a382a3a2732173a07398539753954391439043a07275a1a4715471a371537143717051973170317621 box27686_30_gram2746_run0_eq (box27686_30_gram2746_run32_eq)

def box27686_30_gram2746 : Tree 12 := .close 37 0x90a898b68073967170519731503186217621a94086b981a721a798b69675617587a382a3a2732173a07398539753954391439043a07275a1a4715471a371537143717051973170317621
private theorem box27686_30_gram2746_checked : box27686_30_gram2746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2745_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2746_run (by decide +kernel)

private def box27686_30_gram2747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2745_right.bind (run row27686Orientation.signs 26 0x96b898b696719731862198a082a0a940617580a3a27381732173a073807391439043a07287a175a1a471a3714371705170317621))).map Grid.toRows)
private def box27686_30_gram2747_run0 : Option (Grid 12) := box27686_30_gram2747_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2747_run0_eq : (box27686_30_gram2745_right.bind (run row27686Orientation.signs 26 0x96b898b696719731862198a082a0a940617580a3a27381732173a073807391439043a07287a175a1a471a3714371705170317621)) = box27686_30_gram2747_run0 := by decide +kernel

private theorem box27686_30_gram2747_run : box27686_30_gram2745_right.bind (run row27686Orientation.signs 26 0x96b898b696719731862198a082a0a940617580a3a27381732173a073807391439043a07287a175a1a471a3714371705170317621) = box27686_30_gram2747_run0 :=
  box27686_30_gram2747_run0_eq

def box27686_30_gram2747 : Tree 12 := .close 26 0x96b898b696719731862198a082a0a940617580a3a27381732173a073807391439043a07287a175a1a471a3714371705170317621
private theorem box27686_30_gram2747_checked : box27686_30_gram2747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2745_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2747_run (by decide +kernel)

def box27686_30_gram2745 : Tree 12 := .split 35 0x217382a1862132a021a761758573a27382738173217387a182a1a0515031762132a0a27381732173a073914387a153717051403132a021a7617587a3a273a073507375a1a371 1 7 (-46305293228487) box27686_30_gram2746 box27686_30_gram2747
private theorem box27686_30_gram2745_checked : box27686_30_gram2745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2743_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2745_run box27686_30_gram2745_left_eq box27686_30_gram2745_right_eq box27686_30_gram2746_checked box27686_30_gram2747_checked

def box27686_30_gram2743 : Tree 12 := .split 14 0x2173762132a0a2732173a073327061a5a6537653a072a37143717031 1 10 (136536296550634) box27686_30_gram2744 box27686_30_gram2745
private theorem box27686_30_gram2743_checked : box27686_30_gram2743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2737_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2743_run box27686_30_gram2743_left_eq box27686_30_gram2743_right_eq box27686_30_gram2744_checked box27686_30_gram2745_checked

def box27686_30_gram2737 : Tree 12 := .split 9 0x63525273637253719541327075a154717031 3 7 (62869152204140) box27686_30_gram2738 box27686_30_gram2743
private theorem box27686_30_gram2737_checked : box27686_30_gram2737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2736_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2737_run box27686_30_gram2737_left_eq box27686_30_gram2737_right_eq box27686_30_gram2738_checked box27686_30_gram2743_checked

private def box27686_30_gram2748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2736_right.bind (run row27686Orientation.signs 15 0x61a5a653765363526320321052732173607275a1a4715471537143717031))).map Grid.toRows)
private def box27686_30_gram2748_run0 : Option (Grid 12) := box27686_30_gram2748_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2748_run0_eq : (box27686_30_gram2736_right.bind (run row27686Orientation.signs 15 0x61a5a653765363526320321052732173607275a1a4715471537143717031)) = box27686_30_gram2748_run0 := by decide +kernel

private theorem box27686_30_gram2748_run : box27686_30_gram2736_right.bind (run row27686Orientation.signs 15 0x61a5a653765363526320321052732173607275a1a4715471537143717031) = box27686_30_gram2748_run0 :=
  box27686_30_gram2748_run0_eq

private def box27686_30_gram2748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2748_run0 0 0 3 7 (62869152204140) false).map Grid.toRows)
private def box27686_30_gram2748_left : Option (Grid 12) := box27686_30_gram2748_leftRows.map Grid.ofRows
private theorem box27686_30_gram2748_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2748_run0 0 0 3 7 (62869152204140) false = box27686_30_gram2748_left := by decide +kernel

private def box27686_30_gram2748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2748_run0 0 0 3 7 (62869152204140) true).map Grid.toRows)
private def box27686_30_gram2748_right : Option (Grid 12) := box27686_30_gram2748_rightRows.map Grid.ofRows
private theorem box27686_30_gram2748_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2748_run0 0 0 3 7 (62869152204140) true = box27686_30_gram2748_right := by decide +kernel

private def box27686_30_gram2749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2748_left.bind (run row27686Orientation.signs 5 0x403143a7a072a3717031))).map Grid.toRows)
private def box27686_30_gram2749_run0 : Option (Grid 12) := box27686_30_gram2749_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2749_run0_eq : (box27686_30_gram2748_left.bind (run row27686Orientation.signs 5 0x403143a7a072a3717031)) = box27686_30_gram2749_run0 := by decide +kernel

private theorem box27686_30_gram2749_run : box27686_30_gram2748_left.bind (run row27686Orientation.signs 5 0x403143a7a072a3717031) = box27686_30_gram2749_run0 :=
  box27686_30_gram2749_run0_eq

private def box27686_30_gram2749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2749_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2749_left : Option (Grid 12) := box27686_30_gram2749_leftRows.map Grid.ofRows
private theorem box27686_30_gram2749_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2749_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2749_left := by decide +kernel

private def box27686_30_gram2749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2749_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2749_right : Option (Grid 12) := box27686_30_gram2749_rightRows.map Grid.ofRows
private theorem box27686_30_gram2749_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2749_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2749_right := by decide +kernel

private def box27686_30_gram2750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2749_left.bind (run row27686Orientation.signs 17 0x6175b38476218273817321739541534132a084a7b17587a3a273a07387a154a1a371))).map Grid.toRows)
private def box27686_30_gram2750_run0 : Option (Grid 12) := box27686_30_gram2750_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2750_run0_eq : (box27686_30_gram2749_left.bind (run row27686Orientation.signs 17 0x6175b38476218273817321739541534132a084a7b17587a3a273a07387a154a1a371)) = box27686_30_gram2750_run0 := by decide +kernel

private theorem box27686_30_gram2750_run : box27686_30_gram2749_left.bind (run row27686Orientation.signs 17 0x6175b38476218273817321739541534132a084a7b17587a3a273a07387a154a1a371) = box27686_30_gram2750_run0 :=
  box27686_30_gram2750_run0_eq

private def box27686_30_gram2750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2750_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2750_left : Option (Grid 12) := box27686_30_gram2750_leftRows.map Grid.ofRows
private theorem box27686_30_gram2750_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2750_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram2750_left := by decide +kernel

private def box27686_30_gram2750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2750_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2750_right : Option (Grid 12) := box27686_30_gram2750_rightRows.map Grid.ofRows
private theorem box27686_30_gram2750_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2750_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram2750_right := by decide +kernel

private def box27686_30_gram2751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2750_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a2732173a0739143904375a1a371437170317621))).map Grid.toRows)
private def box27686_30_gram2751_run0 : Option (Grid 12) := box27686_30_gram2751_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2751_run0_eq : (box27686_30_gram2750_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a2732173a0739143904375a1a371437170317621)) = box27686_30_gram2751_run0 := by decide +kernel

private theorem box27686_30_gram2751_run : box27686_30_gram2750_left.bind (run row27686Orientation.signs 26 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a2732173a0739143904375a1a371437170317621) = box27686_30_gram2751_run0 :=
  box27686_30_gram2751_run0_eq

def box27686_30_gram2751 : Tree 12 := .close 26 0x63b996b8b39898b6637596715371973186217621984084a7617587a382a380a3a2732173a0739143904375a1a371437170317621
private theorem box27686_30_gram2751_checked : box27686_30_gram2751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2750_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2751_run (by decide +kernel)

private def box27686_30_gram2752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2750_right.bind (run row27686Orientation.signs 32 0xb265b593b2838273527382a1b571b37153719541534132a0b1766175b794b384b18487a384a3b193a2732173a073975395439143a07275a1b781a4715471a3715371437170317621))).map Grid.toRows)
private def box27686_30_gram2752_run0 : Option (Grid 12) := box27686_30_gram2752_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2752_run0_eq : (box27686_30_gram2750_right.bind (run row27686Orientation.signs 32 0xb265b593b2838273527382a1b571b37153719541534132a0b1766175b794b384b18487a384a3b193a2732173a073975395439143a07275a1b781a4715471a3715371437170317621)) = box27686_30_gram2752_run0 := by decide +kernel

private def box27686_30_gram2752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2752_run0.bind (run row27686Orientation.signs 4 0xb265b593b2838273))).map Grid.toRows)
private def box27686_30_gram2752_run32 : Option (Grid 12) := box27686_30_gram2752_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2752_run32_eq : (box27686_30_gram2752_run0.bind (run row27686Orientation.signs 4 0xb265b593b2838273)) = box27686_30_gram2752_run32 := by decide +kernel

private theorem box27686_30_gram2752_run : box27686_30_gram2750_right.bind (run row27686Orientation.signs 36 0xb265b593b2838273527382a1b571b37153719541534132a0b1766175b794b384b18487a384a3b193a2732173a073975395439143a07275a1b781a4715471a3715371437170317621) = box27686_30_gram2752_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb265b593b2838273527382a1b571b37153719541534132a0b1766175b794b384b18487a384a3b193a2732173a073975395439143a07275a1b781a4715471a3715371437170317621 box27686_30_gram2752_run0_eq (box27686_30_gram2752_run32_eq)

def box27686_30_gram2752 : Tree 12 := .close 36 0xb265b593b2838273527382a1b571b37153719541534132a0b1766175b794b384b18487a384a3b193a2732173a073975395439143a07275a1b781a4715471a3715371437170317621
private theorem box27686_30_gram2752_checked : box27686_30_gram2752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2750_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2752_run (by decide +kernel)

def box27686_30_gram2750 : Tree 12 := .split 17 0x6175b38476218273817321739541534132a084a7b17587a3a273a07387a154a1a371 1 7 (-35352679045231) box27686_30_gram2751 box27686_30_gram2752
private theorem box27686_30_gram2750_checked : box27686_30_gram2750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2749_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2750_run box27686_30_gram2750_left_eq box27686_30_gram2750_right_eq box27686_30_gram2751_checked box27686_30_gram2752_checked

private def box27686_30_gram2753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2749_right.bind (run row27686Orientation.signs 32 0xb26552a3b593b283a273a382b5629562b281b371826186b996b898b6b176817398a2b78196718621762192a06175b18487a382a390a3b193a2738273527381732173a37282a1762132a0a94084a721a76175b38487a390a3a2732173a37287a1762132a0a940b794a273817321739753a372a05195419731503132a090a3a273914353715341403132a0a94084a743a787a3a273a073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram2753_run0 : Option (Grid 12) := box27686_30_gram2753_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2753_run0_eq : (box27686_30_gram2749_right.bind (run row27686Orientation.signs 32 0xb26552a3b593b283a273a382b5629562b281b371826186b996b898b6b176817398a2b78196718621762192a06175b18487a382a390a3b193a2738273527381732173a37282a1762132a0a94084a721a76175b38487a390a3a2732173a37287a1762132a0a940b794a273817321739753a372a05195419731503132a090a3a273914353715341403132a0a94084a743a787a3a273a073507387a175a154a1a471a371)) = box27686_30_gram2753_run0 := by decide +kernel

private def box27686_30_gram2753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2753_run0.bind (run row27686Orientation.signs 32 0xb26552a3b593b283a273a382b5629562b281b371826186b996b898b6b176817398a2b78196718621762192a06175b18487a382a390a3b193a2738273527381732173a37282a1762132a0a94084a721a76175b38487a390a3a2732173a37287a17621))).map Grid.toRows)
private def box27686_30_gram2753_run32 : Option (Grid 12) := box27686_30_gram2753_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2753_run32_eq : (box27686_30_gram2753_run0.bind (run row27686Orientation.signs 32 0xb26552a3b593b283a273a382b5629562b281b371826186b996b898b6b176817398a2b78196718621762192a06175b18487a382a390a3b193a2738273527381732173a37282a1762132a0a94084a721a76175b38487a390a3a2732173a37287a17621)) = box27686_30_gram2753_run32 := by decide +kernel

private def box27686_30_gram2753_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2753_run32.bind (run row27686Orientation.signs 17 0xb26552a3b593b283a273a382b5629562b281b371826186b996b898b6b176817398a2))).map Grid.toRows)
private def box27686_30_gram2753_run64 : Option (Grid 12) := box27686_30_gram2753_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2753_run64_eq : (box27686_30_gram2753_run32.bind (run row27686Orientation.signs 17 0xb26552a3b593b283a273a382b5629562b281b371826186b996b898b6b176817398a2)) = box27686_30_gram2753_run64 := by decide +kernel

private theorem box27686_30_gram2753_run : box27686_30_gram2749_right.bind (run row27686Orientation.signs 81 0xb26552a3b593b283a273a382b5629562b281b371826186b996b898b6b176817398a2b78196718621762192a06175b18487a382a390a3b193a2738273527381732173a37282a1762132a0a94084a721a76175b38487a390a3a2732173a37287a1762132a0a940b794a273817321739753a372a05195419731503132a090a3a273914353715341403132a0a94084a743a787a3a273a073507387a175a154a1a471a371) = box27686_30_gram2753_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0xb26552a3b593b283a273a382b5629562b281b371826186b996b898b6b176817398a2b78196718621762192a06175b18487a382a390a3b193a2738273527381732173a37282a1762132a0a94084a721a76175b38487a390a3a2732173a37287a1762132a0a940b794a273817321739753a372a05195419731503132a090a3a273914353715341403132a0a94084a743a787a3a273a073507387a175a154a1a471a371 box27686_30_gram2753_run0_eq (run_from_eq row27686Orientation.signs 32 17 0xb26552a3b593b283a273a382b5629562b281b371826186b996b898b6b176817398a2b78196718621762192a06175b18487a382a390a3b193a2738273527381732173a37282a1762132a0a94084a721a76175b38487a390a3a2732173a37287a17621 box27686_30_gram2753_run32_eq (box27686_30_gram2753_run64_eq))

def box27686_30_gram2753 : Tree 12 := .close 81 0xb26552a3b593b283a273a382b5629562b281b371826186b996b898b6b176817398a2b78196718621762192a06175b18487a382a390a3b193a2738273527381732173a37282a1762132a0a94084a721a76175b38487a390a3a2732173a37287a1762132a0a940b794a273817321739753a372a05195419731503132a090a3a273914353715341403132a0a94084a743a787a3a273a073507387a175a154a1a471a371
private theorem box27686_30_gram2753_checked : box27686_30_gram2753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2749_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2753_run (by decide +kernel)

def box27686_30_gram2749 : Tree 12 := .split 5 0x403143a7a072a3717031 1 10 (136536296550634) box27686_30_gram2750 box27686_30_gram2753
private theorem box27686_30_gram2749_checked : box27686_30_gram2749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2748_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2749_run box27686_30_gram2749_left_eq box27686_30_gram2749_right_eq box27686_30_gram2750_checked box27686_30_gram2753_checked

private def box27686_30_gram2754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2748_right.bind (run row27686Orientation.signs 30 0x827381737621617587a3a372762132a0a940a2732173a073a37232a0a273a073a372973132a0a2739143403132a043a7a273a073a072a37143717031))).map Grid.toRows)
private def box27686_30_gram2754_run0 : Option (Grid 12) := box27686_30_gram2754_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2754_run0_eq : (box27686_30_gram2748_right.bind (run row27686Orientation.signs 30 0x827381737621617587a3a372762132a0a940a2732173a073a37232a0a273a073a372973132a0a2739143403132a043a7a273a073a072a37143717031)) = box27686_30_gram2754_run0 := by decide +kernel

private theorem box27686_30_gram2754_run : box27686_30_gram2748_right.bind (run row27686Orientation.signs 30 0x827381737621617587a3a372762132a0a940a2732173a073a37232a0a273a073a372973132a0a2739143403132a043a7a273a073a072a37143717031) = box27686_30_gram2754_run0 :=
  box27686_30_gram2754_run0_eq

private def box27686_30_gram2754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2754_run0 0 0 1 10 (136536296550634) false).map Grid.toRows)
private def box27686_30_gram2754_left : Option (Grid 12) := box27686_30_gram2754_leftRows.map Grid.ofRows
private theorem box27686_30_gram2754_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2754_run0 0 0 1 10 (136536296550634) false = box27686_30_gram2754_left := by decide +kernel

private def box27686_30_gram2754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2754_run0 0 0 1 10 (136536296550634) true).map Grid.toRows)
private def box27686_30_gram2754_right : Option (Grid 12) := box27686_30_gram2754_rightRows.map Grid.ofRows
private theorem box27686_30_gram2754_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2754_run0 0 0 1 10 (136536296550634) true = box27686_30_gram2754_right := by decide +kernel

private def box27686_30_gram2755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2754_left.bind (run row27686Orientation.signs 32 0x526363b996b8b39898b686b996b898b696758621762186b996b898b69675617521738621762132a0984096b884a782a721a798b69675617582a3a273527381732173807387a18621762132a0984096b884a782a721a798b69675617582a3a27381732173807387a1a05150318621762132a0984084a721a7617582a3a2738173217380735073975387a182a1537195415341762132a021a787a3a2738173a07387a175a154a1a371))).map Grid.toRows)
private def box27686_30_gram2755_run0 : Option (Grid 12) := box27686_30_gram2755_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2755_run0_eq : (box27686_30_gram2754_left.bind (run row27686Orientation.signs 32 0x526363b996b8b39898b686b996b898b696758621762186b996b898b69675617521738621762132a0984096b884a782a721a798b69675617582a3a273527381732173807387a18621762132a0984096b884a782a721a798b69675617582a3a27381732173807387a1a05150318621762132a0984084a721a7617582a3a2738173217380735073975387a182a1537195415341762132a021a787a3a2738173a07387a175a154a1a371)) = box27686_30_gram2755_run0 := by decide +kernel

private def box27686_30_gram2755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2755_run0.bind (run row27686Orientation.signs 32 0x526363b996b8b39898b686b996b898b696758621762186b996b898b69675617521738621762132a0984096b884a782a721a798b69675617582a3a273527381732173807387a18621762132a0984096b884a782a721a798b69675617582a3a27381732173807387a1))).map Grid.toRows)
private def box27686_30_gram2755_run32 : Option (Grid 12) := box27686_30_gram2755_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2755_run32_eq : (box27686_30_gram2755_run0.bind (run row27686Orientation.signs 32 0x526363b996b8b39898b686b996b898b696758621762186b996b898b69675617521738621762132a0984096b884a782a721a798b69675617582a3a273527381732173807387a18621762132a0984096b884a782a721a798b69675617582a3a27381732173807387a1)) = box27686_30_gram2755_run32 := by decide +kernel

private def box27686_30_gram2755_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2755_run32.bind (run row27686Orientation.signs 20 0x526363b996b8b39898b686b996b898b696758621762186b996b898b69675617521738621762132a0))).map Grid.toRows)
private def box27686_30_gram2755_run64 : Option (Grid 12) := box27686_30_gram2755_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2755_run64_eq : (box27686_30_gram2755_run32.bind (run row27686Orientation.signs 20 0x526363b996b8b39898b686b996b898b696758621762186b996b898b69675617521738621762132a0)) = box27686_30_gram2755_run64 := by decide +kernel

private theorem box27686_30_gram2755_run : box27686_30_gram2754_left.bind (run row27686Orientation.signs 84 0x526363b996b8b39898b686b996b898b696758621762186b996b898b69675617521738621762132a0984096b884a782a721a798b69675617582a3a273527381732173807387a18621762132a0984096b884a782a721a798b69675617582a3a27381732173807387a1a05150318621762132a0984084a721a7617582a3a2738173217380735073975387a182a1537195415341762132a021a787a3a2738173a07387a175a154a1a371) = box27686_30_gram2755_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x526363b996b8b39898b686b996b898b696758621762186b996b898b69675617521738621762132a0984096b884a782a721a798b69675617582a3a273527381732173807387a18621762132a0984096b884a782a721a798b69675617582a3a27381732173807387a1a05150318621762132a0984084a721a7617582a3a2738173217380735073975387a182a1537195415341762132a021a787a3a2738173a07387a175a154a1a371 box27686_30_gram2755_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x526363b996b8b39898b686b996b898b696758621762186b996b898b69675617521738621762132a0984096b884a782a721a798b69675617582a3a273527381732173807387a18621762132a0984096b884a782a721a798b69675617582a3a27381732173807387a1 box27686_30_gram2755_run32_eq (box27686_30_gram2755_run64_eq))

def box27686_30_gram2755 : Tree 12 := .close 84 0x526363b996b8b39898b686b996b898b696758621762186b996b898b69675617521738621762132a0984096b884a782a721a798b69675617582a3a273527381732173807387a18621762132a0984096b884a782a721a798b69675617582a3a27381732173807387a1a05150318621762132a0984084a721a7617582a3a2738173217380735073975387a182a1537195415341762132a021a787a3a2738173a07387a175a154a1a371
private theorem box27686_30_gram2755_checked : box27686_30_gram2755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2754_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2755_run (by decide +kernel)

private def box27686_30_gram2756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2754_right.bind (run row27686Orientation.signs 32 0x409884a798b6967587a390a380739753a37287a17051954153419731503140318621762132a0a940984086b996b884a743a721a798b661a59675617587a382a390a380a3a27381732173a073507397539543914398a2a37287a182a15371954153414031a6218621762192a032a0a940213043a782a732a721a7617587a382a390a3a2738173a07387a175a154a180a1a471a371))).map Grid.toRows)
private def box27686_30_gram2756_run0 : Option (Grid 12) := box27686_30_gram2756_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2756_run0_eq : (box27686_30_gram2754_right.bind (run row27686Orientation.signs 32 0x409884a798b6967587a390a380739753a37287a17051954153419731503140318621762132a0a940984086b996b884a743a721a798b661a59675617587a382a390a380a3a27381732173a073507397539543914398a2a37287a182a15371954153414031a6218621762192a032a0a940213043a782a732a721a7617587a382a390a3a2738173a07387a175a154a180a1a471a371)) = box27686_30_gram2756_run0 := by decide +kernel

private def box27686_30_gram2756_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2756_run0.bind (run row27686Orientation.signs 32 0x409884a798b6967587a390a380739753a37287a17051954153419731503140318621762132a0a940984086b996b884a743a721a798b661a59675617587a382a390a380a3a27381732173a0735073975395439143))).map Grid.toRows)
private def box27686_30_gram2756_run32 : Option (Grid 12) := box27686_30_gram2756_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2756_run32_eq : (box27686_30_gram2756_run0.bind (run row27686Orientation.signs 32 0x409884a798b6967587a390a380739753a37287a17051954153419731503140318621762132a0a940984086b996b884a743a721a798b661a59675617587a382a390a380a3a27381732173a0735073975395439143)) = box27686_30_gram2756_run32 := by decide +kernel

private def box27686_30_gram2756_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2756_run32.bind (run row27686Orientation.signs 10 0x409884a798b6967587a390a380739753a37287a1))).map Grid.toRows)
private def box27686_30_gram2756_run64 : Option (Grid 12) := box27686_30_gram2756_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2756_run64_eq : (box27686_30_gram2756_run32.bind (run row27686Orientation.signs 10 0x409884a798b6967587a390a380739753a37287a1)) = box27686_30_gram2756_run64 := by decide +kernel

private theorem box27686_30_gram2756_run : box27686_30_gram2754_right.bind (run row27686Orientation.signs 74 0x409884a798b6967587a390a380739753a37287a17051954153419731503140318621762132a0a940984086b996b884a743a721a798b661a59675617587a382a390a380a3a27381732173a073507397539543914398a2a37287a182a15371954153414031a6218621762192a032a0a940213043a782a732a721a7617587a382a390a3a2738173a07387a175a154a180a1a471a371) = box27686_30_gram2756_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x409884a798b6967587a390a380739753a37287a17051954153419731503140318621762132a0a940984086b996b884a743a721a798b661a59675617587a382a390a380a3a27381732173a073507397539543914398a2a37287a182a15371954153414031a6218621762192a032a0a940213043a782a732a721a7617587a382a390a3a2738173a07387a175a154a180a1a471a371 box27686_30_gram2756_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x409884a798b6967587a390a380739753a37287a17051954153419731503140318621762132a0a940984086b996b884a743a721a798b661a59675617587a382a390a380a3a27381732173a0735073975395439143 box27686_30_gram2756_run32_eq (box27686_30_gram2756_run64_eq))

def box27686_30_gram2756 : Tree 12 := .close 74 0x409884a798b6967587a390a380739753a37287a17051954153419731503140318621762132a0a940984086b996b884a743a721a798b661a59675617587a382a390a380a3a27381732173a073507397539543914398a2a37287a182a15371954153414031a6218621762192a032a0a940213043a782a732a721a7617587a382a390a3a2738173a07387a175a154a180a1a471a371
private theorem box27686_30_gram2756_checked : box27686_30_gram2756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2754_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2756_run (by decide +kernel)

def box27686_30_gram2754 : Tree 12 := .split 30 0x827381737621617587a3a372762132a0a940a2732173a073a37232a0a273a073a372973132a0a2739143403132a043a7a273a073a072a37143717031 1 10 (136536296550634) box27686_30_gram2755 box27686_30_gram2756
private theorem box27686_30_gram2754_checked : box27686_30_gram2754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2748_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2754_run box27686_30_gram2754_left_eq box27686_30_gram2754_right_eq box27686_30_gram2755_checked box27686_30_gram2756_checked

def box27686_30_gram2748 : Tree 12 := .split 15 0x61a5a653765363526320321052732173607275a1a4715471537143717031 3 7 (62869152204140) box27686_30_gram2749 box27686_30_gram2754
private theorem box27686_30_gram2748_checked : box27686_30_gram2748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2736_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2748_run box27686_30_gram2748_left_eq box27686_30_gram2748_right_eq box27686_30_gram2749_checked box27686_30_gram2754_checked

def box27686_30_gram2736 : Tree 12 := .split 4 0x43a775a1a471a371 1 7 (-40828986136859) box27686_30_gram2737 box27686_30_gram2748
theorem box27686_30_gram2736_checked : box27686_30_gram2736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2720_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2736_run box27686_30_gram2736_left_eq box27686_30_gram2736_right_eq box27686_30_gram2737_checked box27686_30_gram2748_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
