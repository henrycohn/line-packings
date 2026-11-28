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
private def box27686_28_gram2658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2634_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_28_gram2658_run0 : Option (Grid 12) := box27686_28_gram2658_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2658_run0_eq : (box27686_28_gram2634_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_28_gram2658_run0 := by decide +kernel

private theorem box27686_28_gram2658_run : box27686_28_gram2634_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_28_gram2658_run0 :=
  box27686_28_gram2658_run0_eq

private def box27686_28_gram2658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2658_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram2658_left : Option (Grid 12) := box27686_28_gram2658_leftRows.map Grid.ofRows
private theorem box27686_28_gram2658_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2658_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2658_left := by decide +kernel

private def box27686_28_gram2658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2658_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram2658_right : Option (Grid 12) := box27686_28_gram2658_rightRows.map Grid.ofRows
private theorem box27686_28_gram2658_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2658_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2658_right := by decide +kernel

private def box27686_28_gram2659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2658_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_28_gram2659_run0 : Option (Grid 12) := box27686_28_gram2659_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2659_run0_eq : (box27686_28_gram2658_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_28_gram2659_run0 := by decide +kernel

private theorem box27686_28_gram2659_run : box27686_28_gram2658_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_28_gram2659_run0 :=
  box27686_28_gram2659_run0_eq

private def box27686_28_gram2659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2659_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2659_left : Option (Grid 12) := box27686_28_gram2659_leftRows.map Grid.ofRows
private theorem box27686_28_gram2659_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2659_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram2659_left := by decide +kernel

private def box27686_28_gram2659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2659_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2659_right : Option (Grid 12) := box27686_28_gram2659_rightRows.map Grid.ofRows
private theorem box27686_28_gram2659_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2659_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram2659_right := by decide +kernel

private def box27686_28_gram2660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2659_left.bind (run row27686Orientation.signs 5 0x43a7507375a1a471a371))).map Grid.toRows)
private def box27686_28_gram2660_run0 : Option (Grid 12) := box27686_28_gram2660_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2660_run0_eq : (box27686_28_gram2659_left.bind (run row27686Orientation.signs 5 0x43a7507375a1a471a371)) = box27686_28_gram2660_run0 := by decide +kernel

private theorem box27686_28_gram2660_run : box27686_28_gram2659_left.bind (run row27686Orientation.signs 5 0x43a7507375a1a471a371) = box27686_28_gram2660_run0 :=
  box27686_28_gram2660_run0_eq

private def box27686_28_gram2660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2660_run0 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram2660_left : Option (Grid 12) := box27686_28_gram2660_leftRows.map Grid.ofRows
private theorem box27686_28_gram2660_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2660_run0 0 0 3 7 (85645644171039) false = box27686_28_gram2660_left := by decide +kernel

private def box27686_28_gram2660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2660_run0 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram2660_right : Option (Grid 12) := box27686_28_gram2660_rightRows.map Grid.ofRows
private theorem box27686_28_gram2660_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2660_run0 0 0 3 7 (85645644171039) true = box27686_28_gram2660_right := by decide +kernel

private def box27686_28_gram2661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2660_left.bind (run row27686Orientation.signs 12 0x84932173637250314031327087a3a072a371537143717031))).map Grid.toRows)
private def box27686_28_gram2661_run0 : Option (Grid 12) := box27686_28_gram2661_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2661_run0_eq : (box27686_28_gram2660_left.bind (run row27686Orientation.signs 12 0x84932173637250314031327087a3a072a371537143717031)) = box27686_28_gram2661_run0 := by decide +kernel

private theorem box27686_28_gram2661_run : box27686_28_gram2660_left.bind (run row27686Orientation.signs 12 0x84932173637250314031327087a3a072a371537143717031) = box27686_28_gram2661_run0 :=
  box27686_28_gram2661_run0_eq

private def box27686_28_gram2661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2661_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2661_left : Option (Grid 12) := box27686_28_gram2661_leftRows.map Grid.ofRows
private theorem box27686_28_gram2661_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2661_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2661_left := by decide +kernel

private def box27686_28_gram2661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2661_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2661_right : Option (Grid 12) := box27686_28_gram2661_rightRows.map Grid.ofRows
private theorem box27686_28_gram2661_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2661_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2661_right := by decide +kernel

private def box27686_28_gram2662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2661_left.bind (run row27686Orientation.signs 32 0x86b996b898b698a3967186717621a940984086b996b8967561752173975396719571a0519541973150318621762184a03270984061a5827381738073a65376539143635253717051403184a043a787a35273a073807387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_28_gram2662_run0 : Option (Grid 12) := box27686_28_gram2662_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2662_run0_eq : (box27686_28_gram2661_left.bind (run row27686Orientation.signs 32 0x86b996b898b698a3967186717621a940984086b996b8967561752173975396719571a0519541973150318621762184a03270984061a5827381738073a65376539143635253717051403184a043a787a35273a073807387a175a154a182a1a471a371)) = box27686_28_gram2662_run0 := by decide +kernel

private def box27686_28_gram2662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2662_run0.bind (run row27686Orientation.signs 17 0x86b996b898b698a3967186717621a940984086b996b8967561752173975396719571))).map Grid.toRows)
private def box27686_28_gram2662_run32 : Option (Grid 12) := box27686_28_gram2662_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2662_run32_eq : (box27686_28_gram2662_run0.bind (run row27686Orientation.signs 17 0x86b996b898b698a3967186717621a940984086b996b8967561752173975396719571)) = box27686_28_gram2662_run32 := by decide +kernel

private theorem box27686_28_gram2662_run : box27686_28_gram2661_left.bind (run row27686Orientation.signs 49 0x86b996b898b698a3967186717621a940984086b996b8967561752173975396719571a0519541973150318621762184a03270984061a5827381738073a65376539143635253717051403184a043a787a35273a073807387a175a154a182a1a471a371) = box27686_28_gram2662_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x86b996b898b698a3967186717621a940984086b996b8967561752173975396719571a0519541973150318621762184a03270984061a5827381738073a65376539143635253717051403184a043a787a35273a073807387a175a154a182a1a471a371 box27686_28_gram2662_run0_eq (box27686_28_gram2662_run32_eq)

def box27686_28_gram2662 : Tree 12 := .close 49 0x86b996b898b698a3967186717621a940984086b996b8967561752173975396719571a0519541973150318621762184a03270984061a5827381738073a65376539143635253717051403184a043a787a35273a073807387a175a154a182a1a471a371
private theorem box27686_28_gram2662_checked : box27686_28_gram2662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2661_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2662_run (by decide +kernel)

private def box27686_28_gram2663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2661_right.bind (run row27686Orientation.signs 32 0x826186b996b821a798b66175a2738273817387a196718621762132a021a0984082a76175a27382738173975387a1a051954197315031762184a032a021a761a5a2738173a0738073a6537653914363525371705143a732a787a3527387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_28_gram2663_run0 : Option (Grid 12) := box27686_28_gram2663_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2663_run0_eq : (box27686_28_gram2661_right.bind (run row27686Orientation.signs 32 0x826186b996b821a798b66175a2738273817387a196718621762132a021a0984082a76175a27382738173975387a1a051954197315031762184a032a021a761a5a2738173a0738073a6537653914363525371705143a732a787a3527387a175a154a150a1a471a371)) = box27686_28_gram2663_run0 := by decide +kernel

private def box27686_28_gram2663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2663_run0.bind (run row27686Orientation.signs 20 0x826186b996b821a798b66175a2738273817387a196718621762132a021a0984082a76175a2738273))).map Grid.toRows)
private def box27686_28_gram2663_run32 : Option (Grid 12) := box27686_28_gram2663_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2663_run32_eq : (box27686_28_gram2663_run0.bind (run row27686Orientation.signs 20 0x826186b996b821a798b66175a2738273817387a196718621762132a021a0984082a76175a2738273)) = box27686_28_gram2663_run32 := by decide +kernel

private theorem box27686_28_gram2663_run : box27686_28_gram2661_right.bind (run row27686Orientation.signs 52 0x826186b996b821a798b66175a2738273817387a196718621762132a021a0984082a76175a27382738173975387a1a051954197315031762184a032a021a761a5a2738173a0738073a6537653914363525371705143a732a787a3527387a175a154a150a1a471a371) = box27686_28_gram2663_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x826186b996b821a798b66175a2738273817387a196718621762132a021a0984082a76175a27382738173975387a1a051954197315031762184a032a021a761a5a2738173a0738073a6537653914363525371705143a732a787a3527387a175a154a150a1a471a371 box27686_28_gram2663_run0_eq (box27686_28_gram2663_run32_eq)

def box27686_28_gram2663 : Tree 12 := .close 52 0x826186b996b821a798b66175a2738273817387a196718621762132a021a0984082a76175a27382738173975387a1a051954197315031762184a032a021a761a5a2738173a0738073a6537653914363525371705143a732a787a3527387a175a154a150a1a471a371
private theorem box27686_28_gram2663_checked : box27686_28_gram2663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2661_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2663_run (by decide +kernel)

def box27686_28_gram2661 : Tree 12 := .split 12 0x84932173637250314031327087a3a072a371537143717031 1 10 (124597981196696) box27686_28_gram2662 box27686_28_gram2663
private theorem box27686_28_gram2661_checked : box27686_28_gram2661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2660_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2661_run box27686_28_gram2661_left_eq box27686_28_gram2661_right_eq box27686_28_gram2662_checked box27686_28_gram2663_checked

private def box27686_28_gram2664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2660_right.bind (run row27686Orientation.signs 9 0x63722173765363723270a072537143717031))).map Grid.toRows)
private def box27686_28_gram2664_run0 : Option (Grid 12) := box27686_28_gram2664_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2664_run0_eq : (box27686_28_gram2660_right.bind (run row27686Orientation.signs 9 0x63722173765363723270a072537143717031)) = box27686_28_gram2664_run0 := by decide +kernel

private theorem box27686_28_gram2664_run : box27686_28_gram2660_right.bind (run row27686Orientation.signs 9 0x63722173765363723270a072537143717031) = box27686_28_gram2664_run0 :=
  box27686_28_gram2664_run0_eq

private def box27686_28_gram2664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2664_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2664_left : Option (Grid 12) := box27686_28_gram2664_leftRows.map Grid.ofRows
private theorem box27686_28_gram2664_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2664_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2664_left := by decide +kernel

private def box27686_28_gram2664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2664_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2664_right : Option (Grid 12) := box27686_28_gram2664_rightRows.map Grid.ofRows
private theorem box27686_28_gram2664_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2664_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2664_right := by decide +kernel

private def box27686_28_gram2665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2664_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617586719571762121a0984061759753a05195415031762184a0974061a58493827381738073a6537653914363525371403143a787a3a2735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram2665_run0 : Option (Grid 12) := box27686_28_gram2665_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2665_run0_eq : (box27686_28_gram2664_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617586719571762121a0984061759753a05195415031762184a0974061a58493827381738073a6537653914363525371403143a787a3a2735273a07375a154a1a471a371)) = box27686_28_gram2665_run0 := by decide +kernel

private def box27686_28_gram2665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2665_run0.bind (run row27686Orientation.signs 7 0x826186b996b898b6967561758671))).map Grid.toRows)
private def box27686_28_gram2665_run32 : Option (Grid 12) := box27686_28_gram2665_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2665_run32_eq : (box27686_28_gram2665_run0.bind (run row27686Orientation.signs 7 0x826186b996b898b6967561758671)) = box27686_28_gram2665_run32 := by decide +kernel

private theorem box27686_28_gram2665_run : box27686_28_gram2664_left.bind (run row27686Orientation.signs 39 0x826186b996b898b69675617586719571762121a0984061759753a05195415031762184a0974061a58493827381738073a6537653914363525371403143a787a3a2735273a07375a154a1a471a371) = box27686_28_gram2665_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x826186b996b898b69675617586719571762121a0984061759753a05195415031762184a0974061a58493827381738073a6537653914363525371403143a787a3a2735273a07375a154a1a471a371 box27686_28_gram2665_run0_eq (box27686_28_gram2665_run32_eq)

def box27686_28_gram2665 : Tree 12 := .close 39 0x826186b996b898b69675617586719571762121a0984061759753a05195415031762184a0974061a58493827381738073a6537653914363525371403143a787a3a2735273a07375a154a1a471a371
private theorem box27686_28_gram2665_checked : box27686_28_gram2665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2664_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2665_run (by decide +kernel)

private def box27686_28_gram2666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2664_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671867176219840617597539541762184a0974021a761a58493a27381738073a65376539143635253714031213043a732a787a35273a07375a154a1a371))).map Grid.toRows)
private def box27686_28_gram2666_run0 : Option (Grid 12) := box27686_28_gram2666_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2666_run0_eq : (box27686_28_gram2664_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671867176219840617597539541762184a0974021a761a58493a27381738073a65376539143635253714031213043a732a787a35273a07375a154a1a371)) = box27686_28_gram2666_run0 := by decide +kernel

private def box27686_28_gram2666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2666_run0.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_28_gram2666_run32 : Option (Grid 12) := box27686_28_gram2666_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2666_run32_eq : (box27686_28_gram2666_run0.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_28_gram2666_run32 := by decide +kernel

private theorem box27686_28_gram2666_run : box27686_28_gram2664_right.bind (run row27686Orientation.signs 34 0x86b996b898b69671867176219840617597539541762184a0974021a761a58493a27381738073a65376539143635253714031213043a732a787a35273a07375a154a1a371) = box27686_28_gram2666_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x86b996b898b69671867176219840617597539541762184a0974021a761a58493a27381738073a65376539143635253714031213043a732a787a35273a07375a154a1a371 box27686_28_gram2666_run0_eq (box27686_28_gram2666_run32_eq)

def box27686_28_gram2666 : Tree 12 := .close 34 0x86b996b898b69671867176219840617597539541762184a0974021a761a58493a27381738073a65376539143635253714031213043a732a787a35273a07375a154a1a371
private theorem box27686_28_gram2666_checked : box27686_28_gram2666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2664_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2666_run (by decide +kernel)

def box27686_28_gram2664 : Tree 12 := .split 9 0x63722173765363723270a072537143717031 1 10 (124597981196696) box27686_28_gram2665 box27686_28_gram2666
private theorem box27686_28_gram2664_checked : box27686_28_gram2664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2660_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2664_run box27686_28_gram2664_left_eq box27686_28_gram2664_right_eq box27686_28_gram2665_checked box27686_28_gram2666_checked

def box27686_28_gram2660 : Tree 12 := .split 5 0x43a7507375a1a471a371 3 7 (85645644171039) box27686_28_gram2661 box27686_28_gram2664
private theorem box27686_28_gram2660_checked : box27686_28_gram2660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2659_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2660_run box27686_28_gram2660_left_eq box27686_28_gram2660_right_eq box27686_28_gram2661_checked box27686_28_gram2664_checked

private def box27686_28_gram2667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2659_right.bind (run row27686Orientation.signs 6 0x327075a1a471547143717031))).map Grid.toRows)
private def box27686_28_gram2667_run0 : Option (Grid 12) := box27686_28_gram2667_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2667_run0_eq : (box27686_28_gram2659_right.bind (run row27686Orientation.signs 6 0x327075a1a471547143717031)) = box27686_28_gram2667_run0 := by decide +kernel

private theorem box27686_28_gram2667_run : box27686_28_gram2659_right.bind (run row27686Orientation.signs 6 0x327075a1a471547143717031) = box27686_28_gram2667_run0 :=
  box27686_28_gram2667_run0_eq

private def box27686_28_gram2667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2667_run0 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram2667_left : Option (Grid 12) := box27686_28_gram2667_leftRows.map Grid.ofRows
private theorem box27686_28_gram2667_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2667_run0 0 0 3 7 (85645644171039) false = box27686_28_gram2667_left := by decide +kernel

private def box27686_28_gram2667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2667_run0 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram2667_right : Option (Grid 12) := box27686_28_gram2667_rightRows.map Grid.ofRows
private theorem box27686_28_gram2667_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2667_run0 0 0 3 7 (85645644171039) true = box27686_28_gram2667_right := by decide +kernel

private def box27686_28_gram2668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2667_left.bind (run row27686Orientation.signs 32 0x96b898b6957696b898b6867196b898b6967561758671762196b821a798b696756175a27321738671762132a096b821a798b66175a273217396b898b696758671762198a032a096b821a798b696b898b696756175a27381732173807387a18671762132a096b86175a2738621762198a032a082a721a76175a2738273817321738073975387a19541762132a0a940974021a761a5a27381732173a65376539143635287a1403132a0632043a732a787a3a2735273a073a0726072a37153717031))).map Grid.toRows)
private def box27686_28_gram2668_run0 : Option (Grid 12) := box27686_28_gram2668_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2668_run0_eq : (box27686_28_gram2667_left.bind (run row27686Orientation.signs 32 0x96b898b6957696b898b6867196b898b6967561758671762196b821a798b696756175a27321738671762132a096b821a798b66175a273217396b898b696758671762198a032a096b821a798b696b898b696756175a27381732173807387a18671762132a096b86175a2738621762198a032a082a721a76175a2738273817321738073975387a19541762132a0a940974021a761a5a27381732173a65376539143635287a1403132a0632043a732a787a3a2735273a073a0726072a37153717031)) = box27686_28_gram2668_run0 := by decide +kernel

private def box27686_28_gram2668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2668_run0.bind (run row27686Orientation.signs 32 0x96b898b6957696b898b6867196b898b6967561758671762196b821a798b696756175a27321738671762132a096b821a798b66175a273217396b898b696758671762198a032a096b821a798b696b898b696756175a27381732173807387a18671762132a096b86175a2738621762198a032a082a721a76175a273827381732173))).map Grid.toRows)
private def box27686_28_gram2668_run32 : Option (Grid 12) := box27686_28_gram2668_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2668_run32_eq : (box27686_28_gram2668_run0.bind (run row27686Orientation.signs 32 0x96b898b6957696b898b6867196b898b6967561758671762196b821a798b696756175a27321738671762132a096b821a798b66175a273217396b898b696758671762198a032a096b821a798b696b898b696756175a27381732173807387a18671762132a096b86175a2738621762198a032a082a721a76175a273827381732173)) = box27686_28_gram2668_run32 := by decide +kernel

private def box27686_28_gram2668_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2668_run32.bind (run row27686Orientation.signs 32 0x96b898b6957696b898b6867196b898b6967561758671762196b821a798b696756175a27321738671762132a096b821a798b66175a273217396b898b696758671))).map Grid.toRows)
private def box27686_28_gram2668_run64 : Option (Grid 12) := box27686_28_gram2668_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2668_run64_eq : (box27686_28_gram2668_run32.bind (run row27686Orientation.signs 32 0x96b898b6957696b898b6867196b898b6967561758671762196b821a798b696756175a27321738671762132a096b821a798b66175a273217396b898b696758671)) = box27686_28_gram2668_run64 := by decide +kernel

private theorem box27686_28_gram2668_run : box27686_28_gram2667_left.bind (run row27686Orientation.signs 96 0x96b898b6957696b898b6867196b898b6967561758671762196b821a798b696756175a27321738671762132a096b821a798b66175a273217396b898b696758671762198a032a096b821a798b696b898b696756175a27381732173807387a18671762132a096b86175a2738621762198a032a082a721a76175a2738273817321738073975387a19541762132a0a940974021a761a5a27381732173a65376539143635287a1403132a0632043a732a787a3a2735273a073a0726072a37153717031) = box27686_28_gram2668_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0x96b898b6957696b898b6867196b898b6967561758671762196b821a798b696756175a27321738671762132a096b821a798b66175a273217396b898b696758671762198a032a096b821a798b696b898b696756175a27381732173807387a18671762132a096b86175a2738621762198a032a082a721a76175a2738273817321738073975387a19541762132a0a940974021a761a5a27381732173a65376539143635287a1403132a0632043a732a787a3a2735273a073a0726072a37153717031 box27686_28_gram2668_run0_eq (run_from_eq row27686Orientation.signs 32 32 0x96b898b6957696b898b6867196b898b6967561758671762196b821a798b696756175a27321738671762132a096b821a798b66175a273217396b898b696758671762198a032a096b821a798b696b898b696756175a27381732173807387a18671762132a096b86175a2738621762198a032a082a721a76175a273827381732173 box27686_28_gram2668_run32_eq (box27686_28_gram2668_run64_eq))

private def box27686_28_gram2668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2668_run64 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2668_left : Option (Grid 12) := box27686_28_gram2668_leftRows.map Grid.ofRows
private theorem box27686_28_gram2668_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2668_run64 0 0 1 10 (124597981196696) false = box27686_28_gram2668_left := by decide +kernel

private def box27686_28_gram2668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2668_run64 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2668_right : Option (Grid 12) := box27686_28_gram2668_rightRows.map Grid.ofRows
private theorem box27686_28_gram2668_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2668_run64 0 0 1 10 (124597981196696) true = box27686_28_gram2668_right := by decide +kernel

private def box27686_28_gram2669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2668_left.bind (run row27686Orientation.signs 21 0x826186b996b898b696758273817397538671954186b996b898b695769675617587a375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram2669_run0 : Option (Grid 12) := box27686_28_gram2669_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2669_run0_eq : (box27686_28_gram2668_left.bind (run row27686Orientation.signs 21 0x826186b996b898b696758273817397538671954186b996b898b695769675617587a375a154a1a471a371)) = box27686_28_gram2669_run0 := by decide +kernel

private theorem box27686_28_gram2669_run : box27686_28_gram2668_left.bind (run row27686Orientation.signs 21 0x826186b996b898b696758273817397538671954186b996b898b695769675617587a375a154a1a471a371) = box27686_28_gram2669_run0 :=
  box27686_28_gram2669_run0_eq

def box27686_28_gram2669 : Tree 12 := .close 21 0x826186b996b898b696758273817397538671954186b996b898b695769675617587a375a154a1a471a371
private theorem box27686_28_gram2669_checked : box27686_28_gram2669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2668_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2669_run (by decide +kernel)

private def box27686_28_gram2670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2668_right.bind (run row27686Orientation.signs 28 0x90a898b69675807397538671537195417621a940213086b996b832a721a798b695769675617587a3a2738173a073975387a175a154a1a371))).map Grid.toRows)
private def box27686_28_gram2670_run0 : Option (Grid 12) := box27686_28_gram2670_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2670_run0_eq : (box27686_28_gram2668_right.bind (run row27686Orientation.signs 28 0x90a898b69675807397538671537195417621a940213086b996b832a721a798b695769675617587a3a2738173a073975387a175a154a1a371)) = box27686_28_gram2670_run0 := by decide +kernel

private theorem box27686_28_gram2670_run : box27686_28_gram2668_right.bind (run row27686Orientation.signs 28 0x90a898b69675807397538671537195417621a940213086b996b832a721a798b695769675617587a3a2738173a073975387a175a154a1a371) = box27686_28_gram2670_run0 :=
  box27686_28_gram2670_run0_eq

def box27686_28_gram2670 : Tree 12 := .close 28 0x90a898b69675807397538671537195417621a940213086b996b832a721a798b695769675617587a3a2738173a073975387a175a154a1a371
private theorem box27686_28_gram2670_checked : box27686_28_gram2670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2668_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2670_run (by decide +kernel)

def box27686_28_gram2668 : Tree 12 := .split 96 0x96b898b6957696b898b6867196b898b6967561758671762196b821a798b696756175a27321738671762132a096b821a798b66175a273217396b898b696758671762198a032a096b821a798b696b898b696756175a27381732173807387a18671762132a096b86175a2738621762198a032a082a721a76175a2738273817321738073975387a19541762132a0a940974021a761a5a27381732173a65376539143635287a1403132a0632043a732a787a3a2735273a073a0726072a37153717031 1 10 (124597981196696) box27686_28_gram2669 box27686_28_gram2670
private theorem box27686_28_gram2668_checked : box27686_28_gram2668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2667_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2668_run box27686_28_gram2668_left_eq box27686_28_gram2668_right_eq box27686_28_gram2669_checked box27686_28_gram2670_checked

private def box27686_28_gram2671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2667_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a07380a2a38287329671867182617621213086b996b898b6967561758671762198a032a0a9409740213021a76175a273827381738073975387a140519541762132a0213021a761a5a2738173a65376539143635287a150a1503132a0632043a732a787a3a2735273a0735073a0726072a371537143717031))).map Grid.toRows)
private def box27686_28_gram2671_run0 : Option (Grid 12) := box27686_28_gram2671_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2671_run0_eq : (box27686_28_gram2667_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a07380a2a38287329671867182617621213086b996b898b6967561758671762198a032a0a9409740213021a76175a273827381738073975387a140519541762132a0213021a761a5a2738173a65376539143635287a150a1503132a0632043a732a787a3a2735273a0735073a0726072a371537143717031)) = box27686_28_gram2671_run0 := by decide +kernel

private def box27686_28_gram2671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2671_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a07380a2a38287329671867182617621213086b996b898b6967561758671762198a032a0a9409740213021a76175a2738273817380739753))).map Grid.toRows)
private def box27686_28_gram2671_run32 : Option (Grid 12) := box27686_28_gram2671_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2671_run32_eq : (box27686_28_gram2671_run0.bind (run row27686Orientation.signs 32 0x409884a798b687a380a3a07380a2a38287329671867182617621213086b996b898b6967561758671762198a032a0a9409740213021a76175a2738273817380739753)) = box27686_28_gram2671_run32 := by decide +kernel

private def box27686_28_gram2671_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2671_run32.bind (run row27686Orientation.signs 1 0x4098))).map Grid.toRows)
private def box27686_28_gram2671_run64 : Option (Grid 12) := box27686_28_gram2671_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2671_run64_eq : (box27686_28_gram2671_run32.bind (run row27686Orientation.signs 1 0x4098)) = box27686_28_gram2671_run64 := by decide +kernel

private theorem box27686_28_gram2671_run : box27686_28_gram2667_right.bind (run row27686Orientation.signs 65 0x409884a798b687a380a3a07380a2a38287329671867182617621213086b996b898b6967561758671762198a032a0a9409740213021a76175a273827381738073975387a140519541762132a0213021a761a5a2738173a65376539143635287a150a1503132a0632043a732a787a3a2735273a0735073a0726072a371537143717031) = box27686_28_gram2671_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x409884a798b687a380a3a07380a2a38287329671867182617621213086b996b898b6967561758671762198a032a0a9409740213021a76175a273827381738073975387a140519541762132a0213021a761a5a2738173a65376539143635287a150a1503132a0632043a732a787a3a2735273a0735073a0726072a371537143717031 box27686_28_gram2671_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x409884a798b687a380a3a07380a2a38287329671867182617621213086b996b898b6967561758671762198a032a0a9409740213021a76175a2738273817380739753 box27686_28_gram2671_run32_eq (box27686_28_gram2671_run64_eq))

def box27686_28_gram2671 : Tree 12 := .close 65 0x409884a798b687a380a3a07380a2a38287329671867182617621213086b996b898b6967561758671762198a032a0a9409740213021a76175a273827381738073975387a140519541762132a0213021a761a5a2738173a65376539143635287a150a1503132a0632043a732a787a3a2735273a0735073a0726072a371537143717031
private theorem box27686_28_gram2671_checked : box27686_28_gram2671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2667_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2671_run (by decide +kernel)

def box27686_28_gram2667 : Tree 12 := .split 6 0x327075a1a471547143717031 3 7 (85645644171039) box27686_28_gram2668 box27686_28_gram2671
private theorem box27686_28_gram2667_checked : box27686_28_gram2667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2659_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2667_run box27686_28_gram2667_left_eq box27686_28_gram2667_right_eq box27686_28_gram2668_checked box27686_28_gram2671_checked

def box27686_28_gram2659 : Tree 12 := .split 1 0x54a1 1 7 (-39887057426491) box27686_28_gram2660 box27686_28_gram2667
private theorem box27686_28_gram2659_checked : box27686_28_gram2659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2658_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2659_run box27686_28_gram2659_left_eq box27686_28_gram2659_right_eq box27686_28_gram2660_checked box27686_28_gram2667_checked

private def box27686_28_gram2672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2658_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_28_gram2672_run0 : Option (Grid 12) := box27686_28_gram2672_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2672_run0_eq : (box27686_28_gram2658_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_28_gram2672_run0 := by decide +kernel

private theorem box27686_28_gram2672_run : box27686_28_gram2658_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_28_gram2672_run0 :=
  box27686_28_gram2672_run0_eq

private def box27686_28_gram2672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2672_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2672_left : Option (Grid 12) := box27686_28_gram2672_leftRows.map Grid.ofRows
private theorem box27686_28_gram2672_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2672_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram2672_left := by decide +kernel

private def box27686_28_gram2672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2672_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2672_right : Option (Grid 12) := box27686_28_gram2672_rightRows.map Grid.ofRows
private theorem box27686_28_gram2672_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2672_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram2672_right := by decide +kernel

private def box27686_28_gram2673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2672_left.bind (run row27686Orientation.signs 10 0x705150315471537132a7507375a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram2673_run0 : Option (Grid 12) := box27686_28_gram2673_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2673_run0_eq : (box27686_28_gram2672_left.bind (run row27686Orientation.signs 10 0x705150315471537132a7507375a1a471a3717031)) = box27686_28_gram2673_run0 := by decide +kernel

private theorem box27686_28_gram2673_run : box27686_28_gram2672_left.bind (run row27686Orientation.signs 10 0x705150315471537132a7507375a1a471a3717031) = box27686_28_gram2673_run0 :=
  box27686_28_gram2673_run0_eq

private def box27686_28_gram2673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2673_run0 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram2673_left : Option (Grid 12) := box27686_28_gram2673_leftRows.map Grid.ofRows
private theorem box27686_28_gram2673_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2673_run0 0 0 3 7 (85645644171039) false = box27686_28_gram2673_left := by decide +kernel

private def box27686_28_gram2673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2673_run0 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram2673_right : Option (Grid 12) := box27686_28_gram2673_rightRows.map Grid.ofRows
private theorem box27686_28_gram2673_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2673_run0 0 0 3 7 (85645644171039) true = box27686_28_gram2673_right := by decide +kernel

private def box27686_28_gram2674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2673_left.bind (run row27686Orientation.signs 32 0x2186617575a382a3a2738173a382a3728732826186b996b898b696718621762198a032a086b996b898b661a582a3a27381738073a372a67196718621762198a032a0213021a7617587a382a3a27381738073a37287a182a1762132a0213021a76175a2738273762132a0a9409740213021a761a5a2739753a65376536352a05195415031403132a032a787a3a2735273a07391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2674_run0 : Option (Grid 12) := box27686_28_gram2674_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2674_run0_eq : (box27686_28_gram2673_left.bind (run row27686Orientation.signs 32 0x2186617575a382a3a2738173a382a3728732826186b996b898b696718621762198a032a086b996b898b661a582a3a27381738073a372a67196718621762198a032a0213021a7617587a382a3a27381738073a37287a182a1762132a0213021a76175a2738273762132a0a9409740213021a761a5a2739753a65376536352a05195415031403132a032a787a3a2735273a07391436372a072a3715371437170313270)) = box27686_28_gram2674_run0 := by decide +kernel

private def box27686_28_gram2674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2674_run0.bind (run row27686Orientation.signs 32 0x2186617575a382a3a2738173a382a3728732826186b996b898b696718621762198a032a086b996b898b661a582a3a27381738073a372a67196718621762198a032a0213021a7617587a382a3a27381738073a37287a182a1762132a0213021a76175))).map Grid.toRows)
private def box27686_28_gram2674_run32 : Option (Grid 12) := box27686_28_gram2674_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2674_run32_eq : (box27686_28_gram2674_run0.bind (run row27686Orientation.signs 32 0x2186617575a382a3a2738173a382a3728732826186b996b898b696718621762198a032a086b996b898b661a582a3a27381738073a372a67196718621762198a032a0213021a7617587a382a3a27381738073a37287a182a1762132a0213021a76175)) = box27686_28_gram2674_run32 := by decide +kernel

private def box27686_28_gram2674_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2674_run32.bind (run row27686Orientation.signs 17 0x2186617575a382a3a2738173a382a3728732826186b996b898b696718621762198a0))).map Grid.toRows)
private def box27686_28_gram2674_run64 : Option (Grid 12) := box27686_28_gram2674_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2674_run64_eq : (box27686_28_gram2674_run32.bind (run row27686Orientation.signs 17 0x2186617575a382a3a2738173a382a3728732826186b996b898b696718621762198a0)) = box27686_28_gram2674_run64 := by decide +kernel

private theorem box27686_28_gram2674_run : box27686_28_gram2673_left.bind (run row27686Orientation.signs 81 0x2186617575a382a3a2738173a382a3728732826186b996b898b696718621762198a032a086b996b898b661a582a3a27381738073a372a67196718621762198a032a0213021a7617587a382a3a27381738073a37287a182a1762132a0213021a76175a2738273762132a0a9409740213021a761a5a2739753a65376536352a05195415031403132a032a787a3a2735273a07391436372a072a3715371437170313270) = box27686_28_gram2674_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x2186617575a382a3a2738173a382a3728732826186b996b898b696718621762198a032a086b996b898b661a582a3a27381738073a372a67196718621762198a032a0213021a7617587a382a3a27381738073a37287a182a1762132a0213021a76175a2738273762132a0a9409740213021a761a5a2739753a65376536352a05195415031403132a032a787a3a2735273a07391436372a072a3715371437170313270 box27686_28_gram2674_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x2186617575a382a3a2738173a382a3728732826186b996b898b696718621762198a032a086b996b898b661a582a3a27381738073a372a67196718621762198a032a0213021a7617587a382a3a27381738073a37287a182a1762132a0213021a76175 box27686_28_gram2674_run32_eq (box27686_28_gram2674_run64_eq))

def box27686_28_gram2674 : Tree 12 := .close 81 0x2186617575a382a3a2738173a382a3728732826186b996b898b696718621762198a032a086b996b898b661a582a3a27381738073a372a67196718621762198a032a0213021a7617587a382a3a27381738073a37287a182a1762132a0213021a76175a2738273762132a0a9409740213021a761a5a2739753a65376536352a05195415031403132a032a787a3a2735273a07391436372a072a3715371437170313270
private theorem box27686_28_gram2674_checked : box27686_28_gram2674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2673_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2674_run (by decide +kernel)

private def box27686_28_gram2675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2673_right.bind (run row27686Orientation.signs 32 0xa29898b682a38673a273a382a3729671637182619231762163212130321086b996b821a798b661a587a382a3a2738173a372a6719671862176212130321021a7617587a382a3a2738273a37282a1762198a032a0a94097402130321021a761a5a27380739753a65376536352a05195415031403132a0213032a787a3a2735273a07391436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2675_run0 : Option (Grid 12) := box27686_28_gram2675_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2675_run0_eq : (box27686_28_gram2673_right.bind (run row27686Orientation.signs 32 0xa29898b682a38673a273a382a3729671637182619231762163212130321086b996b821a798b661a587a382a3a2738173a372a6719671862176212130321021a7617587a382a3a2738273a37282a1762198a032a0a94097402130321021a761a5a27380739753a65376536352a05195415031403132a0213032a787a3a2735273a07391436372a072a3715371437170313270)) = box27686_28_gram2675_run0 := by decide +kernel

private def box27686_28_gram2675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2675_run0.bind (run row27686Orientation.signs 32 0xa29898b682a38673a273a382a3729671637182619231762163212130321086b996b821a798b661a587a382a3a2738173a372a6719671862176212130321021a7617587a382a3a2738273a37282a1762198a0))).map Grid.toRows)
private def box27686_28_gram2675_run32 : Option (Grid 12) := box27686_28_gram2675_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2675_run32_eq : (box27686_28_gram2675_run0.bind (run row27686Orientation.signs 32 0xa29898b682a38673a273a382a3729671637182619231762163212130321086b996b821a798b661a587a382a3a2738173a372a6719671862176212130321021a7617587a382a3a2738273a37282a1762198a0)) = box27686_28_gram2675_run32 := by decide +kernel

private def box27686_28_gram2675_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2675_run32.bind (run row27686Orientation.signs 9 0xa29898b682a38673a273a382a37296716371))).map Grid.toRows)
private def box27686_28_gram2675_run64 : Option (Grid 12) := box27686_28_gram2675_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2675_run64_eq : (box27686_28_gram2675_run32.bind (run row27686Orientation.signs 9 0xa29898b682a38673a273a382a37296716371)) = box27686_28_gram2675_run64 := by decide +kernel

private theorem box27686_28_gram2675_run : box27686_28_gram2673_right.bind (run row27686Orientation.signs 73 0xa29898b682a38673a273a382a3729671637182619231762163212130321086b996b821a798b661a587a382a3a2738173a372a6719671862176212130321021a7617587a382a3a2738273a37282a1762198a032a0a94097402130321021a761a5a27380739753a65376536352a05195415031403132a0213032a787a3a2735273a07391436372a072a3715371437170313270) = box27686_28_gram2675_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xa29898b682a38673a273a382a3729671637182619231762163212130321086b996b821a798b661a587a382a3a2738173a372a6719671862176212130321021a7617587a382a3a2738273a37282a1762198a032a0a94097402130321021a761a5a27380739753a65376536352a05195415031403132a0213032a787a3a2735273a07391436372a072a3715371437170313270 box27686_28_gram2675_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xa29898b682a38673a273a382a3729671637182619231762163212130321086b996b821a798b661a587a382a3a2738173a372a6719671862176212130321021a7617587a382a3a2738273a37282a1762198a0 box27686_28_gram2675_run32_eq (box27686_28_gram2675_run64_eq))

def box27686_28_gram2675 : Tree 12 := .close 73 0xa29898b682a38673a273a382a3729671637182619231762163212130321086b996b821a798b661a587a382a3a2738173a372a6719671862176212130321021a7617587a382a3a2738273a37282a1762198a032a0a94097402130321021a761a5a27380739753a65376536352a05195415031403132a0213032a787a3a2735273a07391436372a072a3715371437170313270
private theorem box27686_28_gram2675_checked : box27686_28_gram2675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2673_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2675_run (by decide +kernel)

def box27686_28_gram2673 : Tree 12 := .split 10 0x705150315471537132a7507375a1a471a3717031 3 7 (85645644171039) box27686_28_gram2674 box27686_28_gram2675
private theorem box27686_28_gram2673_checked : box27686_28_gram2673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2672_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2673_run box27686_28_gram2673_left_eq box27686_28_gram2673_right_eq box27686_28_gram2674_checked box27686_28_gram2675_checked

private def box27686_28_gram2676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2672_right.bind (run row27686Orientation.signs 21 0x312032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a2733270213032a7a3717031))).map Grid.toRows)
private def box27686_28_gram2676_run0 : Option (Grid 12) := box27686_28_gram2676_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2676_run0_eq : (box27686_28_gram2672_right.bind (run row27686Orientation.signs 21 0x312032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a2733270213032a7a3717031)) = box27686_28_gram2676_run0 := by decide +kernel

private theorem box27686_28_gram2676_run : box27686_28_gram2672_right.bind (run row27686Orientation.signs 21 0x312032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a2733270213032a7a3717031) = box27686_28_gram2676_run0 :=
  box27686_28_gram2676_run0_eq

def box27686_28_gram2676 : Tree 12 := .close 21 0x312032a721a7a273a372a3212130321021a7a273a372a2712130321021a7a2733270213032a7a3717031
private theorem box27686_28_gram2676_checked : box27686_28_gram2676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2672_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2676_run (by decide +kernel)

def box27686_28_gram2672 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-39887057426491) box27686_28_gram2673 box27686_28_gram2676
private theorem box27686_28_gram2672_checked : box27686_28_gram2672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2658_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2672_run box27686_28_gram2672_left_eq box27686_28_gram2672_right_eq box27686_28_gram2673_checked box27686_28_gram2676_checked

def box27686_28_gram2658 : Tree 12 := .split 3 0x923032707031 1 10 (130234429369519) box27686_28_gram2659 box27686_28_gram2672
theorem box27686_28_gram2658_checked : box27686_28_gram2658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2634_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2658_run box27686_28_gram2658_left_eq box27686_28_gram2658_right_eq box27686_28_gram2659_checked box27686_28_gram2672_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
