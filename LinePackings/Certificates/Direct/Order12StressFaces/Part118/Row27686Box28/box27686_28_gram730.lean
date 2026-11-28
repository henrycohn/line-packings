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
private def box27686_28_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram729_left.bind (run row27686Orientation.signs 5 0x40313270537143717031))).map Grid.toRows)
private def box27686_28_gram730_run0 : Option (Grid 12) := box27686_28_gram730_run0Rows.map Grid.ofRows
private theorem box27686_28_gram730_run0_eq : (box27686_28_gram729_left.bind (run row27686Orientation.signs 5 0x40313270537143717031)) = box27686_28_gram730_run0 := by decide +kernel

private theorem box27686_28_gram730_run : box27686_28_gram729_left.bind (run row27686Orientation.signs 5 0x40313270537143717031) = box27686_28_gram730_run0 :=
  box27686_28_gram730_run0_eq

private def box27686_28_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram730_run0 0 0 1 10 (129970111187522) false).map Grid.toRows)
private def box27686_28_gram730_left : Option (Grid 12) := box27686_28_gram730_leftRows.map Grid.ofRows
private theorem box27686_28_gram730_left_eq : splitChild? row27686Orientation.signs box27686_28_gram730_run0 0 0 1 10 (129970111187522) false = box27686_28_gram730_left := by decide +kernel

private def box27686_28_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram730_run0 0 0 1 10 (129970111187522) true).map Grid.toRows)
private def box27686_28_gram730_right : Option (Grid 12) := box27686_28_gram730_rightRows.map Grid.ofRows
private theorem box27686_28_gram730_right_eq : splitChild? row27686Orientation.signs box27686_28_gram730_run0 0 0 1 10 (129970111187522) true = box27686_28_gram730_right := by decide +kernel

private def box27686_28_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram730_left.bind (run row27686Orientation.signs 22 0xa94098408493a98398406320807398539543605284715471537184a787a35273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_28_gram731_run0 : Option (Grid 12) := box27686_28_gram731_run0Rows.map Grid.ofRows
private theorem box27686_28_gram731_run0_eq : (box27686_28_gram730_left.bind (run row27686Orientation.signs 22 0xa94098408493a98398406320807398539543605284715471537184a787a35273a073507387a175a1a471a371)) = box27686_28_gram731_run0 := by decide +kernel

private theorem box27686_28_gram731_run : box27686_28_gram730_left.bind (run row27686Orientation.signs 22 0xa94098408493a98398406320807398539543605284715471537184a787a35273a073507387a175a1a471a371) = box27686_28_gram731_run0 :=
  box27686_28_gram731_run0_eq

private def box27686_28_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram731_run0 0 0 3 7 (-8448877442674) false).map Grid.toRows)
private def box27686_28_gram731_left : Option (Grid 12) := box27686_28_gram731_leftRows.map Grid.ofRows
private theorem box27686_28_gram731_left_eq : splitChild? row27686Orientation.signs box27686_28_gram731_run0 0 0 3 7 (-8448877442674) false = box27686_28_gram731_left := by decide +kernel

private def box27686_28_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram731_run0 0 0 3 7 (-8448877442674) true).map Grid.toRows)
private def box27686_28_gram731_right : Option (Grid 12) := box27686_28_gram731_rightRows.map Grid.ofRows
private theorem box27686_28_gram731_right_eq : splitChild? row27686Orientation.signs box27686_28_gram731_run0 0 0 3 7 (-8448877442674) true = box27686_28_gram731_right := by decide +kernel

private def box27686_28_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram731_left.bind (run row27686Orientation.signs 32 0x96b88621827381738741817384718741a6758173763296a18471874161a5a67598738173a653635284718741a940974052738173217397314031327087a390a38493a983a0739143a371537143717031))).map Grid.toRows)
private def box27686_28_gram732_run0 : Option (Grid 12) := box27686_28_gram732_run0Rows.map Grid.ofRows
private theorem box27686_28_gram732_run0_eq : (box27686_28_gram731_left.bind (run row27686Orientation.signs 32 0x96b88621827381738741817384718741a6758173763296a18471874161a5a67598738173a653635284718741a940974052738173217397314031327087a390a38493a983a0739143a371537143717031)) = box27686_28_gram732_run0 := by decide +kernel

private def box27686_28_gram732_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram732_run0.bind (run row27686Orientation.signs 8 0x96b88621827381738741817384718741))).map Grid.toRows)
private def box27686_28_gram732_run32 : Option (Grid 12) := box27686_28_gram732_run32Rows.map Grid.ofRows
private theorem box27686_28_gram732_run32_eq : (box27686_28_gram732_run0.bind (run row27686Orientation.signs 8 0x96b88621827381738741817384718741)) = box27686_28_gram732_run32 := by decide +kernel

private theorem box27686_28_gram732_run : box27686_28_gram731_left.bind (run row27686Orientation.signs 40 0x96b88621827381738741817384718741a6758173763296a18471874161a5a67598738173a653635284718741a940974052738173217397314031327087a390a38493a983a0739143a371537143717031) = box27686_28_gram732_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x96b88621827381738741817384718741a6758173763296a18471874161a5a67598738173a653635284718741a940974052738173217397314031327087a390a38493a983a0739143a371537143717031 box27686_28_gram732_run0_eq (box27686_28_gram732_run32_eq)

private def box27686_28_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram732_run32 0 0 1 7 (-90779292159762) false).map Grid.toRows)
private def box27686_28_gram732_left : Option (Grid 12) := box27686_28_gram732_leftRows.map Grid.ofRows
private theorem box27686_28_gram732_left_eq : splitChild? row27686Orientation.signs box27686_28_gram732_run32 0 0 1 7 (-90779292159762) false = box27686_28_gram732_left := by decide +kernel

private def box27686_28_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram732_run32 0 0 1 7 (-90779292159762) true).map Grid.toRows)
private def box27686_28_gram732_right : Option (Grid 12) := box27686_28_gram732_rightRows.map Grid.ofRows
private theorem box27686_28_gram732_right_eq : splitChild? row27686Orientation.signs box27686_28_gram732_run32 0 0 1 7 (-90779292159762) true = box27686_28_gram732_right := by decide +kernel

private def box27686_28_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram732_left.bind (run row27686Orientation.signs 27 0x86528532857153718261874186b996b8529696a561a5a675957498a397a396a395a392a382a3a983a2735273a65375a15471a3716371))).map Grid.toRows)
private def box27686_28_gram733_run0 : Option (Grid 12) := box27686_28_gram733_run0Rows.map Grid.ofRows
private theorem box27686_28_gram733_run0_eq : (box27686_28_gram732_left.bind (run row27686Orientation.signs 27 0x86528532857153718261874186b996b8529696a561a5a675957498a397a396a395a392a382a3a983a2735273a65375a15471a3716371)) = box27686_28_gram733_run0 := by decide +kernel

private theorem box27686_28_gram733_run : box27686_28_gram732_left.bind (run row27686Orientation.signs 27 0x86528532857153718261874186b996b8529696a561a5a675957498a397a396a395a392a382a3a983a2735273a65375a15471a3716371) = box27686_28_gram733_run0 :=
  box27686_28_gram733_run0_eq

def box27686_28_gram733 : Tree 12 := .close 27 0x86528532857153718261874186b996b8529696a561a5a675957498a397a396a395a392a382a3a983a2735273a65375a15471a3716371
private theorem box27686_28_gram733_checked : box27686_28_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram732_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram733_run (by decide +kernel)

private def box27686_28_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram732_right.bind (run row27686Orientation.signs 32 0x819696a586a561a5a695a6859574917498a3a6939783987385739562635254715371874192a03270a94086b987a396a390a38493a983a27352738173a073a653635275a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram734_run0 : Option (Grid 12) := box27686_28_gram734_run0Rows.map Grid.ofRows
private theorem box27686_28_gram734_run0_eq : (box27686_28_gram732_right.bind (run row27686Orientation.signs 32 0x819696a586a561a5a695a6859574917498a3a6939783987385739562635254715371874192a03270a94086b987a396a390a38493a983a27352738173a073a653635275a1a4718471a3716371537143717031)) = box27686_28_gram734_run0 := by decide +kernel

private def box27686_28_gram734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram734_run0.bind (run row27686Orientation.signs 9 0x819696a586a561a5a695a6859574917498a3))).map Grid.toRows)
private def box27686_28_gram734_run32 : Option (Grid 12) := box27686_28_gram734_run32Rows.map Grid.ofRows
private theorem box27686_28_gram734_run32_eq : (box27686_28_gram734_run0.bind (run row27686Orientation.signs 9 0x819696a586a561a5a695a6859574917498a3)) = box27686_28_gram734_run32 := by decide +kernel

private theorem box27686_28_gram734_run : box27686_28_gram732_right.bind (run row27686Orientation.signs 41 0x819696a586a561a5a695a6859574917498a3a6939783987385739562635254715371874192a03270a94086b987a396a390a38493a983a27352738173a073a653635275a1a4718471a3716371537143717031) = box27686_28_gram734_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x819696a586a561a5a695a6859574917498a3a6939783987385739562635254715371874192a03270a94086b987a396a390a38493a983a27352738173a073a653635275a1a4718471a3716371537143717031 box27686_28_gram734_run0_eq (box27686_28_gram734_run32_eq)

def box27686_28_gram734 : Tree 12 := .close 41 0x819696a586a561a5a695a6859574917498a3a6939783987385739562635254715371874192a03270a94086b987a396a390a38493a983a27352738173a073a653635275a1a4718471a3716371537143717031
private theorem box27686_28_gram734_checked : box27686_28_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram732_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram734_run (by decide +kernel)

def box27686_28_gram732 : Tree 12 := .split 40 0x96b88621827381738741817384718741a6758173763296a18471874161a5a67598738173a653635284718741a940974052738173217397314031327087a390a38493a983a0739143a371537143717031 1 7 (-90779292159762) box27686_28_gram733 box27686_28_gram734
private theorem box27686_28_gram732_checked : box27686_28_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram731_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram732_run box27686_28_gram732_left_eq box27686_28_gram732_right_eq box27686_28_gram733_checked box27686_28_gram734_checked

private def box27686_28_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram731_right.bind (run row27686Orientation.signs 32 0x529696a5a693956296b8862186b996b861a5987382738173a653635296718741862192a0a940974061a59574917492a39783a2738273527381732173a6537653635287414031327097a387a390a38493a98352738173a073a3716371437170313270))).map Grid.toRows)
private def box27686_28_gram735_run0 : Option (Grid 12) := box27686_28_gram735_run0Rows.map Grid.ofRows
private theorem box27686_28_gram735_run0_eq : (box27686_28_gram731_right.bind (run row27686Orientation.signs 32 0x529696a5a693956296b8862186b996b861a5987382738173a653635296718741862192a0a940974061a59574917492a39783a2738273527381732173a6537653635287414031327097a387a390a38493a98352738173a073a3716371437170313270)) = box27686_28_gram735_run0 := by decide +kernel

private def box27686_28_gram735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram735_run0.bind (run row27686Orientation.signs 17 0x529696a5a693956296b8862186b996b861a5987382738173a6536352967187418621))).map Grid.toRows)
private def box27686_28_gram735_run32 : Option (Grid 12) := box27686_28_gram735_run32Rows.map Grid.ofRows
private theorem box27686_28_gram735_run32_eq : (box27686_28_gram735_run0.bind (run row27686Orientation.signs 17 0x529696a5a693956296b8862186b996b861a5987382738173a6536352967187418621)) = box27686_28_gram735_run32 := by decide +kernel

private theorem box27686_28_gram735_run : box27686_28_gram731_right.bind (run row27686Orientation.signs 49 0x529696a5a693956296b8862186b996b861a5987382738173a653635296718741862192a0a940974061a59574917492a39783a2738273527381732173a6537653635287414031327097a387a390a38493a98352738173a073a3716371437170313270) = box27686_28_gram735_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x529696a5a693956296b8862186b996b861a5987382738173a653635296718741862192a0a940974061a59574917492a39783a2738273527381732173a6537653635287414031327097a387a390a38493a98352738173a073a3716371437170313270 box27686_28_gram735_run0_eq (box27686_28_gram735_run32_eq)

def box27686_28_gram735 : Tree 12 := .close 49 0x529696a5a693956296b8862186b996b861a5987382738173a653635296718741862192a0a940974061a59574917492a39783a2738273527381732173a6537653635287414031327097a387a390a38493a98352738173a073a3716371437170313270
private theorem box27686_28_gram735_checked : box27686_28_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram731_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram735_run (by decide +kernel)

def box27686_28_gram731 : Tree 12 := .split 22 0xa94098408493a98398406320807398539543605284715471537184a787a35273a073507387a175a1a471a371 3 7 (-8448877442674) box27686_28_gram732 box27686_28_gram735
private theorem box27686_28_gram731_checked : box27686_28_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram730_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram731_run box27686_28_gram731_left_eq box27686_28_gram731_right_eq box27686_28_gram732_checked box27686_28_gram735_checked

private def box27686_28_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram730_right.bind (run row27686Orientation.signs 12 0x6320605284a787a3527350739853954387a175a154a1a471))).map Grid.toRows)
private def box27686_28_gram736_run0 : Option (Grid 12) := box27686_28_gram736_run0Rows.map Grid.ofRows
private theorem box27686_28_gram736_run0_eq : (box27686_28_gram730_right.bind (run row27686Orientation.signs 12 0x6320605284a787a3527350739853954387a175a154a1a471)) = box27686_28_gram736_run0 := by decide +kernel

private theorem box27686_28_gram736_run : box27686_28_gram730_right.bind (run row27686Orientation.signs 12 0x6320605284a787a3527350739853954387a175a154a1a471) = box27686_28_gram736_run0 :=
  box27686_28_gram736_run0_eq

private def box27686_28_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram736_run0 0 0 3 7 (-8448877442674) false).map Grid.toRows)
private def box27686_28_gram736_left : Option (Grid 12) := box27686_28_gram736_leftRows.map Grid.ofRows
private theorem box27686_28_gram736_left_eq : splitChild? row27686Orientation.signs box27686_28_gram736_run0 0 0 3 7 (-8448877442674) false = box27686_28_gram736_left := by decide +kernel

private def box27686_28_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram736_run0 0 0 3 7 (-8448877442674) true).map Grid.toRows)
private def box27686_28_gram736_right : Option (Grid 12) := box27686_28_gram736_rightRows.map Grid.ofRows
private theorem box27686_28_gram736_right_eq : splitChild? row27686Orientation.signs box27686_28_gram736_run0 0 0 3 7 (-8448877442674) true = box27686_28_gram736_right := by decide +kernel

private def box27686_28_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram736_left.bind (run row27686Orientation.signs 19 0x7632a94098408493635260525273807384715371a05150314031327087a375a3a37143717031))).map Grid.toRows)
private def box27686_28_gram737_run0 : Option (Grid 12) := box27686_28_gram737_run0Rows.map Grid.ofRows
private theorem box27686_28_gram737_run0_eq : (box27686_28_gram736_left.bind (run row27686Orientation.signs 19 0x7632a94098408493635260525273807384715371a05150314031327087a375a3a37143717031)) = box27686_28_gram737_run0 := by decide +kernel

private theorem box27686_28_gram737_run : box27686_28_gram736_left.bind (run row27686Orientation.signs 19 0x7632a94098408493635260525273807384715371a05150314031327087a375a3a37143717031) = box27686_28_gram737_run0 :=
  box27686_28_gram737_run0_eq

private def box27686_28_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram737_run0 0 0 1 7 (-90779292159762) false).map Grid.toRows)
private def box27686_28_gram737_left : Option (Grid 12) := box27686_28_gram737_leftRows.map Grid.ofRows
private theorem box27686_28_gram737_left_eq : splitChild? row27686Orientation.signs box27686_28_gram737_run0 0 0 1 7 (-90779292159762) false = box27686_28_gram737_left := by decide +kernel

private def box27686_28_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram737_run0 0 0 1 7 (-90779292159762) true).map Grid.toRows)
private def box27686_28_gram737_right : Option (Grid 12) := box27686_28_gram737_rightRows.map Grid.ofRows
private theorem box27686_28_gram737_right_eq : splitChild? row27686Orientation.signs box27686_28_gram737_run0 0 0 1 7 (-90779292159762) true = box27686_28_gram737_right := by decide +kernel

private def box27686_28_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram737_left.bind (run row27686Orientation.signs 32 0x98b6987396737692635286216321974086b961a596a392a39873a2738273527381732173a6536352403196703270a9409740a67597a387a375a390a3a9835273a0737653a471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram738_run0 : Option (Grid 12) := box27686_28_gram738_run0Rows.map Grid.ofRows
private theorem box27686_28_gram738_run0_eq : (box27686_28_gram737_left.bind (run row27686Orientation.signs 32 0x98b6987396737692635286216321974086b961a596a392a39873a2738273527381732173a6536352403196703270a9409740a67597a387a375a390a3a9835273a0737653a471a3716371537143717031)) = box27686_28_gram738_run0 := by decide +kernel

private def box27686_28_gram738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram738_run0.bind (run row27686Orientation.signs 8 0x98b69873967376926352862163219740))).map Grid.toRows)
private def box27686_28_gram738_run32 : Option (Grid 12) := box27686_28_gram738_run32Rows.map Grid.ofRows
private theorem box27686_28_gram738_run32_eq : (box27686_28_gram738_run0.bind (run row27686Orientation.signs 8 0x98b69873967376926352862163219740)) = box27686_28_gram738_run32 := by decide +kernel

private theorem box27686_28_gram738_run : box27686_28_gram737_left.bind (run row27686Orientation.signs 40 0x98b6987396737692635286216321974086b961a596a392a39873a2738273527381732173a6536352403196703270a9409740a67597a387a375a390a3a9835273a0737653a471a3716371537143717031) = box27686_28_gram738_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b6987396737692635286216321974086b961a596a392a39873a2738273527381732173a6536352403196703270a9409740a67597a387a375a390a3a9835273a0737653a471a3716371537143717031 box27686_28_gram738_run0_eq (box27686_28_gram738_run32_eq)

def box27686_28_gram738 : Tree 12 := .close 40 0x98b6987396737692635286216321974086b961a596a392a39873a2738273527381732173a6536352403196703270a9409740a67597a387a375a390a3a9835273a0737653a471a3716371537143717031
private theorem box27686_28_gram738_checked : box27686_28_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram737_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram738_run (by decide +kernel)

private def box27686_28_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram737_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a67598739673862176216321a940974086b961a596a375a39873827381732173a65376536352763287a182a19671537140313270a9409840974061a5a67597a387a375a390a38493a983a273527381732173a073a65376539143635287a175a1a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram739_run0 : Option (Grid 12) := box27686_28_gram739_run0Rows.map Grid.ofRows
private theorem box27686_28_gram739_run0_eq : (box27686_28_gram737_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a67598739673862176216321a940974086b961a596a375a39873827381732173a65376536352763287a182a19671537140313270a9409840974061a5a67597a387a375a390a38493a983a273527381732173a073a65376539143635287a175a1a3716371537143717031)) = box27686_28_gram739_run0 := by decide +kernel

private def box27686_28_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram739_run0.bind (run row27686Orientation.signs 24 0x63a996b898b6a67598739673862176216321a940974086b961a596a375a39873827381732173a65376536352763287a1))).map Grid.toRows)
private def box27686_28_gram739_run32 : Option (Grid 12) := box27686_28_gram739_run32Rows.map Grid.ofRows
private theorem box27686_28_gram739_run32_eq : (box27686_28_gram739_run0.bind (run row27686Orientation.signs 24 0x63a996b898b6a67598739673862176216321a940974086b961a596a375a39873827381732173a65376536352763287a1)) = box27686_28_gram739_run32 := by decide +kernel

private theorem box27686_28_gram739_run : box27686_28_gram737_right.bind (run row27686Orientation.signs 56 0x63a996b898b6a67598739673862176216321a940974086b961a596a375a39873827381732173a65376536352763287a182a19671537140313270a9409840974061a5a67597a387a375a390a38493a983a273527381732173a073a65376539143635287a175a1a3716371537143717031) = box27686_28_gram739_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63a996b898b6a67598739673862176216321a940974086b961a596a375a39873827381732173a65376536352763287a182a19671537140313270a9409840974061a5a67597a387a375a390a38493a983a273527381732173a073a65376539143635287a175a1a3716371537143717031 box27686_28_gram739_run0_eq (box27686_28_gram739_run32_eq)

def box27686_28_gram739 : Tree 12 := .close 56 0x63a996b898b6a67598739673862176216321a940974086b961a596a375a39873827381732173a65376536352763287a182a19671537140313270a9409840974061a5a67597a387a375a390a38493a983a273527381732173a073a65376539143635287a175a1a3716371537143717031
private theorem box27686_28_gram739_checked : box27686_28_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram737_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram739_run (by decide +kernel)

def box27686_28_gram737 : Tree 12 := .split 19 0x7632a94098408493635260525273807384715371a05150314031327087a375a3a37143717031 1 7 (-90779292159762) box27686_28_gram738 box27686_28_gram739
private theorem box27686_28_gram737_checked : box27686_28_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram736_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram737_run box27686_28_gram737_left_eq box27686_28_gram737_right_eq box27686_28_gram738_checked box27686_28_gram739_checked

private def box27686_28_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram736_right.bind (run row27686Orientation.signs 20 0x984090a38493a983527380738471537140313270a940984087a375a38493a0738073a37143717031))).map Grid.toRows)
private def box27686_28_gram740_run0 : Option (Grid 12) := box27686_28_gram740_run0Rows.map Grid.ofRows
private theorem box27686_28_gram740_run0_eq : (box27686_28_gram736_right.bind (run row27686Orientation.signs 20 0x984090a38493a983527380738471537140313270a940984087a375a38493a0738073a37143717031)) = box27686_28_gram740_run0 := by decide +kernel

private theorem box27686_28_gram740_run : box27686_28_gram736_right.bind (run row27686Orientation.signs 20 0x984090a38493a983527380738471537140313270a940984087a375a38493a0738073a37143717031) = box27686_28_gram740_run0 :=
  box27686_28_gram740_run0_eq

private def box27686_28_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram740_run0 0 0 1 7 (-90779292159762) false).map Grid.toRows)
private def box27686_28_gram740_left : Option (Grid 12) := box27686_28_gram740_leftRows.map Grid.ofRows
private theorem box27686_28_gram740_left_eq : splitChild? row27686Orientation.signs box27686_28_gram740_run0 0 0 1 7 (-90779292159762) false = box27686_28_gram740_left := by decide +kernel

private def box27686_28_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram740_run0 0 0 1 7 (-90779292159762) true).map Grid.toRows)
private def box27686_28_gram740_right : Option (Grid 12) := box27686_28_gram740_rightRows.map Grid.ofRows
private theorem box27686_28_gram740_right_eq : splitChild? row27686Orientation.signs box27686_28_gram740_run0 0 0 1 7 (-90779292159762) true = box27686_28_gram740_right := by decide +kernel

private def box27686_28_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram740_left.bind (run row27686Orientation.signs 32 0x769396837683635286217621974086b9529661a592a39873967395738273527381732173a653769263527632967195715371403192a03270a9409740914061a597a387a392a390a3a983a2735273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram741_run0 : Option (Grid 12) := box27686_28_gram741_run0Rows.map Grid.ofRows
private theorem box27686_28_gram741_run0_eq : (box27686_28_gram740_left.bind (run row27686Orientation.signs 32 0x769396837683635286217621974086b9529661a592a39873967395738273527381732173a653769263527632967195715371403192a03270a9409740914061a597a387a392a390a3a983a2735273a073a65376539143635275a1a471a3716371537143717031)) = box27686_28_gram741_run0 := by decide +kernel

private def box27686_28_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram741_run0.bind (run row27686Orientation.signs 19 0x769396837683635286217621974086b9529661a592a39873967395738273527381732173a653))).map Grid.toRows)
private def box27686_28_gram741_run32 : Option (Grid 12) := box27686_28_gram741_run32Rows.map Grid.ofRows
private theorem box27686_28_gram741_run32_eq : (box27686_28_gram741_run0.bind (run row27686Orientation.signs 19 0x769396837683635286217621974086b9529661a592a39873967395738273527381732173a653)) = box27686_28_gram741_run32 := by decide +kernel

private theorem box27686_28_gram741_run : box27686_28_gram740_left.bind (run row27686Orientation.signs 51 0x769396837683635286217621974086b9529661a592a39873967395738273527381732173a653769263527632967195715371403192a03270a9409740914061a597a387a392a390a3a983a2735273a073a65376539143635275a1a471a3716371537143717031) = box27686_28_gram741_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x769396837683635286217621974086b9529661a592a39873967395738273527381732173a653769263527632967195715371403192a03270a9409740914061a597a387a392a390a3a983a2735273a073a65376539143635275a1a471a3716371537143717031 box27686_28_gram741_run0_eq (box27686_28_gram741_run32_eq)

def box27686_28_gram741 : Tree 12 := .close 51 0x769396837683635286217621974086b9529661a592a39873967395738273527381732173a653769263527632967195715371403192a03270a9409740914061a597a387a392a390a3a983a2735273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_28_gram741_checked : box27686_28_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram740_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram741_run (by decide +kernel)

private def box27686_28_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram740_right.bind (run row27686Orientation.signs 32 0x98b69873967363527632862176216321974086b961a596a398738273527381732173a65363529671537140313270a940974061a5a67597a387a375a390a3a9835273a65376539143635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram742_run0 : Option (Grid 12) := box27686_28_gram742_run0Rows.map Grid.ofRows
private theorem box27686_28_gram742_run0_eq : (box27686_28_gram740_right.bind (run row27686Orientation.signs 32 0x98b69873967363527632862176216321974086b961a596a398738273527381732173a65363529671537140313270a940974061a5a67597a387a375a390a3a9835273a65376539143635275a1a3716371537143717031)) = box27686_28_gram742_run0 := by decide +kernel

private def box27686_28_gram742_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram742_run0.bind (run row27686Orientation.signs 11 0x98b69873967363527632862176216321974086b961a5))).map Grid.toRows)
private def box27686_28_gram742_run32 : Option (Grid 12) := box27686_28_gram742_run32Rows.map Grid.ofRows
private theorem box27686_28_gram742_run32_eq : (box27686_28_gram742_run0.bind (run row27686Orientation.signs 11 0x98b69873967363527632862176216321974086b961a5)) = box27686_28_gram742_run32 := by decide +kernel

private theorem box27686_28_gram742_run : box27686_28_gram740_right.bind (run row27686Orientation.signs 43 0x98b69873967363527632862176216321974086b961a596a398738273527381732173a65363529671537140313270a940974061a5a67597a387a375a390a3a9835273a65376539143635275a1a3716371537143717031) = box27686_28_gram742_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b69873967363527632862176216321974086b961a596a398738273527381732173a65363529671537140313270a940974061a5a67597a387a375a390a3a9835273a65376539143635275a1a3716371537143717031 box27686_28_gram742_run0_eq (box27686_28_gram742_run32_eq)

def box27686_28_gram742 : Tree 12 := .close 43 0x98b69873967363527632862176216321974086b961a596a398738273527381732173a65363529671537140313270a940974061a5a67597a387a375a390a3a9835273a65376539143635275a1a3716371537143717031
private theorem box27686_28_gram742_checked : box27686_28_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram740_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram742_run (by decide +kernel)

def box27686_28_gram740 : Tree 12 := .split 20 0x984090a38493a983527380738471537140313270a940984087a375a38493a0738073a37143717031 1 7 (-90779292159762) box27686_28_gram741 box27686_28_gram742
private theorem box27686_28_gram740_checked : box27686_28_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram736_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram740_run box27686_28_gram740_left_eq box27686_28_gram740_right_eq box27686_28_gram741_checked box27686_28_gram742_checked

def box27686_28_gram736 : Tree 12 := .split 12 0x6320605284a787a3527350739853954387a175a154a1a471 3 7 (-8448877442674) box27686_28_gram737 box27686_28_gram740
private theorem box27686_28_gram736_checked : box27686_28_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram730_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram736_run box27686_28_gram736_left_eq box27686_28_gram736_right_eq box27686_28_gram737_checked box27686_28_gram740_checked

def box27686_28_gram730 : Tree 12 := .split 5 0x40313270537143717031 1 10 (129970111187522) box27686_28_gram731 box27686_28_gram736
theorem box27686_28_gram730_checked : box27686_28_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram729_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram730_run box27686_28_gram730_left_eq box27686_28_gram730_right_eq box27686_28_gram731_checked box27686_28_gram736_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
