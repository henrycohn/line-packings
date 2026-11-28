module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17479 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17479_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17479Pattern row17479Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box17479_4_start : Option (Grid 12) := box17479_4_startRows.map Grid.ofRows
private theorem box17479_4_start_eq : (some (angleStart row17479Pattern row17479Cuts (205265626766245, 205635062673177))) = box17479_4_start := by decide +kernel

private def box17479_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_start.bind (run row17479Orientation.signs 2 0xa8757382))).map Grid.toRows)
private def box17479_4_gram0_run0 : Option (Grid 12) := box17479_4_gram0_run0Rows.map Grid.ofRows
private theorem box17479_4_gram0_run0_eq : (box17479_4_start.bind (run row17479Orientation.signs 2 0xa8757382)) = box17479_4_gram0_run0 := by decide +kernel

private theorem box17479_4_gram0_run : box17479_4_start.bind (run row17479Orientation.signs 2 0xa8757382) = box17479_4_gram0_run0 :=
  box17479_4_gram0_run0_eq

private def box17479_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram0_run0 0 0 0 5 (114066519206825) false).map Grid.toRows)
private def box17479_4_gram0_left : Option (Grid 12) := box17479_4_gram0_leftRows.map Grid.ofRows
private theorem box17479_4_gram0_left_eq : splitChild? row17479Orientation.signs box17479_4_gram0_run0 0 0 0 5 (114066519206825) false = box17479_4_gram0_left := by decide +kernel

private def box17479_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram0_run0 0 0 0 5 (114066519206825) true).map Grid.toRows)
private def box17479_4_gram0_right : Option (Grid 12) := box17479_4_gram0_rightRows.map Grid.ofRows
private theorem box17479_4_gram0_right_eq : splitChild? row17479Orientation.signs box17479_4_gram0_run0 0 0 0 5 (114066519206825) true = box17479_4_gram0_right := by decide +kernel

private theorem box17479_4_gram1_run : box17479_4_gram0_left.bind (run row17479Orientation.signs 0 0x0) = box17479_4_gram0_left :=
  run_from_zero row17479Orientation.signs 0 box17479_4_gram0_left

private def box17479_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram0_left 0 0 1 5 (114066519206825) false).map Grid.toRows)
private def box17479_4_gram1_left : Option (Grid 12) := box17479_4_gram1_leftRows.map Grid.ofRows
private theorem box17479_4_gram1_left_eq : splitChild? row17479Orientation.signs box17479_4_gram0_left 0 0 1 5 (114066519206825) false = box17479_4_gram1_left := by decide +kernel

private def box17479_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram0_left 0 0 1 5 (114066519206825) true).map Grid.toRows)
private def box17479_4_gram1_right : Option (Grid 12) := box17479_4_gram1_rightRows.map Grid.ofRows
private theorem box17479_4_gram1_right_eq : splitChild? row17479Orientation.signs box17479_4_gram0_left 0 0 1 5 (114066519206825) true = box17479_4_gram1_right := by decide +kernel

private theorem box17479_4_gram2_run : box17479_4_gram1_left.bind (run row17479Orientation.signs 0 0x0) = box17479_4_gram1_left :=
  run_from_zero row17479Orientation.signs 0 box17479_4_gram1_left

private def box17479_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram1_left 0 0 0 5 (68282247473649) false).map Grid.toRows)
private def box17479_4_gram2_left : Option (Grid 12) := box17479_4_gram2_leftRows.map Grid.ofRows
private theorem box17479_4_gram2_left_eq : splitChild? row17479Orientation.signs box17479_4_gram1_left 0 0 0 5 (68282247473649) false = box17479_4_gram2_left := by decide +kernel

private def box17479_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram1_left 0 0 0 5 (68282247473649) true).map Grid.toRows)
private def box17479_4_gram2_right : Option (Grid 12) := box17479_4_gram2_rightRows.map Grid.ofRows
private theorem box17479_4_gram2_right_eq : splitChild? row17479Orientation.signs box17479_4_gram1_left 0 0 0 5 (68282247473649) true = box17479_4_gram2_right := by decide +kernel

private def box17479_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram2_left.bind (run row17479Orientation.signs 16 0x906560725072765270527590957095607650509797a570a5a095a07570529560))).map Grid.toRows)
private def box17479_4_gram3_run0 : Option (Grid 12) := box17479_4_gram3_run0Rows.map Grid.ofRows
private theorem box17479_4_gram3_run0_eq : (box17479_4_gram2_left.bind (run row17479Orientation.signs 16 0x906560725072765270527590957095607650509797a570a5a095a07570529560)) = box17479_4_gram3_run0 := by decide +kernel

private theorem box17479_4_gram3_run : box17479_4_gram2_left.bind (run row17479Orientation.signs 16 0x906560725072765270527590957095607650509797a570a5a095a07570529560) = box17479_4_gram3_run0 :=
  box17479_4_gram3_run0_eq

def box17479_4_gram3 : Tree 12 := .close 16 0x906560725072765270527590957095607650509797a570a5a095a07570529560
private theorem box17479_4_gram3_checked : box17479_4_gram3.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box17479_4_gram3_run (by decide +kernel)

private def box17479_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram2_right.bind (run row17479Orientation.signs 21 0x875287b1759095607150509797a5709590755193705275909750915097a5539095609562926060525310))).map Grid.toRows)
private def box17479_4_gram4_run0 : Option (Grid 12) := box17479_4_gram4_run0Rows.map Grid.ofRows
private theorem box17479_4_gram4_run0_eq : (box17479_4_gram2_right.bind (run row17479Orientation.signs 21 0x875287b1759095607150509797a5709590755193705275909750915097a5539095609562926060525310)) = box17479_4_gram4_run0 := by decide +kernel

private theorem box17479_4_gram4_run : box17479_4_gram2_right.bind (run row17479Orientation.signs 21 0x875287b1759095607150509797a5709590755193705275909750915097a5539095609562926060525310) = box17479_4_gram4_run0 :=
  box17479_4_gram4_run0_eq

def box17479_4_gram4 : Tree 12 := .close 21 0x875287b1759095607150509797a5709590755193705275909750915097a5539095609562926060525310
private theorem box17479_4_gram4_checked : box17479_4_gram4.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box17479_4_gram4_run (by decide +kernel)

def box17479_4_gram2 : Tree 12 := .split 0 0x0 0 5 (68282247473649) box17479_4_gram3 box17479_4_gram4
private theorem box17479_4_gram2_checked : box17479_4_gram2.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box17479_4_gram2_run box17479_4_gram2_left_eq box17479_4_gram2_right_eq box17479_4_gram3_checked box17479_4_gram4_checked

private def box17479_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram1_right.bind (run row17479Orientation.signs 32 0x709597a5956021509540425140515021946051204051213051203210502121502130321050212150213051203210502121502130512032105021213051203210213032102150))).map Grid.toRows)
private def box17479_4_gram5_run0 : Option (Grid 12) := box17479_4_gram5_run0Rows.map Grid.ofRows
private theorem box17479_4_gram5_run0_eq : (box17479_4_gram1_right.bind (run row17479Orientation.signs 32 0x709597a5956021509540425140515021946051204051213051203210502121502130321050212150213051203210502121502130512032105021213051203210213032102150)) = box17479_4_gram5_run0 := by decide +kernel

private def box17479_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram5_run0.bind (run row17479Orientation.signs 3 0x709597a59560))).map Grid.toRows)
private def box17479_4_gram5_run32 : Option (Grid 12) := box17479_4_gram5_run32Rows.map Grid.ofRows
private theorem box17479_4_gram5_run32_eq : (box17479_4_gram5_run0.bind (run row17479Orientation.signs 3 0x709597a59560)) = box17479_4_gram5_run32 := by decide +kernel

private theorem box17479_4_gram5_run : box17479_4_gram1_right.bind (run row17479Orientation.signs 35 0x709597a5956021509540425140515021946051204051213051203210502121502130321050212150213051203210502121502130512032105021213051203210213032102150) = box17479_4_gram5_run32 :=
  run_from_eq row17479Orientation.signs 32 3 0x709597a5956021509540425140515021946051204051213051203210502121502130321050212150213051203210502121502130512032105021213051203210213032102150 box17479_4_gram5_run0_eq (box17479_4_gram5_run32_eq)

private def box17479_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram5_run32 0 0 0 5 (76786659126661) false).map Grid.toRows)
private def box17479_4_gram5_left : Option (Grid 12) := box17479_4_gram5_leftRows.map Grid.ofRows
private theorem box17479_4_gram5_left_eq : splitChild? row17479Orientation.signs box17479_4_gram5_run32 0 0 0 5 (76786659126661) false = box17479_4_gram5_left := by decide +kernel

private def box17479_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram5_run32 0 0 0 5 (76786659126661) true).map Grid.toRows)
private def box17479_4_gram5_right : Option (Grid 12) := box17479_4_gram5_rightRows.map Grid.ofRows
private theorem box17479_4_gram5_right_eq : splitChild? row17479Orientation.signs box17479_4_gram5_run32 0 0 0 5 (76786659126661) true = box17479_4_gram5_right := by decide +kernel

private def box17479_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram5_left.bind (run row17479Orientation.signs 13 0xa09797a590a570a5a095a075a043432150217590956097502150))).map Grid.toRows)
private def box17479_4_gram6_run0 : Option (Grid 12) := box17479_4_gram6_run0Rows.map Grid.ofRows
private theorem box17479_4_gram6_run0_eq : (box17479_4_gram5_left.bind (run row17479Orientation.signs 13 0xa09797a590a570a5a095a075a043432150217590956097502150)) = box17479_4_gram6_run0 := by decide +kernel

private theorem box17479_4_gram6_run : box17479_4_gram5_left.bind (run row17479Orientation.signs 13 0xa09797a590a570a5a095a075a043432150217590956097502150) = box17479_4_gram6_run0 :=
  box17479_4_gram6_run0_eq

def box17479_4_gram6 : Tree 12 := .close 13 0xa09797a590a570a5a095a075a043432150217590956097502150
private theorem box17479_4_gram6_checked : box17479_4_gram6.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box17479_4_gram6_run (by decide +kernel)

private def box17479_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram5_right.bind (run row17479Orientation.signs 30 0x7593738287b17590956053103210509797a5709590757182813287b19560975021307120321097a58795709560529832956097509250215021303210))).map Grid.toRows)
private def box17479_4_gram7_run0 : Option (Grid 12) := box17479_4_gram7_run0Rows.map Grid.ofRows
private theorem box17479_4_gram7_run0_eq : (box17479_4_gram5_right.bind (run row17479Orientation.signs 30 0x7593738287b17590956053103210509797a5709590757182813287b19560975021307120321097a58795709560529832956097509250215021303210)) = box17479_4_gram7_run0 := by decide +kernel

private theorem box17479_4_gram7_run : box17479_4_gram5_right.bind (run row17479Orientation.signs 30 0x7593738287b17590956053103210509797a5709590757182813287b19560975021307120321097a58795709560529832956097509250215021303210) = box17479_4_gram7_run0 :=
  box17479_4_gram7_run0_eq

def box17479_4_gram7 : Tree 12 := .close 30 0x7593738287b17590956053103210509797a5709590757182813287b19560975021307120321097a58795709560529832956097509250215021303210
private theorem box17479_4_gram7_checked : box17479_4_gram7.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box17479_4_gram7_run (by decide +kernel)

def box17479_4_gram5 : Tree 12 := .split 35 0x709597a5956021509540425140515021946051204051213051203210502121502130321050212150213051203210502121502130512032105021213051203210213032102150 0 5 (76786659126661) box17479_4_gram6 box17479_4_gram7
private theorem box17479_4_gram5_checked : box17479_4_gram5.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box17479_4_gram5_run box17479_4_gram5_left_eq box17479_4_gram5_right_eq box17479_4_gram6_checked box17479_4_gram7_checked

def box17479_4_gram1 : Tree 12 := .split 0 0x0 1 5 (114066519206825) box17479_4_gram2 box17479_4_gram5
private theorem box17479_4_gram1_checked : box17479_4_gram1.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box17479_4_gram1_run box17479_4_gram1_left_eq box17479_4_gram1_right_eq box17479_4_gram2_checked box17479_4_gram5_checked

private theorem box17479_4_gram8_run : box17479_4_gram0_right.bind (run row17479Orientation.signs 0 0x0) = box17479_4_gram0_right :=
  run_from_zero row17479Orientation.signs 0 box17479_4_gram0_right

private def box17479_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram0_right 0 0 1 5 (114066519206825) false).map Grid.toRows)
private def box17479_4_gram8_left : Option (Grid 12) := box17479_4_gram8_leftRows.map Grid.ofRows
private theorem box17479_4_gram8_left_eq : splitChild? row17479Orientation.signs box17479_4_gram0_right 0 0 1 5 (114066519206825) false = box17479_4_gram8_left := by decide +kernel

private def box17479_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram0_right 0 0 1 5 (114066519206825) true).map Grid.toRows)
private def box17479_4_gram8_right : Option (Grid 12) := box17479_4_gram8_rightRows.map Grid.ofRows
private theorem box17479_4_gram8_right_eq : splitChild? row17479Orientation.signs box17479_4_gram0_right 0 0 1 5 (114066519206825) true = box17479_4_gram8_right := by decide +kernel

private def box17479_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram8_left.bind (run row17479Orientation.signs 1 0xa154))).map Grid.toRows)
private def box17479_4_gram9_run0 : Option (Grid 12) := box17479_4_gram9_run0Rows.map Grid.ofRows
private theorem box17479_4_gram9_run0_eq : (box17479_4_gram8_left.bind (run row17479Orientation.signs 1 0xa154)) = box17479_4_gram9_run0 := by decide +kernel

private theorem box17479_4_gram9_run : box17479_4_gram8_left.bind (run row17479Orientation.signs 1 0xa154) = box17479_4_gram9_run0 :=
  box17479_4_gram9_run0_eq

private def box17479_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram9_run0 0 0 1 5 (68282247473649) false).map Grid.toRows)
private def box17479_4_gram9_left : Option (Grid 12) := box17479_4_gram9_leftRows.map Grid.ofRows
private theorem box17479_4_gram9_left_eq : splitChild? row17479Orientation.signs box17479_4_gram9_run0 0 0 1 5 (68282247473649) false = box17479_4_gram9_left := by decide +kernel

private def box17479_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram9_run0 0 0 1 5 (68282247473649) true).map Grid.toRows)
private def box17479_4_gram9_right : Option (Grid 12) := box17479_4_gram9_rightRows.map Grid.ofRows
private theorem box17479_4_gram9_right_eq : splitChild? row17479Orientation.signs box17479_4_gram9_run0 0 0 1 5 (68282247473649) true = box17479_4_gram9_right := by decide +kernel

private def box17479_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram9_left.bind (run row17479Orientation.signs 2 0xb154b581))).map Grid.toRows)
private def box17479_4_gram10_run0 : Option (Grid 12) := box17479_4_gram10_run0Rows.map Grid.ofRows
private theorem box17479_4_gram10_run0_eq : (box17479_4_gram9_left.bind (run row17479Orientation.signs 2 0xb154b581)) = box17479_4_gram10_run0 := by decide +kernel

private theorem box17479_4_gram10_run : box17479_4_gram9_left.bind (run row17479Orientation.signs 2 0xb154b581) = box17479_4_gram10_run0 :=
  box17479_4_gram10_run0_eq

def box17479_4_gram10 : Tree 12 := .close 2 0xb154b581
private theorem box17479_4_gram10_checked : box17479_4_gram10.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box17479_4_gram10_run (by decide +kernel)

private def box17479_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram9_right.bind (run row17479Orientation.signs 22 0x95b4b9a491a46052504140319460431060525041403143104031431040314310ba5140314310b58140514031))).map Grid.toRows)
private def box17479_4_gram11_run0 : Option (Grid 12) := box17479_4_gram11_run0Rows.map Grid.ofRows
private theorem box17479_4_gram11_run0_eq : (box17479_4_gram9_right.bind (run row17479Orientation.signs 22 0x95b4b9a491a46052504140319460431060525041403143104031431040314310ba5140314310b58140514031)) = box17479_4_gram11_run0 := by decide +kernel

private theorem box17479_4_gram11_run : box17479_4_gram9_right.bind (run row17479Orientation.signs 22 0x95b4b9a491a46052504140319460431060525041403143104031431040314310ba5140314310b58140514031) = box17479_4_gram11_run0 :=
  box17479_4_gram11_run0_eq

private def box17479_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram11_run0 0 0 0 5 (146844742748891) false).map Grid.toRows)
private def box17479_4_gram11_left : Option (Grid 12) := box17479_4_gram11_leftRows.map Grid.ofRows
private theorem box17479_4_gram11_left_eq : splitChild? row17479Orientation.signs box17479_4_gram11_run0 0 0 0 5 (146844742748891) false = box17479_4_gram11_left := by decide +kernel

private def box17479_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram11_run0 0 0 0 5 (146844742748891) true).map Grid.toRows)
private def box17479_4_gram11_right : Option (Grid 12) := box17479_4_gram11_rightRows.map Grid.ofRows
private theorem box17479_4_gram11_right_eq : splitChild? row17479Orientation.signs box17479_4_gram11_run0 0 0 0 5 (146844742748891) true = box17479_4_gram11_right := by decide +kernel

private def box17479_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram11_left.bind (run row17479Orientation.signs 32 0xa32121b7b2a7a19571959175a265a16461935193718287b1a6905390956097507150215063105310a0b797a571a57095a685a8b4b06461935193a14387b2b0729052a832a132ba51b641b54184215390956051603240713086106310b28797a5a3957395a295709592656193905295609750a350925042509150615063104310a2b797a5a09592658065619361526052b281a041403195602150634053104310))).map Grid.toRows)
private def box17479_4_gram12_run0 : Option (Grid 12) := box17479_4_gram12_run0Rows.map Grid.ofRows
private theorem box17479_4_gram12_run0_eq : (box17479_4_gram11_left.bind (run row17479Orientation.signs 32 0xa32121b7b2a7a19571959175a265a16461935193718287b1a6905390956097507150215063105310a0b797a571a57095a685a8b4b06461935193a14387b2b0729052a832a132ba51b641b54184215390956051603240713086106310b28797a5a3957395a295709592656193905295609750a350925042509150615063104310a2b797a5a09592658065619361526052b281a041403195602150634053104310)) = box17479_4_gram12_run0 := by decide +kernel

private def box17479_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram12_run0.bind (run row17479Orientation.signs 32 0xa32121b7b2a7a19571959175a265a16461935193718287b1a6905390956097507150215063105310a0b797a571a57095a685a8b4b06461935193a14387b2b0729052a832a132ba51b641b54184215390956051603240713086106310b28797a5))).map Grid.toRows)
private def box17479_4_gram12_run32 : Option (Grid 12) := box17479_4_gram12_run32Rows.map Grid.ofRows
private theorem box17479_4_gram12_run32_eq : (box17479_4_gram12_run0.bind (run row17479Orientation.signs 32 0xa32121b7b2a7a19571959175a265a16461935193718287b1a6905390956097507150215063105310a0b797a571a57095a685a8b4b06461935193a14387b2b0729052a832a132ba51b641b54184215390956051603240713086106310b28797a5)) = box17479_4_gram12_run32 := by decide +kernel

private def box17479_4_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram12_run32.bind (run row17479Orientation.signs 16 0xa32121b7b2a7a19571959175a265a16461935193718287b1a690539095609750))).map Grid.toRows)
private def box17479_4_gram12_run64 : Option (Grid 12) := box17479_4_gram12_run64Rows.map Grid.ofRows
private theorem box17479_4_gram12_run64_eq : (box17479_4_gram12_run32.bind (run row17479Orientation.signs 16 0xa32121b7b2a7a19571959175a265a16461935193718287b1a690539095609750)) = box17479_4_gram12_run64 := by decide +kernel

private theorem box17479_4_gram12_run : box17479_4_gram11_left.bind (run row17479Orientation.signs 80 0xa32121b7b2a7a19571959175a265a16461935193718287b1a6905390956097507150215063105310a0b797a571a57095a685a8b4b06461935193a14387b2b0729052a832a132ba51b641b54184215390956051603240713086106310b28797a5a3957395a295709592656193905295609750a350925042509150615063104310a2b797a5a09592658065619361526052b281a041403195602150634053104310) = box17479_4_gram12_run64 :=
  run_from_eq row17479Orientation.signs 32 48 0xa32121b7b2a7a19571959175a265a16461935193718287b1a6905390956097507150215063105310a0b797a571a57095a685a8b4b06461935193a14387b2b0729052a832a132ba51b641b54184215390956051603240713086106310b28797a5a3957395a295709592656193905295609750a350925042509150615063104310a2b797a5a09592658065619361526052b281a041403195602150634053104310 box17479_4_gram12_run0_eq (run_from_eq row17479Orientation.signs 32 16 0xa32121b7b2a7a19571959175a265a16461935193718287b1a6905390956097507150215063105310a0b797a571a57095a685a8b4b06461935193a14387b2b0729052a832a132ba51b641b54184215390956051603240713086106310b28797a5 box17479_4_gram12_run32_eq (box17479_4_gram12_run64_eq))

def box17479_4_gram12 : Tree 12 := .close 80 0xa32121b7b2a7a19571959175a265a16461935193718287b1a6905390956097507150215063105310a0b797a571a57095a685a8b4b06461935193a14387b2b0729052a832a132ba51b641b54184215390956051603240713086106310b28797a5a3957395a295709592656193905295609750a350925042509150615063104310a2b797a5a09592658065619361526052b281a041403195602150634053104310
private theorem box17479_4_gram12_checked : box17479_4_gram12.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box17479_4_gram12_run (by decide +kernel)

private def box17479_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram11_right.bind (run row17479Orientation.signs 22 0x9052956092659043956260525041923140319460916032404310926561936152605240514250215063409530))).map Grid.toRows)
private def box17479_4_gram13_run0 : Option (Grid 12) := box17479_4_gram13_run0Rows.map Grid.ofRows
private theorem box17479_4_gram13_run0_eq : (box17479_4_gram11_right.bind (run row17479Orientation.signs 22 0x9052956092659043956260525041923140319460916032404310926561936152605240514250215063409530)) = box17479_4_gram13_run0 := by decide +kernel

private theorem box17479_4_gram13_run : box17479_4_gram11_right.bind (run row17479Orientation.signs 22 0x9052956092659043956260525041923140319460916032404310926561936152605240514250215063409530) = box17479_4_gram13_run0 :=
  box17479_4_gram13_run0_eq

def box17479_4_gram13 : Tree 12 := .close 22 0x9052956092659043956260525041923140319460916032404310926561936152605240514250215063409530
private theorem box17479_4_gram13_checked : box17479_4_gram13.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box17479_4_gram13_run (by decide +kernel)

def box17479_4_gram11 : Tree 12 := .split 22 0x95b4b9a491a46052504140319460431060525041403143104031431040314310ba5140314310b58140514031 0 5 (146844742748891) box17479_4_gram12 box17479_4_gram13
private theorem box17479_4_gram11_checked : box17479_4_gram11.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box17479_4_gram11_run box17479_4_gram11_left_eq box17479_4_gram11_right_eq box17479_4_gram12_checked box17479_4_gram13_checked

def box17479_4_gram9 : Tree 12 := .split 1 0xa154 1 5 (68282247473649) box17479_4_gram10 box17479_4_gram11
private theorem box17479_4_gram9_checked : box17479_4_gram9.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box17479_4_gram9_run box17479_4_gram9_left_eq box17479_4_gram9_right_eq box17479_4_gram10_checked box17479_4_gram11_checked

private def box17479_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram8_right.bind (run row17479Orientation.signs 6 0x321021303210213032102185))).map Grid.toRows)
private def box17479_4_gram14_run0 : Option (Grid 12) := box17479_4_gram14_run0Rows.map Grid.ofRows
private theorem box17479_4_gram14_run0_eq : (box17479_4_gram8_right.bind (run row17479Orientation.signs 6 0x321021303210213032102185)) = box17479_4_gram14_run0 := by decide +kernel

private theorem box17479_4_gram14_run : box17479_4_gram8_right.bind (run row17479Orientation.signs 6 0x321021303210213032102185) = box17479_4_gram14_run0 :=
  box17479_4_gram14_run0_eq

private def box17479_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram14_run0 0 0 0 5 (159850790940001) false).map Grid.toRows)
private def box17479_4_gram14_left : Option (Grid 12) := box17479_4_gram14_leftRows.map Grid.ofRows
private theorem box17479_4_gram14_left_eq : splitChild? row17479Orientation.signs box17479_4_gram14_run0 0 0 0 5 (159850790940001) false = box17479_4_gram14_left := by decide +kernel

private def box17479_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram14_run0 0 0 0 5 (159850790940001) true).map Grid.toRows)
private def box17479_4_gram14_right : Option (Grid 12) := box17479_4_gram14_rightRows.map Grid.ofRows
private theorem box17479_4_gram14_right_eq : splitChild? row17479Orientation.signs box17479_4_gram14_run0 0 0 0 5 (159850790940001) true = box17479_4_gram14_right := by decide +kernel

private def box17479_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram14_left.bind (run row17479Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17479_4_gram15_run0 : Option (Grid 12) := box17479_4_gram15_run0Rows.map Grid.ofRows
private theorem box17479_4_gram15_run0_eq : (box17479_4_gram14_left.bind (run row17479Orientation.signs 1 0x6052)) = box17479_4_gram15_run0 := by decide +kernel

private theorem box17479_4_gram15_run : box17479_4_gram14_left.bind (run row17479Orientation.signs 1 0x6052) = box17479_4_gram15_run0 :=
  box17479_4_gram15_run0_eq

private def box17479_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram15_run0 0 0 1 5 (152978297523796) false).map Grid.toRows)
private def box17479_4_gram15_left : Option (Grid 12) := box17479_4_gram15_leftRows.map Grid.ofRows
private theorem box17479_4_gram15_left_eq : splitChild? row17479Orientation.signs box17479_4_gram15_run0 0 0 1 5 (152978297523796) false = box17479_4_gram15_left := by decide +kernel

private def box17479_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram15_run0 0 0 1 5 (152978297523796) true).map Grid.toRows)
private def box17479_4_gram15_right : Option (Grid 12) := box17479_4_gram15_rightRows.map Grid.ofRows
private theorem box17479_4_gram15_right_eq : splitChild? row17479Orientation.signs box17479_4_gram15_run0 0 0 1 5 (152978297523796) true = box17479_4_gram15_right := by decide +kernel

private def box17479_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram15_left.bind (run row17479Orientation.signs 3 0x95a494604051))).map Grid.toRows)
private def box17479_4_gram16_run0 : Option (Grid 12) := box17479_4_gram16_run0Rows.map Grid.ofRows
private theorem box17479_4_gram16_run0_eq : (box17479_4_gram15_left.bind (run row17479Orientation.signs 3 0x95a494604051)) = box17479_4_gram16_run0 := by decide +kernel

private theorem box17479_4_gram16_run : box17479_4_gram15_left.bind (run row17479Orientation.signs 3 0x95a494604051) = box17479_4_gram16_run0 :=
  box17479_4_gram16_run0_eq

private def box17479_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram16_run0 0 0 0 5 (136958655073413) false).map Grid.toRows)
private def box17479_4_gram16_left : Option (Grid 12) := box17479_4_gram16_leftRows.map Grid.ofRows
private theorem box17479_4_gram16_left_eq : splitChild? row17479Orientation.signs box17479_4_gram16_run0 0 0 0 5 (136958655073413) false = box17479_4_gram16_left := by decide +kernel

private def box17479_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_4_gram16_run0 0 0 0 5 (136958655073413) true).map Grid.toRows)
private def box17479_4_gram16_right : Option (Grid 12) := box17479_4_gram16_rightRows.map Grid.ofRows
private theorem box17479_4_gram16_right_eq : splitChild? row17479Orientation.signs box17479_4_gram16_run0 0 0 0 5 (136958655073413) true = box17479_4_gram16_right := by decide +kernel

private def box17479_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram16_left.bind (run row17479Orientation.signs 32 0xb983b382b972987287b1b28198609250b2a797a5a29586759265b3a4ba7474a3819376927592738271829872985287b19560975076509250715091307130861074a997a5a39573957095926594a361939052432195609460975091506340321097a5a3959265806560524251403143219560425021505310))).map Grid.toRows)
private def box17479_4_gram17_run0 : Option (Grid 12) := box17479_4_gram17_run0Rows.map Grid.ofRows
private theorem box17479_4_gram17_run0_eq : (box17479_4_gram16_left.bind (run row17479Orientation.signs 32 0xb983b382b972987287b1b28198609250b2a797a5a29586759265b3a4ba7474a3819376927592738271829872985287b19560975076509250715091307130861074a997a5a39573957095926594a361939052432195609460975091506340321097a5a3959265806560524251403143219560425021505310)) = box17479_4_gram17_run0 := by decide +kernel

private def box17479_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram17_run0.bind (run row17479Orientation.signs 28 0xb983b382b972987287b1b28198609250b2a797a5a29586759265b3a4ba7474a3819376927592738271829872985287b19560975076509250))).map Grid.toRows)
private def box17479_4_gram17_run32 : Option (Grid 12) := box17479_4_gram17_run32Rows.map Grid.ofRows
private theorem box17479_4_gram17_run32_eq : (box17479_4_gram17_run0.bind (run row17479Orientation.signs 28 0xb983b382b972987287b1b28198609250b2a797a5a29586759265b3a4ba7474a3819376927592738271829872985287b19560975076509250)) = box17479_4_gram17_run32 := by decide +kernel

private theorem box17479_4_gram17_run : box17479_4_gram16_left.bind (run row17479Orientation.signs 60 0xb983b382b972987287b1b28198609250b2a797a5a29586759265b3a4ba7474a3819376927592738271829872985287b19560975076509250715091307130861074a997a5a39573957095926594a361939052432195609460975091506340321097a5a3959265806560524251403143219560425021505310) = box17479_4_gram17_run32 :=
  run_from_eq row17479Orientation.signs 32 28 0xb983b382b972987287b1b28198609250b2a797a5a29586759265b3a4ba7474a3819376927592738271829872985287b19560975076509250715091307130861074a997a5a39573957095926594a361939052432195609460975091506340321097a5a3959265806560524251403143219560425021505310 box17479_4_gram17_run0_eq (box17479_4_gram17_run32_eq)

def box17479_4_gram17 : Tree 12 := .close 60 0xb983b382b972987287b1b28198609250b2a797a5a29586759265b3a4ba7474a3819376927592738271829872985287b19560975076509250715091307130861074a997a5a39573957095926594a361939052432195609460975091506340321097a5a3959265806560524251403143219560425021505310
private theorem box17479_4_gram17_checked : box17479_4_gram17.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box17479_4_gram17_run (by decide +kernel)

private def box17479_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram16_right.bind (run row17479Orientation.signs 17 0x10858093986086106193985363956352956032108065914360524321425021505310))).map Grid.toRows)
private def box17479_4_gram18_run0 : Option (Grid 12) := box17479_4_gram18_run0Rows.map Grid.ofRows
private theorem box17479_4_gram18_run0_eq : (box17479_4_gram16_right.bind (run row17479Orientation.signs 17 0x10858093986086106193985363956352956032108065914360524321425021505310)) = box17479_4_gram18_run0 := by decide +kernel

private theorem box17479_4_gram18_run : box17479_4_gram16_right.bind (run row17479Orientation.signs 17 0x10858093986086106193985363956352956032108065914360524321425021505310) = box17479_4_gram18_run0 :=
  box17479_4_gram18_run0_eq

def box17479_4_gram18 : Tree 12 := .close 17 0x10858093986086106193985363956352956032108065914360524321425021505310
private theorem box17479_4_gram18_checked : box17479_4_gram18.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box17479_4_gram18_run (by decide +kernel)

def box17479_4_gram16 : Tree 12 := .split 3 0x95a494604051 0 5 (136958655073413) box17479_4_gram17 box17479_4_gram18
private theorem box17479_4_gram16_checked : box17479_4_gram16.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box17479_4_gram16_run box17479_4_gram16_left_eq box17479_4_gram16_right_eq box17479_4_gram17_checked box17479_4_gram18_checked

private def box17479_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram15_right.bind (run row17479Orientation.signs 2 0x31202185))).map Grid.toRows)
private def box17479_4_gram19_run0 : Option (Grid 12) := box17479_4_gram19_run0Rows.map Grid.ofRows
private theorem box17479_4_gram19_run0_eq : (box17479_4_gram15_right.bind (run row17479Orientation.signs 2 0x31202185)) = box17479_4_gram19_run0 := by decide +kernel

private theorem box17479_4_gram19_run : box17479_4_gram15_right.bind (run row17479Orientation.signs 2 0x31202185) = box17479_4_gram19_run0 :=
  box17479_4_gram19_run0_eq

def box17479_4_gram19 : Tree 12 := .close 2 0x31202185
private theorem box17479_4_gram19_checked : box17479_4_gram19.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box17479_4_gram19_run (by decide +kernel)

def box17479_4_gram15 : Tree 12 := .split 1 0x6052 1 5 (152978297523796) box17479_4_gram16 box17479_4_gram19
private theorem box17479_4_gram15_checked : box17479_4_gram15.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box17479_4_gram15_run box17479_4_gram15_left_eq box17479_4_gram15_right_eq box17479_4_gram16_checked box17479_4_gram19_checked

private def box17479_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_4_gram14_right.bind (run row17479Orientation.signs 15 0x956292319180218095303210539692659583805363522150953051305310))).map Grid.toRows)
private def box17479_4_gram20_run0 : Option (Grid 12) := box17479_4_gram20_run0Rows.map Grid.ofRows
private theorem box17479_4_gram20_run0_eq : (box17479_4_gram14_right.bind (run row17479Orientation.signs 15 0x956292319180218095303210539692659583805363522150953051305310)) = box17479_4_gram20_run0 := by decide +kernel

private theorem box17479_4_gram20_run : box17479_4_gram14_right.bind (run row17479Orientation.signs 15 0x956292319180218095303210539692659583805363522150953051305310) = box17479_4_gram20_run0 :=
  box17479_4_gram20_run0_eq

def box17479_4_gram20 : Tree 12 := .close 15 0x956292319180218095303210539692659583805363522150953051305310
private theorem box17479_4_gram20_checked : box17479_4_gram20.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box17479_4_gram20_run (by decide +kernel)

def box17479_4_gram14 : Tree 12 := .split 6 0x321021303210213032102185 0 5 (159850790940001) box17479_4_gram15 box17479_4_gram20
private theorem box17479_4_gram14_checked : box17479_4_gram14.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box17479_4_gram14_run box17479_4_gram14_left_eq box17479_4_gram14_right_eq box17479_4_gram15_checked box17479_4_gram20_checked

def box17479_4_gram8 : Tree 12 := .split 0 0x0 1 5 (114066519206825) box17479_4_gram9 box17479_4_gram14
private theorem box17479_4_gram8_checked : box17479_4_gram8.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box17479_4_gram8_run box17479_4_gram8_left_eq box17479_4_gram8_right_eq box17479_4_gram9_checked box17479_4_gram14_checked

def box17479_4_gram0 : Tree 12 := .split 2 0xa8757382 0 5 (114066519206825) box17479_4_gram1 box17479_4_gram8
private theorem box17479_4_gram0_checked : box17479_4_gram0.checkToFrom row17479Orientation.signs (fun _ => false) box17479_4_start = true :=
  Tree.checkToFrom_split_eq box17479_4_gram0_run box17479_4_gram0_left_eq box17479_4_gram0_right_eq box17479_4_gram1_checked box17479_4_gram8_checked

def box17479_4 : CoherenceTree 12 := .box box17479_4_gram0

theorem box17479_4_checked : box17479_4.withAngles row17479Pattern row17479Orientation.signs row17479Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17479Pattern) (s := row17479Orientation.signs) (cuts := row17479Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box17479_4_gram0)
    box17479_4_start_eq box17479_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
