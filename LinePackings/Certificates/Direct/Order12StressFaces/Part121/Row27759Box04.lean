module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27759Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27759 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27759_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27759Pattern row27759Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box27759_4_start : Option (Grid 12) := box27759_4_startRows.map Grid.ofRows
private theorem box27759_4_start_eq : (some (angleStart row27759Pattern row27759Cuts (205265626766245, 205635062673177))) = box27759_4_start := by decide +kernel

private def box27759_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_start.bind (run row27759Orientation.signs 3 0xba8282714390))).map Grid.toRows)
private def box27759_4_gram0_run0 : Option (Grid 12) := box27759_4_gram0_run0Rows.map Grid.ofRows
private theorem box27759_4_gram0_run0_eq : (box27759_4_start.bind (run row27759Orientation.signs 3 0xba8282714390)) = box27759_4_gram0_run0 := by decide +kernel

private theorem box27759_4_gram0_run : box27759_4_start.bind (run row27759Orientation.signs 3 0xba8282714390) = box27759_4_gram0_run0 :=
  box27759_4_gram0_run0_eq

private def box27759_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram0_run0 0 0 8 9 (114066519206825) false).map Grid.toRows)
private def box27759_4_gram0_left : Option (Grid 12) := box27759_4_gram0_leftRows.map Grid.ofRows
private theorem box27759_4_gram0_left_eq : splitChild? row27759Orientation.signs box27759_4_gram0_run0 0 0 8 9 (114066519206825) false = box27759_4_gram0_left := by decide +kernel

private def box27759_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram0_run0 0 0 8 9 (114066519206825) true).map Grid.toRows)
private def box27759_4_gram0_right : Option (Grid 12) := box27759_4_gram0_rightRows.map Grid.ofRows
private theorem box27759_4_gram0_right_eq : splitChild? row27759Orientation.signs box27759_4_gram0_run0 0 0 8 9 (114066519206825) true = box27759_4_gram0_right := by decide +kernel

private def box27759_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram0_left.bind (run row27759Orientation.signs 5 0xb083b3988093a9839183))).map Grid.toRows)
private def box27759_4_gram1_run0 : Option (Grid 12) := box27759_4_gram1_run0Rows.map Grid.ofRows
private theorem box27759_4_gram1_run0_eq : (box27759_4_gram0_left.bind (run row27759Orientation.signs 5 0xb083b3988093a9839183)) = box27759_4_gram1_run0 := by decide +kernel

private theorem box27759_4_gram1_run : box27759_4_gram0_left.bind (run row27759Orientation.signs 5 0xb083b3988093a9839183) = box27759_4_gram1_run0 :=
  box27759_4_gram1_run0_eq

private def box27759_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram1_run0 0 0 1 9 (139940296631309) false).map Grid.toRows)
private def box27759_4_gram1_left : Option (Grid 12) := box27759_4_gram1_leftRows.map Grid.ofRows
private theorem box27759_4_gram1_left_eq : splitChild? row27759Orientation.signs box27759_4_gram1_run0 0 0 1 9 (139940296631309) false = box27759_4_gram1_left := by decide +kernel

private def box27759_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram1_run0 0 0 1 9 (139940296631309) true).map Grid.toRows)
private def box27759_4_gram1_right : Option (Grid 12) := box27759_4_gram1_rightRows.map Grid.ofRows
private theorem box27759_4_gram1_right_eq : splitChild? row27759Orientation.signs box27759_4_gram1_run0 0 0 1 9 (139940296631309) true = box27759_4_gram1_right := by decide +kernel

private def box27759_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram1_left.bind (run row27759Orientation.signs 3 0x803181938091))).map Grid.toRows)
private def box27759_4_gram2_run0 : Option (Grid 12) := box27759_4_gram2_run0Rows.map Grid.ofRows
private theorem box27759_4_gram2_run0_eq : (box27759_4_gram1_left.bind (run row27759Orientation.signs 3 0x803181938091)) = box27759_4_gram2_run0 := by decide +kernel

private theorem box27759_4_gram2_run : box27759_4_gram1_left.bind (run row27759Orientation.signs 3 0x803181938091) = box27759_4_gram2_run0 :=
  box27759_4_gram2_run0_eq

private def box27759_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram2_run0 0 0 8 9 (71163291942859) false).map Grid.toRows)
private def box27759_4_gram2_left : Option (Grid 12) := box27759_4_gram2_leftRows.map Grid.ofRows
private theorem box27759_4_gram2_left_eq : splitChild? row27759Orientation.signs box27759_4_gram2_run0 0 0 8 9 (71163291942859) false = box27759_4_gram2_left := by decide +kernel

private def box27759_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram2_run0 0 0 8 9 (71163291942859) true).map Grid.toRows)
private def box27759_4_gram2_right : Option (Grid 12) := box27759_4_gram2_rightRows.map Grid.ofRows
private theorem box27759_4_gram2_right_eq : splitChild? row27759Orientation.signs box27759_4_gram2_run0 0 0 8 9 (71163291942859) true = box27759_4_gram2_right := by decide +kernel

private def box27759_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram2_left.bind (run row27759Orientation.signs 6 0x41a5a495a9539541a9839183))).map Grid.toRows)
private def box27759_4_gram3_run0 : Option (Grid 12) := box27759_4_gram3_run0Rows.map Grid.ofRows
private theorem box27759_4_gram3_run0_eq : (box27759_4_gram2_left.bind (run row27759Orientation.signs 6 0x41a5a495a9539541a9839183)) = box27759_4_gram3_run0 := by decide +kernel

private theorem box27759_4_gram3_run : box27759_4_gram2_left.bind (run row27759Orientation.signs 6 0x41a5a495a9539541a9839183) = box27759_4_gram3_run0 :=
  box27759_4_gram3_run0_eq

def box27759_4_gram3 : Tree 12 := .close 6 0x41a5a495a9539541a9839183
private theorem box27759_4_gram3_checked : box27759_4_gram3.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box27759_4_gram3_run (by decide +kernel)

private def box27759_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram2_right.bind (run row27759Orientation.signs 1 0xb083))).map Grid.toRows)
private def box27759_4_gram4_run0 : Option (Grid 12) := box27759_4_gram4_run0Rows.map Grid.ofRows
private theorem box27759_4_gram4_run0_eq : (box27759_4_gram2_right.bind (run row27759Orientation.signs 1 0xb083)) = box27759_4_gram4_run0 := by decide +kernel

private theorem box27759_4_gram4_run : box27759_4_gram2_right.bind (run row27759Orientation.signs 1 0xb083) = box27759_4_gram4_run0 :=
  box27759_4_gram4_run0_eq

private def box27759_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram4_run0 0 0 1 9 (107092913610375) false).map Grid.toRows)
private def box27759_4_gram4_left : Option (Grid 12) := box27759_4_gram4_leftRows.map Grid.ofRows
private theorem box27759_4_gram4_left_eq : splitChild? row27759Orientation.signs box27759_4_gram4_run0 0 0 1 9 (107092913610375) false = box27759_4_gram4_left := by decide +kernel

private def box27759_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram4_run0 0 0 1 9 (107092913610375) true).map Grid.toRows)
private def box27759_4_gram4_right : Option (Grid 12) := box27759_4_gram4_rightRows.map Grid.ofRows
private theorem box27759_4_gram4_right_eq : splitChild? row27759Orientation.signs box27759_4_gram4_run0 0 0 1 9 (107092913610375) true = box27759_4_gram4_right := by decide +kernel

private def box27759_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram4_left.bind (run row27759Orientation.signs 12 0x50b9b5a88593b083ba739053859173918091509197419541))).map Grid.toRows)
private def box27759_4_gram5_run0 : Option (Grid 12) := box27759_4_gram5_run0Rows.map Grid.ofRows
private theorem box27759_4_gram5_run0_eq : (box27759_4_gram4_left.bind (run row27759Orientation.signs 12 0x50b9b5a88593b083ba739053859173918091509197419541)) = box27759_4_gram5_run0 := by decide +kernel

private theorem box27759_4_gram5_run : box27759_4_gram4_left.bind (run row27759Orientation.signs 12 0x50b9b5a88593b083ba739053859173918091509197419541) = box27759_4_gram5_run0 :=
  box27759_4_gram5_run0_eq

def box27759_4_gram5 : Tree 12 := .close 12 0x50b9b5a88593b083ba739053859173918091509197419541
private theorem box27759_4_gram5_checked : box27759_4_gram5.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27759_4_gram5_run (by decide +kernel)

private def box27759_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram4_right.bind (run row27759Orientation.signs 9 0xb490a95353414031a0984391509195419031))).map Grid.toRows)
private def box27759_4_gram6_run0 : Option (Grid 12) := box27759_4_gram6_run0Rows.map Grid.ofRows
private theorem box27759_4_gram6_run0_eq : (box27759_4_gram4_right.bind (run row27759Orientation.signs 9 0xb490a95353414031a0984391509195419031)) = box27759_4_gram6_run0 := by decide +kernel

private theorem box27759_4_gram6_run : box27759_4_gram4_right.bind (run row27759Orientation.signs 9 0xb490a95353414031a0984391509195419031) = box27759_4_gram6_run0 :=
  box27759_4_gram6_run0_eq

private def box27759_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram6_run0 0 0 8 9 (92614905574842) false).map Grid.toRows)
private def box27759_4_gram6_left : Option (Grid 12) := box27759_4_gram6_leftRows.map Grid.ofRows
private theorem box27759_4_gram6_left_eq : splitChild? row27759Orientation.signs box27759_4_gram6_run0 0 0 8 9 (92614905574842) false = box27759_4_gram6_left := by decide +kernel

private def box27759_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram6_run0 0 0 8 9 (92614905574842) true).map Grid.toRows)
private def box27759_4_gram6_right : Option (Grid 12) := box27759_4_gram6_rightRows.map Grid.ofRows
private theorem box27759_4_gram6_right_eq : splitChild? row27759Orientation.signs box27759_4_gram6_run0 0 0 8 9 (92614905574842) true = box27759_4_gram6_right := by decide +kernel

private def box27759_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram6_left.bind (run row27759Orientation.signs 14 0x40a3a453a043a05153415041403143b9b398a095a48585938493a983))).map Grid.toRows)
private def box27759_4_gram7_run0 : Option (Grid 12) := box27759_4_gram7_run0Rows.map Grid.ofRows
private theorem box27759_4_gram7_run0_eq : (box27759_4_gram6_left.bind (run row27759Orientation.signs 14 0x40a3a453a043a05153415041403143b9b398a095a48585938493a983)) = box27759_4_gram7_run0 := by decide +kernel

private theorem box27759_4_gram7_run : box27759_4_gram6_left.bind (run row27759Orientation.signs 14 0x40a3a453a043a05153415041403143b9b398a095a48585938493a983) = box27759_4_gram7_run0 :=
  box27759_4_gram7_run0_eq

def box27759_4_gram7 : Tree 12 := .close 14 0x40a3a453a043a05153415041403143b9b398a095a48585938493a983
private theorem box27759_4_gram7_checked : box27759_4_gram7.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box27759_4_gram7_run (by decide +kernel)

private def box27759_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram6_right.bind (run row27759Orientation.signs 7 0x5431435053b943b9b5a8b3988593))).map Grid.toRows)
private def box27759_4_gram8_run0 : Option (Grid 12) := box27759_4_gram8_run0Rows.map Grid.ofRows
private theorem box27759_4_gram8_run0_eq : (box27759_4_gram6_right.bind (run row27759Orientation.signs 7 0x5431435053b943b9b5a8b3988593)) = box27759_4_gram8_run0 := by decide +kernel

private theorem box27759_4_gram8_run : box27759_4_gram6_right.bind (run row27759Orientation.signs 7 0x5431435053b943b9b5a8b3988593) = box27759_4_gram8_run0 :=
  box27759_4_gram8_run0_eq

def box27759_4_gram8 : Tree 12 := .close 7 0x5431435053b943b9b5a8b3988593
private theorem box27759_4_gram8_checked : box27759_4_gram8.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box27759_4_gram8_run (by decide +kernel)

def box27759_4_gram6 : Tree 12 := .split 9 0xb490a95353414031a0984391509195419031 8 9 (92614905574842) box27759_4_gram7 box27759_4_gram8
private theorem box27759_4_gram6_checked : box27759_4_gram6.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box27759_4_gram6_run box27759_4_gram6_left_eq box27759_4_gram6_right_eq box27759_4_gram7_checked box27759_4_gram8_checked

def box27759_4_gram4 : Tree 12 := .split 1 0xb083 1 9 (107092913610375) box27759_4_gram5 box27759_4_gram6
private theorem box27759_4_gram4_checked : box27759_4_gram4.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box27759_4_gram4_run box27759_4_gram4_left_eq box27759_4_gram4_right_eq box27759_4_gram5_checked box27759_4_gram6_checked

def box27759_4_gram2 : Tree 12 := .split 3 0x803181938091 8 9 (71163291942859) box27759_4_gram3 box27759_4_gram4
private theorem box27759_4_gram2_checked : box27759_4_gram2.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box27759_4_gram2_run box27759_4_gram2_left_eq box27759_4_gram2_right_eq box27759_4_gram3_checked box27759_4_gram4_checked

private theorem box27759_4_gram9_run : box27759_4_gram1_right.bind (run row27759Orientation.signs 0 0x0) = box27759_4_gram1_right :=
  run_from_zero row27759Orientation.signs 0 box27759_4_gram1_right

private def box27759_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram1_right 0 0 8 9 (68282247473649) false).map Grid.toRows)
private def box27759_4_gram9_left : Option (Grid 12) := box27759_4_gram9_leftRows.map Grid.ofRows
private theorem box27759_4_gram9_left_eq : splitChild? row27759Orientation.signs box27759_4_gram1_right 0 0 8 9 (68282247473649) false = box27759_4_gram9_left := by decide +kernel

private def box27759_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram1_right 0 0 8 9 (68282247473649) true).map Grid.toRows)
private def box27759_4_gram9_right : Option (Grid 12) := box27759_4_gram9_rightRows.map Grid.ofRows
private theorem box27759_4_gram9_right_eq : splitChild? row27759Orientation.signs box27759_4_gram1_right 0 0 8 9 (68282247473649) true = box27759_4_gram9_right := by decide +kernel

private def box27759_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram9_left.bind (run row27759Orientation.signs 20 0xa453534143b9b39843a5a495a9535341b49043b943a5a49598b3b083a953b490b398b0988093a983))).map Grid.toRows)
private def box27759_4_gram10_run0 : Option (Grid 12) := box27759_4_gram10_run0Rows.map Grid.ofRows
private theorem box27759_4_gram10_run0_eq : (box27759_4_gram9_left.bind (run row27759Orientation.signs 20 0xa453534143b9b39843a5a495a9535341b49043b943a5a49598b3b083a953b490b398b0988093a983)) = box27759_4_gram10_run0 := by decide +kernel

private theorem box27759_4_gram10_run : box27759_4_gram9_left.bind (run row27759Orientation.signs 20 0xa453534143b9b39843a5a495a9535341b49043b943a5a49598b3b083a953b490b398b0988093a983) = box27759_4_gram10_run0 :=
  box27759_4_gram10_run0_eq

def box27759_4_gram10 : Tree 12 := .close 20 0xa453534143b9b39843a5a495a9535341b49043b943a5a49598b3b083a953b490b398b0988093a983
private theorem box27759_4_gram10_checked : box27759_4_gram10.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box27759_4_gram10_run (by decide +kernel)

private theorem box27759_4_gram11_run : box27759_4_gram9_right.bind (run row27759Orientation.signs 0 0x0) = box27759_4_gram9_right :=
  run_from_zero row27759Orientation.signs 0 box27759_4_gram9_right

private def box27759_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram9_right 0 0 1 9 (172787679652243) false).map Grid.toRows)
private def box27759_4_gram11_left : Option (Grid 12) := box27759_4_gram11_leftRows.map Grid.ofRows
private theorem box27759_4_gram11_left_eq : splitChild? row27759Orientation.signs box27759_4_gram9_right 0 0 1 9 (172787679652243) false = box27759_4_gram11_left := by decide +kernel

private def box27759_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram9_right 0 0 1 9 (172787679652243) true).map Grid.toRows)
private def box27759_4_gram11_right : Option (Grid 12) := box27759_4_gram11_rightRows.map Grid.ofRows
private theorem box27759_4_gram11_right_eq : splitChild? row27759Orientation.signs box27759_4_gram9_right 0 0 1 9 (172787679652243) true = box27759_4_gram11_right := by decide +kernel

private def box27759_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram11_left.bind (run row27759Orientation.signs 6 0x5341b493b193439195419031))).map Grid.toRows)
private def box27759_4_gram12_run0 : Option (Grid 12) := box27759_4_gram12_run0Rows.map Grid.ofRows
private theorem box27759_4_gram12_run0_eq : (box27759_4_gram11_left.bind (run row27759Orientation.signs 6 0x5341b493b193439195419031)) = box27759_4_gram12_run0 := by decide +kernel

private theorem box27759_4_gram12_run : box27759_4_gram11_left.bind (run row27759Orientation.signs 6 0x5341b493b193439195419031) = box27759_4_gram12_run0 :=
  box27759_4_gram12_run0_eq

private def box27759_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram12_run0 0 0 8 9 (91174383340237) false).map Grid.toRows)
private def box27759_4_gram12_left : Option (Grid 12) := box27759_4_gram12_leftRows.map Grid.ofRows
private theorem box27759_4_gram12_left_eq : splitChild? row27759Orientation.signs box27759_4_gram12_run0 0 0 8 9 (91174383340237) false = box27759_4_gram12_left := by decide +kernel

private def box27759_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram12_run0 0 0 8 9 (91174383340237) true).map Grid.toRows)
private def box27759_4_gram12_right : Option (Grid 12) := box27759_4_gram12_rightRows.map Grid.ofRows
private theorem box27759_4_gram12_right_eq : splitChild? row27759Orientation.signs box27759_4_gram12_run0 0 0 8 9 (91174383340237) true = box27759_4_gram12_right := by decide +kernel

private def box27759_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram12_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983))).map Grid.toRows)
private def box27759_4_gram13_run0 : Option (Grid 12) := box27759_4_gram13_run0Rows.map Grid.ofRows
private theorem box27759_4_gram13_run0_eq : (box27759_4_gram12_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983)) = box27759_4_gram13_run0 := by decide +kernel

private theorem box27759_4_gram13_run : box27759_4_gram12_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a953a983) = box27759_4_gram13_run0 :=
  box27759_4_gram13_run0_eq

def box27759_4_gram13 : Tree 12 := .close 5 0x41a5a495a195a953a983
private theorem box27759_4_gram13_checked : box27759_4_gram13.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box27759_4_gram13_run (by decide +kernel)

private def box27759_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram12_right.bind (run row27759Orientation.signs 13 0x53b9b5a8ba43b490a485b08384b184918031b398b19885938193))).map Grid.toRows)
private def box27759_4_gram14_run0 : Option (Grid 12) := box27759_4_gram14_run0Rows.map Grid.ofRows
private theorem box27759_4_gram14_run0_eq : (box27759_4_gram12_right.bind (run row27759Orientation.signs 13 0x53b9b5a8ba43b490a485b08384b184918031b398b19885938193)) = box27759_4_gram14_run0 := by decide +kernel

private theorem box27759_4_gram14_run : box27759_4_gram12_right.bind (run row27759Orientation.signs 13 0x53b9b5a8ba43b490a485b08384b184918031b398b19885938193) = box27759_4_gram14_run0 :=
  box27759_4_gram14_run0_eq

def box27759_4_gram14 : Tree 12 := .close 13 0x53b9b5a8ba43b490a485b08384b184918031b398b19885938193
private theorem box27759_4_gram14_checked : box27759_4_gram14.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box27759_4_gram14_run (by decide +kernel)

def box27759_4_gram12 : Tree 12 := .split 6 0x5341b493b193439195419031 8 9 (91174383340237) box27759_4_gram13 box27759_4_gram14
private theorem box27759_4_gram12_checked : box27759_4_gram12.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box27759_4_gram12_run box27759_4_gram12_left_eq box27759_4_gram12_right_eq box27759_4_gram13_checked box27759_4_gram14_checked

private def box27759_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram11_right.bind (run row27759Orientation.signs 4 0xb493504343919031))).map Grid.toRows)
private def box27759_4_gram15_run0 : Option (Grid 12) := box27759_4_gram15_run0Rows.map Grid.ofRows
private theorem box27759_4_gram15_run0_eq : (box27759_4_gram11_right.bind (run row27759Orientation.signs 4 0xb493504343919031)) = box27759_4_gram15_run0 := by decide +kernel

private theorem box27759_4_gram15_run : box27759_4_gram11_right.bind (run row27759Orientation.signs 4 0xb493504343919031) = box27759_4_gram15_run0 :=
  box27759_4_gram15_run0_eq

private def box27759_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram15_run0 0 0 8 9 (91174383340237) false).map Grid.toRows)
private def box27759_4_gram15_left : Option (Grid 12) := box27759_4_gram15_leftRows.map Grid.ofRows
private theorem box27759_4_gram15_left_eq : splitChild? row27759Orientation.signs box27759_4_gram15_run0 0 0 8 9 (91174383340237) false = box27759_4_gram15_left := by decide +kernel

private def box27759_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram15_run0 0 0 8 9 (91174383340237) true).map Grid.toRows)
private def box27759_4_gram15_right : Option (Grid 12) := box27759_4_gram15_rightRows.map Grid.ofRows
private theorem box27759_4_gram15_right_eq : splitChild? row27759Orientation.signs box27759_4_gram15_run0 0 0 8 9 (91174383340237) true = box27759_4_gram15_right := by decide +kernel

private def box27759_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram15_left.bind (run row27759Orientation.signs 1 0xa983))).map Grid.toRows)
private def box27759_4_gram16_run0 : Option (Grid 12) := box27759_4_gram16_run0Rows.map Grid.ofRows
private theorem box27759_4_gram16_run0_eq : (box27759_4_gram15_left.bind (run row27759Orientation.signs 1 0xa983)) = box27759_4_gram16_run0 := by decide +kernel

private theorem box27759_4_gram16_run : box27759_4_gram15_left.bind (run row27759Orientation.signs 1 0xa983) = box27759_4_gram16_run0 :=
  box27759_4_gram16_run0_eq

private def box27759_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram16_run0 0 0 1 9 (189211371162710) false).map Grid.toRows)
private def box27759_4_gram16_left : Option (Grid 12) := box27759_4_gram16_leftRows.map Grid.ofRows
private theorem box27759_4_gram16_left_eq : splitChild? row27759Orientation.signs box27759_4_gram16_run0 0 0 1 9 (189211371162710) false = box27759_4_gram16_left := by decide +kernel

private def box27759_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram16_run0 0 0 1 9 (189211371162710) true).map Grid.toRows)
private def box27759_4_gram16_right : Option (Grid 12) := box27759_4_gram16_rightRows.map Grid.ofRows
private theorem box27759_4_gram16_right_eq : splitChild? row27759Orientation.signs box27759_4_gram16_run0 0 0 1 9 (189211371162710) true = box27759_4_gram16_right := by decide +kernel

private def box27759_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram16_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541))).map Grid.toRows)
private def box27759_4_gram17_run0 : Option (Grid 12) := box27759_4_gram17_run0Rows.map Grid.ofRows
private theorem box27759_4_gram17_run0_eq : (box27759_4_gram16_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541)) = box27759_4_gram17_run0 := by decide +kernel

private theorem box27759_4_gram17_run : box27759_4_gram16_left.bind (run row27759Orientation.signs 5 0x41a5a495a195a9539541) = box27759_4_gram17_run0 :=
  box27759_4_gram17_run0_eq

def box27759_4_gram17 : Tree 12 := .close 5 0x41a5a495a195a9539541
private theorem box27759_4_gram17_checked : box27759_4_gram17.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27759_4_gram17_run (by decide +kernel)

private def box27759_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram16_right.bind (run row27759Orientation.signs 9 0x40a3a093a953a453a0515341439543919541))).map Grid.toRows)
private def box27759_4_gram18_run0 : Option (Grid 12) := box27759_4_gram18_run0Rows.map Grid.ofRows
private theorem box27759_4_gram18_run0_eq : (box27759_4_gram16_right.bind (run row27759Orientation.signs 9 0x40a3a093a953a453a0515341439543919541)) = box27759_4_gram18_run0 := by decide +kernel

private theorem box27759_4_gram18_run : box27759_4_gram16_right.bind (run row27759Orientation.signs 9 0x40a3a093a953a453a0515341439543919541) = box27759_4_gram18_run0 :=
  box27759_4_gram18_run0_eq

def box27759_4_gram18 : Tree 12 := .close 9 0x40a3a093a953a453a0515341439543919541
private theorem box27759_4_gram18_checked : box27759_4_gram18.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box27759_4_gram18_run (by decide +kernel)

def box27759_4_gram16 : Tree 12 := .split 1 0xa983 1 9 (189211371162710) box27759_4_gram17 box27759_4_gram18
private theorem box27759_4_gram16_checked : box27759_4_gram16.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box27759_4_gram16_run box27759_4_gram16_left_eq box27759_4_gram16_right_eq box27759_4_gram17_checked box27759_4_gram18_checked

private def box27759_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram15_right.bind (run row27759Orientation.signs 9 0xa9b8a451a051b490a183b083b39881938093))).map Grid.toRows)
private def box27759_4_gram19_run0 : Option (Grid 12) := box27759_4_gram19_run0Rows.map Grid.ofRows
private theorem box27759_4_gram19_run0_eq : (box27759_4_gram15_right.bind (run row27759Orientation.signs 9 0xa9b8a451a051b490a183b083b39881938093)) = box27759_4_gram19_run0 := by decide +kernel

private theorem box27759_4_gram19_run : box27759_4_gram15_right.bind (run row27759Orientation.signs 9 0xa9b8a451a051b490a183b083b39881938093) = box27759_4_gram19_run0 :=
  box27759_4_gram19_run0_eq

private def box27759_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram19_run0 0 0 1 9 (189211371162710) false).map Grid.toRows)
private def box27759_4_gram19_left : Option (Grid 12) := box27759_4_gram19_leftRows.map Grid.ofRows
private theorem box27759_4_gram19_left_eq : splitChild? row27759Orientation.signs box27759_4_gram19_run0 0 0 1 9 (189211371162710) false = box27759_4_gram19_left := by decide +kernel

private def box27759_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram19_run0 0 0 1 9 (189211371162710) true).map Grid.toRows)
private def box27759_4_gram19_right : Option (Grid 12) := box27759_4_gram19_rightRows.map Grid.ofRows
private theorem box27759_4_gram19_right_eq : splitChild? row27759Orientation.signs box27759_4_gram19_run0 0 0 1 9 (189211371162710) true = box27759_4_gram19_right := by decide +kernel

private def box27759_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram19_left.bind (run row27759Orientation.signs 9 0x40a9a9b8a098a954a453ba43539143919541))).map Grid.toRows)
private def box27759_4_gram20_run0 : Option (Grid 12) := box27759_4_gram20_run0Rows.map Grid.ofRows
private theorem box27759_4_gram20_run0_eq : (box27759_4_gram19_left.bind (run row27759Orientation.signs 9 0x40a9a9b8a098a954a453ba43539143919541)) = box27759_4_gram20_run0 := by decide +kernel

private theorem box27759_4_gram20_run : box27759_4_gram19_left.bind (run row27759Orientation.signs 9 0x40a9a9b8a098a954a453ba43539143919541) = box27759_4_gram20_run0 :=
  box27759_4_gram20_run0_eq

def box27759_4_gram20 : Tree 12 := .close 9 0x40a9a9b8a098a954a453ba43539143919541
private theorem box27759_4_gram20_checked : box27759_4_gram20.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box27759_4_gram20_run (by decide +kernel)

private def box27759_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram19_right.bind (run row27759Orientation.signs 13 0x50a9a9b8a098a095a094a9545093a453ba434391509195419031))).map Grid.toRows)
private def box27759_4_gram21_run0 : Option (Grid 12) := box27759_4_gram21_run0Rows.map Grid.ofRows
private theorem box27759_4_gram21_run0_eq : (box27759_4_gram19_right.bind (run row27759Orientation.signs 13 0x50a9a9b8a098a095a094a9545093a453ba434391509195419031)) = box27759_4_gram21_run0 := by decide +kernel

private theorem box27759_4_gram21_run : box27759_4_gram19_right.bind (run row27759Orientation.signs 13 0x50a9a9b8a098a095a094a9545093a453ba434391509195419031) = box27759_4_gram21_run0 :=
  box27759_4_gram21_run0_eq

def box27759_4_gram21 : Tree 12 := .close 13 0x50a9a9b8a098a095a094a9545093a453ba434391509195419031
private theorem box27759_4_gram21_checked : box27759_4_gram21.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box27759_4_gram21_run (by decide +kernel)

def box27759_4_gram19 : Tree 12 := .split 9 0xa9b8a451a051b490a183b083b39881938093 1 9 (189211371162710) box27759_4_gram20 box27759_4_gram21
private theorem box27759_4_gram19_checked : box27759_4_gram19.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box27759_4_gram19_run box27759_4_gram19_left_eq box27759_4_gram19_right_eq box27759_4_gram20_checked box27759_4_gram21_checked

def box27759_4_gram15 : Tree 12 := .split 4 0xb493504343919031 8 9 (91174383340237) box27759_4_gram16 box27759_4_gram19
private theorem box27759_4_gram15_checked : box27759_4_gram15.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box27759_4_gram15_run box27759_4_gram15_left_eq box27759_4_gram15_right_eq box27759_4_gram16_checked box27759_4_gram19_checked

def box27759_4_gram11 : Tree 12 := .split 0 0x0 1 9 (172787679652243) box27759_4_gram12 box27759_4_gram15
private theorem box27759_4_gram11_checked : box27759_4_gram11.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box27759_4_gram11_run box27759_4_gram11_left_eq box27759_4_gram11_right_eq box27759_4_gram12_checked box27759_4_gram15_checked

def box27759_4_gram9 : Tree 12 := .split 0 0x0 8 9 (68282247473649) box27759_4_gram10 box27759_4_gram11
private theorem box27759_4_gram9_checked : box27759_4_gram9.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box27759_4_gram9_run box27759_4_gram9_left_eq box27759_4_gram9_right_eq box27759_4_gram10_checked box27759_4_gram11_checked

def box27759_4_gram1 : Tree 12 := .split 5 0xb083b3988093a9839183 1 9 (139940296631309) box27759_4_gram2 box27759_4_gram9
private theorem box27759_4_gram1_checked : box27759_4_gram1.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27759_4_gram1_run box27759_4_gram1_left_eq box27759_4_gram1_right_eq box27759_4_gram2_checked box27759_4_gram9_checked

private theorem box27759_4_gram22_run : box27759_4_gram0_right.bind (run row27759Orientation.signs 0 0x0) = box27759_4_gram0_right :=
  run_from_zero row27759Orientation.signs 0 box27759_4_gram0_right

private def box27759_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram0_right 0 0 1 9 (129095109438965) false).map Grid.toRows)
private def box27759_4_gram22_left : Option (Grid 12) := box27759_4_gram22_leftRows.map Grid.ofRows
private theorem box27759_4_gram22_left_eq : splitChild? row27759Orientation.signs box27759_4_gram0_right 0 0 1 9 (129095109438965) false = box27759_4_gram22_left := by decide +kernel

private def box27759_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram0_right 0 0 1 9 (129095109438965) true).map Grid.toRows)
private def box27759_4_gram22_right : Option (Grid 12) := box27759_4_gram22_rightRows.map Grid.ofRows
private theorem box27759_4_gram22_right_eq : splitChild? row27759Orientation.signs box27759_4_gram0_right 0 0 1 9 (129095109438965) true = box27759_4_gram22_right := by decide +kernel

private def box27759_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram22_left.bind (run row27759Orientation.signs 9 0x4391b5818593b193b3849184849343919841))).map Grid.toRows)
private def box27759_4_gram23_run0 : Option (Grid 12) := box27759_4_gram23_run0Rows.map Grid.ofRows
private theorem box27759_4_gram23_run0_eq : (box27759_4_gram22_left.bind (run row27759Orientation.signs 9 0x4391b5818593b193b3849184849343919841)) = box27759_4_gram23_run0 := by decide +kernel

private theorem box27759_4_gram23_run : box27759_4_gram22_left.bind (run row27759Orientation.signs 9 0x4391b5818593b193b3849184849343919841) = box27759_4_gram23_run0 :=
  box27759_4_gram23_run0_eq

private def box27759_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram23_run0 0 0 8 9 (153095188680012) false).map Grid.toRows)
private def box27759_4_gram23_left : Option (Grid 12) := box27759_4_gram23_leftRows.map Grid.ofRows
private theorem box27759_4_gram23_left_eq : splitChild? row27759Orientation.signs box27759_4_gram23_run0 0 0 8 9 (153095188680012) false = box27759_4_gram23_left := by decide +kernel

private def box27759_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram23_run0 0 0 8 9 (153095188680012) true).map Grid.toRows)
private def box27759_4_gram23_right : Option (Grid 12) := box27759_4_gram23_rightRows.map Grid.ofRows
private theorem box27759_4_gram23_right_eq : splitChild? row27759Orientation.signs box27759_4_gram23_run0 0 0 8 9 (153095188680012) true = box27759_4_gram23_right := by decide +kernel

private def box27759_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram23_left.bind (run row27759Orientation.signs 7 0xa485719497b4b48173b8b398b198))).map Grid.toRows)
private def box27759_4_gram24_run0 : Option (Grid 12) := box27759_4_gram24_run0Rows.map Grid.ofRows
private theorem box27759_4_gram24_run0_eq : (box27759_4_gram23_left.bind (run row27759Orientation.signs 7 0xa485719497b4b48173b8b398b198)) = box27759_4_gram24_run0 := by decide +kernel

private theorem box27759_4_gram24_run : box27759_4_gram23_left.bind (run row27759Orientation.signs 7 0xa485719497b4b48173b8b398b198) = box27759_4_gram24_run0 :=
  box27759_4_gram24_run0_eq

private def box27759_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram24_run0 0 0 1 9 (92344488588873) false).map Grid.toRows)
private def box27759_4_gram24_left : Option (Grid 12) := box27759_4_gram24_leftRows.map Grid.ofRows
private theorem box27759_4_gram24_left_eq : splitChild? row27759Orientation.signs box27759_4_gram24_run0 0 0 1 9 (92344488588873) false = box27759_4_gram24_left := by decide +kernel

private def box27759_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram24_run0 0 0 1 9 (92344488588873) true).map Grid.toRows)
private def box27759_4_gram24_right : Option (Grid 12) := box27759_4_gram24_rightRows.map Grid.ofRows
private theorem box27759_4_gram24_right_eq : splitChild? row27759Orientation.signs box27759_4_gram24_run0 0 0 1 9 (92344488588873) true = box27759_4_gram24_right := by decide +kernel

private def box27759_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram24_left.bind (run row27759Orientation.signs 5 0x41a5a1848493a4834391))).map Grid.toRows)
private def box27759_4_gram25_run0 : Option (Grid 12) := box27759_4_gram25_run0Rows.map Grid.ofRows
private theorem box27759_4_gram25_run0_eq : (box27759_4_gram24_left.bind (run row27759Orientation.signs 5 0x41a5a1848493a4834391)) = box27759_4_gram25_run0 := by decide +kernel

private theorem box27759_4_gram25_run : box27759_4_gram24_left.bind (run row27759Orientation.signs 5 0x41a5a1848493a4834391) = box27759_4_gram25_run0 :=
  box27759_4_gram25_run0_eq

def box27759_4_gram25 : Tree 12 := .close 5 0x41a5a1848493a4834391
private theorem box27759_4_gram25_checked : box27759_4_gram25.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box27759_4_gram25_run (by decide +kernel)

private def box27759_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram24_right.bind (run row27759Orientation.signs 22 0xb5a8b5938593ba434351b49053b9b5a8a485b084b59385938493b083ba739053739143918091509197419541))).map Grid.toRows)
private def box27759_4_gram26_run0 : Option (Grid 12) := box27759_4_gram26_run0Rows.map Grid.ofRows
private theorem box27759_4_gram26_run0_eq : (box27759_4_gram24_right.bind (run row27759Orientation.signs 22 0xb5a8b5938593ba434351b49053b9b5a8a485b084b59385938493b083ba739053739143918091509197419541)) = box27759_4_gram26_run0 := by decide +kernel

private theorem box27759_4_gram26_run : box27759_4_gram24_right.bind (run row27759Orientation.signs 22 0xb5a8b5938593ba434351b49053b9b5a8a485b084b59385938493b083ba739053739143918091509197419541) = box27759_4_gram26_run0 :=
  box27759_4_gram26_run0_eq

def box27759_4_gram26 : Tree 12 := .close 22 0xb5a8b5938593ba434351b49053b9b5a8a485b084b59385938493b083ba739053739143918091509197419541
private theorem box27759_4_gram26_checked : box27759_4_gram26.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box27759_4_gram26_run (by decide +kernel)

def box27759_4_gram24 : Tree 12 := .split 7 0xa485719497b4b48173b8b398b198 1 9 (92344488588873) box27759_4_gram25 box27759_4_gram26
private theorem box27759_4_gram24_checked : box27759_4_gram24.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram23_left = true :=
  Tree.checkToFrom_split_eq box27759_4_gram24_run box27759_4_gram24_left_eq box27759_4_gram24_right_eq box27759_4_gram25_checked box27759_4_gram26_checked

private def box27759_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram23_right.bind (run row27759Orientation.signs 32 0xb1a8b1a7b197a187a795a785a975ba849784a154a7b3859384938193ba73a45373914391b781b48198419741954175415341a9b873b843b8b398b197a987a485819471949784758491848493))).map Grid.toRows)
private def box27759_4_gram27_run0 : Option (Grid 12) := box27759_4_gram27_run0Rows.map Grid.ofRows
private theorem box27759_4_gram27_run0_eq : (box27759_4_gram23_right.bind (run row27759Orientation.signs 32 0xb1a8b1a7b197a187a795a785a975ba849784a154a7b3859384938193ba73a45373914391b781b48198419741954175415341a9b873b843b8b398b197a987a485819471949784758491848493)) = box27759_4_gram27_run0 := by decide +kernel

private def box27759_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram27_run0.bind (run row27759Orientation.signs 6 0xb1a8b1a7b197a187a795a785))).map Grid.toRows)
private def box27759_4_gram27_run32 : Option (Grid 12) := box27759_4_gram27_run32Rows.map Grid.ofRows
private theorem box27759_4_gram27_run32_eq : (box27759_4_gram27_run0.bind (run row27759Orientation.signs 6 0xb1a8b1a7b197a187a795a785)) = box27759_4_gram27_run32 := by decide +kernel

private theorem box27759_4_gram27_run : box27759_4_gram23_right.bind (run row27759Orientation.signs 38 0xb1a8b1a7b197a187a795a785a975ba849784a154a7b3859384938193ba73a45373914391b781b48198419741954175415341a9b873b843b8b398b197a987a485819471949784758491848493) = box27759_4_gram27_run32 :=
  run_from_eq row27759Orientation.signs 32 6 0xb1a8b1a7b197a187a795a785a975ba849784a154a7b3859384938193ba73a45373914391b781b48198419741954175415341a9b873b843b8b398b197a987a485819471949784758491848493 box27759_4_gram27_run0_eq (box27759_4_gram27_run32_eq)

def box27759_4_gram27 : Tree 12 := .close 38 0xb1a8b1a7b197a187a795a785a975ba849784a154a7b3859384938193ba73a45373914391b781b48198419741954175415341a9b873b843b8b398b197a987a485819471949784758491848493
private theorem box27759_4_gram27_checked : box27759_4_gram27.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box27759_4_gram27_run (by decide +kernel)

def box27759_4_gram23 : Tree 12 := .split 9 0x4391b5818593b193b3849184849343919841 8 9 (153095188680012) box27759_4_gram24 box27759_4_gram27
private theorem box27759_4_gram23_checked : box27759_4_gram23.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box27759_4_gram23_run box27759_4_gram23_left_eq box27759_4_gram23_right_eq box27759_4_gram24_checked box27759_4_gram27_checked

private theorem box27759_4_gram28_run : box27759_4_gram22_right.bind (run row27759Orientation.signs 0 0x0) = box27759_4_gram22_right :=
  run_from_zero row27759Orientation.signs 0 box27759_4_gram22_right

private def box27759_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram22_right 0 0 8 9 (159850790940001) false).map Grid.toRows)
private def box27759_4_gram28_left : Option (Grid 12) := box27759_4_gram28_leftRows.map Grid.ofRows
private theorem box27759_4_gram28_left_eq : splitChild? row27759Orientation.signs box27759_4_gram22_right 0 0 8 9 (159850790940001) false = box27759_4_gram28_left := by decide +kernel

private def box27759_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram22_right 0 0 8 9 (159850790940001) true).map Grid.toRows)
private def box27759_4_gram28_right : Option (Grid 12) := box27759_4_gram28_rightRows.map Grid.ofRows
private theorem box27759_4_gram28_right_eq : splitChild? row27759Orientation.signs box27759_4_gram22_right 0 0 8 9 (159850790940001) true = box27759_4_gram28_right := by decide +kernel

private def box27759_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram28_left.bind (run row27759Orientation.signs 5 0xa4858490a9b8b3988593))).map Grid.toRows)
private def box27759_4_gram29_run0 : Option (Grid 12) := box27759_4_gram29_run0Rows.map Grid.ofRows
private theorem box27759_4_gram29_run0_eq : (box27759_4_gram28_left.bind (run row27759Orientation.signs 5 0xa4858490a9b8b3988593)) = box27759_4_gram29_run0 := by decide +kernel

private theorem box27759_4_gram29_run : box27759_4_gram28_left.bind (run row27759Orientation.signs 5 0xa4858490a9b8b3988593) = box27759_4_gram29_run0 :=
  box27759_4_gram29_run0_eq

private def box27759_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram29_run0 0 0 1 9 (167365086056071) false).map Grid.toRows)
private def box27759_4_gram29_left : Option (Grid 12) := box27759_4_gram29_leftRows.map Grid.ofRows
private theorem box27759_4_gram29_left_eq : splitChild? row27759Orientation.signs box27759_4_gram29_run0 0 0 1 9 (167365086056071) false = box27759_4_gram29_left := by decide +kernel

private def box27759_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram29_run0 0 0 1 9 (167365086056071) true).map Grid.toRows)
private def box27759_4_gram29_right : Option (Grid 12) := box27759_4_gram29_rightRows.map Grid.ofRows
private theorem box27759_4_gram29_right_eq : splitChild? row27759Orientation.signs box27759_4_gram29_run0 0 0 1 9 (167365086056071) true = box27759_4_gram29_right := by decide +kernel

private def box27759_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram29_left.bind (run row27759Orientation.signs 14 0xa9b8a953ba71a941a954a154a4535341a48585938493b19343919541))).map Grid.toRows)
private def box27759_4_gram30_run0 : Option (Grid 12) := box27759_4_gram30_run0Rows.map Grid.ofRows
private theorem box27759_4_gram30_run0_eq : (box27759_4_gram29_left.bind (run row27759Orientation.signs 14 0xa9b8a953ba71a941a954a154a4535341a48585938493b19343919541)) = box27759_4_gram30_run0 := by decide +kernel

private theorem box27759_4_gram30_run : box27759_4_gram29_left.bind (run row27759Orientation.signs 14 0xa9b8a953ba71a941a954a154a4535341a48585938493b19343919541) = box27759_4_gram30_run0 :=
  box27759_4_gram30_run0_eq

def box27759_4_gram30 : Tree 12 := .close 14 0xa9b8a953ba71a941a954a154a4535341a48585938493b19343919541
private theorem box27759_4_gram30_checked : box27759_4_gram30.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box27759_4_gram30_run (by decide +kernel)

private def box27759_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram29_right.bind (run row27759Orientation.signs 13 0xa9b8ba93a953ba71a941b198a954a154b1938193a45343919541))).map Grid.toRows)
private def box27759_4_gram31_run0 : Option (Grid 12) := box27759_4_gram31_run0Rows.map Grid.ofRows
private theorem box27759_4_gram31_run0_eq : (box27759_4_gram29_right.bind (run row27759Orientation.signs 13 0xa9b8ba93a953ba71a941b198a954a154b1938193a45343919541)) = box27759_4_gram31_run0 := by decide +kernel

private theorem box27759_4_gram31_run : box27759_4_gram29_right.bind (run row27759Orientation.signs 13 0xa9b8ba93a953ba71a941b198a954a154b1938193a45343919541) = box27759_4_gram31_run0 :=
  box27759_4_gram31_run0_eq

def box27759_4_gram31 : Tree 12 := .close 13 0xa9b8ba93a953ba71a941b198a954a154b1938193a45343919541
private theorem box27759_4_gram31_checked : box27759_4_gram31.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box27759_4_gram31_run (by decide +kernel)

def box27759_4_gram29 : Tree 12 := .split 5 0xa4858490a9b8b3988593 1 9 (167365086056071) box27759_4_gram30 box27759_4_gram31
private theorem box27759_4_gram29_checked : box27759_4_gram29.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box27759_4_gram29_run box27759_4_gram29_left_eq box27759_4_gram29_right_eq box27759_4_gram30_checked box27759_4_gram31_checked

private def box27759_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram28_right.bind (run row27759Orientation.signs 7 0xa7b397b8b3987398a48585938490))).map Grid.toRows)
private def box27759_4_gram32_run0 : Option (Grid 12) := box27759_4_gram32_run0Rows.map Grid.ofRows
private theorem box27759_4_gram32_run0_eq : (box27759_4_gram28_right.bind (run row27759Orientation.signs 7 0xa7b397b8b3987398a48585938490)) = box27759_4_gram32_run0 := by decide +kernel

private theorem box27759_4_gram32_run : box27759_4_gram28_right.bind (run row27759Orientation.signs 7 0xa7b397b8b3987398a48585938490) = box27759_4_gram32_run0 :=
  box27759_4_gram32_run0_eq

private def box27759_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram32_run0 0 0 1 9 (167365086056071) false).map Grid.toRows)
private def box27759_4_gram32_left : Option (Grid 12) := box27759_4_gram32_leftRows.map Grid.ofRows
private theorem box27759_4_gram32_left_eq : splitChild? row27759Orientation.signs box27759_4_gram32_run0 0 0 1 9 (167365086056071) false = box27759_4_gram32_left := by decide +kernel

private def box27759_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27759Orientation.signs box27759_4_gram32_run0 0 0 1 9 (167365086056071) true).map Grid.toRows)
private def box27759_4_gram32_right : Option (Grid 12) := box27759_4_gram32_rightRows.map Grid.ofRows
private theorem box27759_4_gram32_right_eq : splitChild? row27759Orientation.signs box27759_4_gram32_run0 0 0 1 9 (167365086056071) true = box27759_4_gram32_right := by decide +kernel

private def box27759_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram32_left.bind (run row27759Orientation.signs 15 0xa9b8a953ba719841a984a1548193a453b197a48571948593b19343919541))).map Grid.toRows)
private def box27759_4_gram33_run0 : Option (Grid 12) := box27759_4_gram33_run0Rows.map Grid.ofRows
private theorem box27759_4_gram33_run0_eq : (box27759_4_gram32_left.bind (run row27759Orientation.signs 15 0xa9b8a953ba719841a984a1548193a453b197a48571948593b19343919541)) = box27759_4_gram33_run0 := by decide +kernel

private theorem box27759_4_gram33_run : box27759_4_gram32_left.bind (run row27759Orientation.signs 15 0xa9b8a953ba719841a984a1548193a453b197a48571948593b19343919541) = box27759_4_gram33_run0 :=
  box27759_4_gram33_run0_eq

def box27759_4_gram33 : Tree 12 := .close 15 0xa9b8a953ba719841a984a1548193a453b197a48571948593b19343919541
private theorem box27759_4_gram33_checked : box27759_4_gram33.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box27759_4_gram33_run (by decide +kernel)

private def box27759_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27759_4_gram32_right.bind (run row27759Orientation.signs 10 0x53a9a9b8a953ba71b197a984a154b193a4534391))).map Grid.toRows)
private def box27759_4_gram34_run0 : Option (Grid 12) := box27759_4_gram34_run0Rows.map Grid.ofRows
private theorem box27759_4_gram34_run0_eq : (box27759_4_gram32_right.bind (run row27759Orientation.signs 10 0x53a9a9b8a953ba71b197a984a154b193a4534391)) = box27759_4_gram34_run0 := by decide +kernel

private theorem box27759_4_gram34_run : box27759_4_gram32_right.bind (run row27759Orientation.signs 10 0x53a9a9b8a953ba71b197a984a154b193a4534391) = box27759_4_gram34_run0 :=
  box27759_4_gram34_run0_eq

def box27759_4_gram34 : Tree 12 := .close 10 0x53a9a9b8a953ba71b197a984a154b193a4534391
private theorem box27759_4_gram34_checked : box27759_4_gram34.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box27759_4_gram34_run (by decide +kernel)

def box27759_4_gram32 : Tree 12 := .split 7 0xa7b397b8b3987398a48585938490 1 9 (167365086056071) box27759_4_gram33 box27759_4_gram34
private theorem box27759_4_gram32_checked : box27759_4_gram32.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box27759_4_gram32_run box27759_4_gram32_left_eq box27759_4_gram32_right_eq box27759_4_gram33_checked box27759_4_gram34_checked

def box27759_4_gram28 : Tree 12 := .split 0 0x0 8 9 (159850790940001) box27759_4_gram29 box27759_4_gram32
private theorem box27759_4_gram28_checked : box27759_4_gram28.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box27759_4_gram28_run box27759_4_gram28_left_eq box27759_4_gram28_right_eq box27759_4_gram29_checked box27759_4_gram32_checked

def box27759_4_gram22 : Tree 12 := .split 0 0x0 1 9 (129095109438965) box27759_4_gram23 box27759_4_gram28
private theorem box27759_4_gram22_checked : box27759_4_gram22.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27759_4_gram22_run box27759_4_gram22_left_eq box27759_4_gram22_right_eq box27759_4_gram23_checked box27759_4_gram28_checked

def box27759_4_gram0 : Tree 12 := .split 3 0xba8282714390 8 9 (114066519206825) box27759_4_gram1 box27759_4_gram22
private theorem box27759_4_gram0_checked : box27759_4_gram0.checkToFrom row27759Orientation.signs (fun _ => false) box27759_4_start = true :=
  Tree.checkToFrom_split_eq box27759_4_gram0_run box27759_4_gram0_left_eq box27759_4_gram0_right_eq box27759_4_gram1_checked box27759_4_gram22_checked

def box27759_4 : CoherenceTree 12 := .box box27759_4_gram0

theorem box27759_4_checked : box27759_4.withAngles row27759Pattern row27759Orientation.signs row27759Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27759Pattern) (s := row27759Orientation.signs) (cuts := row27759Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box27759_4_gram0)
    box27759_4_start_eq box27759_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
