module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box15.Bounds

/-! # Gram checks for row 29424 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram0_left.bind (run row29424Orientation.signs 3 0x764060828720))).map Grid.toRows)
private def box29424_15_gram1_run0 : Option (Grid 12) := box29424_15_gram1_run0Rows.map Grid.ofRows
private theorem box29424_15_gram1_run0_eq : (box29424_15_gram0_left.bind (run row29424Orientation.signs 3 0x764060828720)) = box29424_15_gram1_run0 := by decide +kernel

private theorem box29424_15_gram1_run : box29424_15_gram0_left.bind (run row29424Orientation.signs 3 0x764060828720) = box29424_15_gram1_run0 :=
  box29424_15_gram1_run0_eq

private def box29424_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram1_run0 0 0 2 4 (-102763655227369) false).map Grid.toRows)
private def box29424_15_gram1_left : Option (Grid 12) := box29424_15_gram1_leftRows.map Grid.ofRows
private theorem box29424_15_gram1_left_eq : splitChild? row29424Orientation.signs box29424_15_gram1_run0 0 0 2 4 (-102763655227369) false = box29424_15_gram1_left := by decide +kernel

private def box29424_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram1_run0 0 0 2 4 (-102763655227369) true).map Grid.toRows)
private def box29424_15_gram1_right : Option (Grid 12) := box29424_15_gram1_rightRows.map Grid.ofRows
private theorem box29424_15_gram1_right_eq : splitChild? row29424Orientation.signs box29424_15_gram1_run0 0 0 2 4 (-102763655227369) true = box29424_15_gram1_right := by decide +kernel

private def box29424_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram1_left.bind (run row29424Orientation.signs 9 0x804284728120876484724231324021408420))).map Grid.toRows)
private def box29424_15_gram2_run0 : Option (Grid 12) := box29424_15_gram2_run0Rows.map Grid.ofRows
private theorem box29424_15_gram2_run0_eq : (box29424_15_gram1_left.bind (run row29424Orientation.signs 9 0x804284728120876484724231324021408420)) = box29424_15_gram2_run0 := by decide +kernel

private theorem box29424_15_gram2_run : box29424_15_gram1_left.bind (run row29424Orientation.signs 9 0x804284728120876484724231324021408420) = box29424_15_gram2_run0 :=
  box29424_15_gram2_run0_eq

private def box29424_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram2_run0 0 0 0 8 (101622087985254) false).map Grid.toRows)
private def box29424_15_gram2_left : Option (Grid 12) := box29424_15_gram2_leftRows.map Grid.ofRows
private theorem box29424_15_gram2_left_eq : splitChild? row29424Orientation.signs box29424_15_gram2_run0 0 0 0 8 (101622087985254) false = box29424_15_gram2_left := by decide +kernel

private def box29424_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram2_run0 0 0 0 8 (101622087985254) true).map Grid.toRows)
private def box29424_15_gram2_right : Option (Grid 12) := box29424_15_gram2_rightRows.map Grid.ofRows
private theorem box29424_15_gram2_right_eq : splitChild? row29424Orientation.signs box29424_15_gram2_run0 0 0 0 8 (101622087985254) true = box29424_15_gram2_right := by decide +kernel

private def box29424_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram2_left.bind (run row29424Orientation.signs 3 0x847242808420))).map Grid.toRows)
private def box29424_15_gram3_run0 : Option (Grid 12) := box29424_15_gram3_run0Rows.map Grid.ofRows
private theorem box29424_15_gram3_run0_eq : (box29424_15_gram2_left.bind (run row29424Orientation.signs 3 0x847242808420)) = box29424_15_gram3_run0 := by decide +kernel

private theorem box29424_15_gram3_run : box29424_15_gram2_left.bind (run row29424Orientation.signs 3 0x847242808420) = box29424_15_gram3_run0 :=
  box29424_15_gram3_run0_eq

def box29424_15_gram3 : Tree 12 := .close 3 0x847242808420
private theorem box29424_15_gram3_checked : box29424_15_gram3.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram3_run (by decide +kernel)

private def box29424_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram2_right.bind (run row29424Orientation.signs 11 0xa2877082876476827642862184704270814070828764))).map Grid.toRows)
private def box29424_15_gram4_run0 : Option (Grid 12) := box29424_15_gram4_run0Rows.map Grid.ofRows
private theorem box29424_15_gram4_run0_eq : (box29424_15_gram2_right.bind (run row29424Orientation.signs 11 0xa2877082876476827642862184704270814070828764)) = box29424_15_gram4_run0 := by decide +kernel

private theorem box29424_15_gram4_run : box29424_15_gram2_right.bind (run row29424Orientation.signs 11 0xa2877082876476827642862184704270814070828764) = box29424_15_gram4_run0 :=
  box29424_15_gram4_run0_eq

private def box29424_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram4_run0 0 0 2 4 (-122486599827608) false).map Grid.toRows)
private def box29424_15_gram4_left : Option (Grid 12) := box29424_15_gram4_leftRows.map Grid.ofRows
private theorem box29424_15_gram4_left_eq : splitChild? row29424Orientation.signs box29424_15_gram4_run0 0 0 2 4 (-122486599827608) false = box29424_15_gram4_left := by decide +kernel

private def box29424_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram4_run0 0 0 2 4 (-122486599827608) true).map Grid.toRows)
private def box29424_15_gram4_right : Option (Grid 12) := box29424_15_gram4_rightRows.map Grid.ofRows
private theorem box29424_15_gram4_right_eq : splitChild? row29424Orientation.signs box29424_15_gram4_run0 0 0 2 4 (-122486599827608) true = box29424_15_gram4_right := by decide +kernel

private def box29424_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram4_left.bind (run row29424Orientation.signs 1 0x7420))).map Grid.toRows)
private def box29424_15_gram5_run0 : Option (Grid 12) := box29424_15_gram5_run0Rows.map Grid.ofRows
private theorem box29424_15_gram5_run0_eq : (box29424_15_gram4_left.bind (run row29424Orientation.signs 1 0x7420)) = box29424_15_gram5_run0 := by decide +kernel

private theorem box29424_15_gram5_run : box29424_15_gram4_left.bind (run row29424Orientation.signs 1 0x7420) = box29424_15_gram5_run0 :=
  box29424_15_gram5_run0_eq

def box29424_15_gram5 : Tree 12 := .close 1 0x7420
private theorem box29424_15_gram5_checked : box29424_15_gram5.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram5_run (by decide +kernel)

private def box29424_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram4_right.bind (run row29424Orientation.signs 31 0xa470a0872174876490837682a0518621734081407140a386a186a684617470828142804250618340634081407140a68761748764a6826082867284727642))).map Grid.toRows)
private def box29424_15_gram6_run0 : Option (Grid 12) := box29424_15_gram6_run0Rows.map Grid.ofRows
private theorem box29424_15_gram6_run0_eq : (box29424_15_gram4_right.bind (run row29424Orientation.signs 31 0xa470a0872174876490837682a0518621734081407140a386a186a684617470828142804250618340634081407140a68761748764a6826082867284727642)) = box29424_15_gram6_run0 := by decide +kernel

private theorem box29424_15_gram6_run : box29424_15_gram4_right.bind (run row29424Orientation.signs 31 0xa470a0872174876490837682a0518621734081407140a386a186a684617470828142804250618340634081407140a68761748764a6826082867284727642) = box29424_15_gram6_run0 :=
  box29424_15_gram6_run0_eq

private def box29424_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram6_run0 0 0 0 8 (121428134310962) false).map Grid.toRows)
private def box29424_15_gram6_left : Option (Grid 12) := box29424_15_gram6_leftRows.map Grid.ofRows
private theorem box29424_15_gram6_left_eq : splitChild? row29424Orientation.signs box29424_15_gram6_run0 0 0 0 8 (121428134310962) false = box29424_15_gram6_left := by decide +kernel

private def box29424_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram6_run0 0 0 0 8 (121428134310962) true).map Grid.toRows)
private def box29424_15_gram6_right : Option (Grid 12) := box29424_15_gram6_rightRows.map Grid.ofRows
private theorem box29424_15_gram6_right_eq : splitChild? row29424Orientation.signs box29424_15_gram6_run0 0 0 0 8 (121428134310962) true = box29424_15_gram6_right := by decide +kernel

private def box29424_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram6_left.bind (run row29424Orientation.signs 4 0x8074876470828420))).map Grid.toRows)
private def box29424_15_gram7_run0 : Option (Grid 12) := box29424_15_gram7_run0Rows.map Grid.ofRows
private theorem box29424_15_gram7_run0_eq : (box29424_15_gram6_left.bind (run row29424Orientation.signs 4 0x8074876470828420)) = box29424_15_gram7_run0 := by decide +kernel

private theorem box29424_15_gram7_run : box29424_15_gram6_left.bind (run row29424Orientation.signs 4 0x8074876470828420) = box29424_15_gram7_run0 :=
  box29424_15_gram7_run0_eq

def box29424_15_gram7 : Tree 12 := .close 4 0x8074876470828420
private theorem box29424_15_gram7_checked : box29424_15_gram7.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram7_run (by decide +kernel)

private def box29424_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram6_right.bind (run row29424Orientation.signs 32 0x1093908291525291928192615261965165b995b696b5954391329681658154819281948065b995b685a4657495439043913296816581548192818621942194803280a470754083408140213085a4907350739732913292815471a0513280a47084708340734081407140a09885a7a18650a4a684a084617475a3907370829732913292815471a3717541a4708470a370734071402130a098a087a186a6848764908390737682708297329132928186219780328083408140))).map Grid.toRows)
private def box29424_15_gram8_run0 : Option (Grid 12) := box29424_15_gram8_run0Rows.map Grid.ofRows
private theorem box29424_15_gram8_run0_eq : (box29424_15_gram6_right.bind (run row29424Orientation.signs 32 0x1093908291525291928192615261965165b995b696b5954391329681658154819281948065b995b685a4657495439043913296816581548192818621942194803280a470754083408140213085a4907350739732913292815471a0513280a47084708340734081407140a09885a7a18650a4a684a084617475a3907370829732913292815471a3717541a4708470a370734071402130a098a087a186a6848764908390737682708297329132928186219780328083408140)) = box29424_15_gram8_run0 := by decide +kernel

private def box29424_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram8_run0.bind (run row29424Orientation.signs 32 0x1093908291525291928192615261965165b995b696b5954391329681658154819281948065b995b685a4657495439043913296816581548192818621942194803280a470754083408140213085a4907350739732913292815471a0513280a47084708340734081407140a09885a7a18650a4a684a0846174))).map Grid.toRows)
private def box29424_15_gram8_run32 : Option (Grid 12) := box29424_15_gram8_run32Rows.map Grid.ofRows
private theorem box29424_15_gram8_run32_eq : (box29424_15_gram8_run0.bind (run row29424Orientation.signs 32 0x1093908291525291928192615261965165b995b696b5954391329681658154819281948065b995b685a4657495439043913296816581548192818621942194803280a470754083408140213085a4907350739732913292815471a0513280a47084708340734081407140a09885a7a18650a4a684a0846174)) = box29424_15_gram8_run32 := by decide +kernel

private def box29424_15_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram8_run32.bind (run row29424Orientation.signs 28 0x1093908291525291928192615261965165b995b696b5954391329681658154819281948065b995b685a46574954390439132968165815481))).map Grid.toRows)
private def box29424_15_gram8_run64 : Option (Grid 12) := box29424_15_gram8_run64Rows.map Grid.ofRows
private theorem box29424_15_gram8_run64_eq : (box29424_15_gram8_run32.bind (run row29424Orientation.signs 28 0x1093908291525291928192615261965165b995b696b5954391329681658154819281948065b995b685a46574954390439132968165815481)) = box29424_15_gram8_run64 := by decide +kernel

private theorem box29424_15_gram8_run : box29424_15_gram6_right.bind (run row29424Orientation.signs 92 0x1093908291525291928192615261965165b995b696b5954391329681658154819281948065b995b685a4657495439043913296816581548192818621942194803280a470754083408140213085a4907350739732913292815471a0513280a47084708340734081407140a09885a7a18650a4a684a084617475a3907370829732913292815471a3717541a4708470a370734071402130a098a087a186a6848764908390737682708297329132928186219780328083408140) = box29424_15_gram8_run64 :=
  run_from_eq row29424Orientation.signs 32 60 0x1093908291525291928192615261965165b995b696b5954391329681658154819281948065b995b685a4657495439043913296816581548192818621942194803280a470754083408140213085a4907350739732913292815471a0513280a47084708340734081407140a09885a7a18650a4a684a084617475a3907370829732913292815471a3717541a4708470a370734071402130a098a087a186a6848764908390737682708297329132928186219780328083408140 box29424_15_gram8_run0_eq (run_from_eq row29424Orientation.signs 32 28 0x1093908291525291928192615261965165b995b696b5954391329681658154819281948065b995b685a4657495439043913296816581548192818621942194803280a470754083408140213085a4907350739732913292815471a0513280a47084708340734081407140a09885a7a18650a4a684a0846174 box29424_15_gram8_run32_eq (box29424_15_gram8_run64_eq))

def box29424_15_gram8 : Tree 12 := .close 92 0x1093908291525291928192615261965165b995b696b5954391329681658154819281948065b995b685a4657495439043913296816581548192818621942194803280a470754083408140213085a4907350739732913292815471a0513280a47084708340734081407140a09885a7a18650a4a684a084617475a3907370829732913292815471a3717541a4708470a370734071402130a098a087a186a6848764908390737682708297329132928186219780328083408140
private theorem box29424_15_gram8_checked : box29424_15_gram8.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram8_run (by decide +kernel)

def box29424_15_gram6 : Tree 12 := .split 31 0xa470a0872174876490837682a0518621734081407140a386a186a684617470828142804250618340634081407140a68761748764a6826082867284727642 0 8 (121428134310962) box29424_15_gram7 box29424_15_gram8
private theorem box29424_15_gram6_checked : box29424_15_gram6.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram6_run box29424_15_gram6_left_eq box29424_15_gram6_right_eq box29424_15_gram7_checked box29424_15_gram8_checked

def box29424_15_gram4 : Tree 12 := .split 11 0xa2877082876476827642862184704270814070828764 2 4 (-122486599827608) box29424_15_gram5 box29424_15_gram6
private theorem box29424_15_gram4_checked : box29424_15_gram4.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram4_run box29424_15_gram4_left_eq box29424_15_gram4_right_eq box29424_15_gram5_checked box29424_15_gram6_checked

def box29424_15_gram2 : Tree 12 := .split 9 0x804284728120876484724231324021408420 0 8 (101622087985254) box29424_15_gram3 box29424_15_gram4
private theorem box29424_15_gram2_checked : box29424_15_gram2.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram2_run box29424_15_gram2_left_eq box29424_15_gram2_right_eq box29424_15_gram3_checked box29424_15_gram4_checked

private def box29424_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram1_right.bind (run row29424Orientation.signs 6 0x806270626031734084627642))).map Grid.toRows)
private def box29424_15_gram9_run0 : Option (Grid 12) := box29424_15_gram9_run0Rows.map Grid.ofRows
private theorem box29424_15_gram9_run0_eq : (box29424_15_gram1_right.bind (run row29424Orientation.signs 6 0x806270626031734084627642)) = box29424_15_gram9_run0 := by decide +kernel

private theorem box29424_15_gram9_run : box29424_15_gram1_right.bind (run row29424Orientation.signs 6 0x806270626031734084627642) = box29424_15_gram9_run0 :=
  box29424_15_gram9_run0_eq

private def box29424_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram9_run0 0 0 0 8 (96681506315844) false).map Grid.toRows)
private def box29424_15_gram9_left : Option (Grid 12) := box29424_15_gram9_leftRows.map Grid.ofRows
private theorem box29424_15_gram9_left_eq : splitChild? row29424Orientation.signs box29424_15_gram9_run0 0 0 0 8 (96681506315844) false = box29424_15_gram9_left := by decide +kernel

private def box29424_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram9_run0 0 0 0 8 (96681506315844) true).map Grid.toRows)
private def box29424_15_gram9_right : Option (Grid 12) := box29424_15_gram9_rightRows.map Grid.ofRows
private theorem box29424_15_gram9_right_eq : splitChild? row29424Orientation.signs box29424_15_gram9_run0 0 0 0 8 (96681506315844) true = box29424_15_gram9_right := by decide +kernel

private def box29424_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram9_left.bind (run row29424Orientation.signs 32 0x7043738283727340832032107043738283728732213083203210213032404230321032808370734021404230321080627062602187607640213061203210218660823280834081308420))).map Grid.toRows)
private def box29424_15_gram10_run0 : Option (Grid 12) := box29424_15_gram10_run0Rows.map Grid.ofRows
private theorem box29424_15_gram10_run0_eq : (box29424_15_gram9_left.bind (run row29424Orientation.signs 32 0x7043738283727340832032107043738283728732213083203210213032404230321032808370734021404230321080627062602187607640213061203210218660823280834081308420)) = box29424_15_gram10_run0 := by decide +kernel

private def box29424_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram10_run0.bind (run row29424Orientation.signs 5 0x70437382837273408320))).map Grid.toRows)
private def box29424_15_gram10_run32 : Option (Grid 12) := box29424_15_gram10_run32Rows.map Grid.ofRows
private theorem box29424_15_gram10_run32_eq : (box29424_15_gram10_run0.bind (run row29424Orientation.signs 5 0x70437382837273408320)) = box29424_15_gram10_run32 := by decide +kernel

private theorem box29424_15_gram10_run : box29424_15_gram9_left.bind (run row29424Orientation.signs 37 0x7043738283727340832032107043738283728732213083203210213032404230321032808370734021404230321080627062602187607640213061203210218660823280834081308420) = box29424_15_gram10_run32 :=
  run_from_eq row29424Orientation.signs 32 5 0x7043738283727340832032107043738283728732213083203210213032404230321032808370734021404230321080627062602187607640213061203210218660823280834081308420 box29424_15_gram10_run0_eq (box29424_15_gram10_run32_eq)

def box29424_15_gram10 : Tree 12 := .close 37 0x7043738283727340832032107043738283728732213083203210213032404230321032808370734021404230321080627062602187607640213061203210218660823280834081308420
private theorem box29424_15_gram10_checked : box29424_15_gram10.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram10_run (by decide +kernel)

private def box29424_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram9_right.bind (run row29424Orientation.signs 2 0x83708760))).map Grid.toRows)
private def box29424_15_gram11_run0 : Option (Grid 12) := box29424_15_gram11_run0Rows.map Grid.ofRows
private theorem box29424_15_gram11_run0_eq : (box29424_15_gram9_right.bind (run row29424Orientation.signs 2 0x83708760)) = box29424_15_gram11_run0 := by decide +kernel

private theorem box29424_15_gram11_run : box29424_15_gram9_right.bind (run row29424Orientation.signs 2 0x83708760) = box29424_15_gram11_run0 :=
  box29424_15_gram11_run0_eq

private def box29424_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram11_run0 0 0 2 4 (-66320013590486) false).map Grid.toRows)
private def box29424_15_gram11_left : Option (Grid 12) := box29424_15_gram11_leftRows.map Grid.ofRows
private theorem box29424_15_gram11_left_eq : splitChild? row29424Orientation.signs box29424_15_gram11_run0 0 0 2 4 (-66320013590486) false = box29424_15_gram11_left := by decide +kernel

private def box29424_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram11_run0 0 0 2 4 (-66320013590486) true).map Grid.toRows)
private def box29424_15_gram11_right : Option (Grid 12) := box29424_15_gram11_rightRows.map Grid.ofRows
private theorem box29424_15_gram11_right_eq : splitChild? row29424Orientation.signs box29424_15_gram11_run0 0 0 2 4 (-66320013590486) true = box29424_15_gram11_right := by decide +kernel

private theorem box29424_15_gram12_run : box29424_15_gram11_left.bind (run row29424Orientation.signs 0 0x0) = box29424_15_gram11_left :=
  run_from_zero row29424Orientation.signs 0 box29424_15_gram11_left

private def box29424_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram11_left 0 0 0 8 (114947728173138) false).map Grid.toRows)
private def box29424_15_gram12_left : Option (Grid 12) := box29424_15_gram12_leftRows.map Grid.ofRows
private theorem box29424_15_gram12_left_eq : splitChild? row29424Orientation.signs box29424_15_gram11_left 0 0 0 8 (114947728173138) false = box29424_15_gram12_left := by decide +kernel

private def box29424_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram11_left 0 0 0 8 (114947728173138) true).map Grid.toRows)
private def box29424_15_gram12_right : Option (Grid 12) := box29424_15_gram12_rightRows.map Grid.ofRows
private theorem box29424_15_gram12_right_eq : splitChild? row29424Orientation.signs box29424_15_gram11_left 0 0 0 8 (114947728173138) true = box29424_15_gram12_right := by decide +kernel

private def box29424_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram12_left.bind (run row29424Orientation.signs 32 0xa05150418621542152a3904370829281a3719421a321a287a187a087b165617487329132928152619480a3707340814071402130832081203210a087904370828472764287329132a361a051a34152314231942184216321734042302130832081203210a1876584a6746174928370827642873291329281a4715061a470834073408140714042302130832081203210a187a087a186a682a0827082a67284727642604287327140843042302130832081203210a28761747082873254718740734081407140213083203210b762706260213240214021306082328083408420))).map Grid.toRows)
private def box29424_15_gram13_run0 : Option (Grid 12) := box29424_15_gram13_run0Rows.map Grid.ofRows
private theorem box29424_15_gram13_run0_eq : (box29424_15_gram12_left.bind (run row29424Orientation.signs 32 0xa05150418621542152a3904370829281a3719421a321a287a187a087b165617487329132928152619480a3707340814071402130832081203210a087904370828472764287329132a361a051a34152314231942184216321734042302130832081203210a1876584a6746174928370827642873291329281a4715061a470834073408140714042302130832081203210a187a087a186a682a0827082a67284727642604287327140843042302130832081203210a28761747082873254718740734081407140213083203210b762706260213240214021306082328083408420)) = box29424_15_gram13_run0 := by decide +kernel

private def box29424_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram13_run0.bind (run row29424Orientation.signs 32 0xa05150418621542152a3904370829281a3719421a321a287a187a087b165617487329132928152619480a3707340814071402130832081203210a087904370828472764287329132a361a051a34152314231942184216321734042302130832081203210a1876584a6746174928370827642873291329281a4715061a470834073408140714042302130832081203210a187a087a186a682a0827082a6728472))).map Grid.toRows)
private def box29424_15_gram13_run32 : Option (Grid 12) := box29424_15_gram13_run32Rows.map Grid.ofRows
private theorem box29424_15_gram13_run32_eq : (box29424_15_gram13_run0.bind (run row29424Orientation.signs 32 0xa05150418621542152a3904370829281a3719421a321a287a187a087b165617487329132928152619480a3707340814071402130832081203210a087904370828472764287329132a361a051a34152314231942184216321734042302130832081203210a1876584a6746174928370827642873291329281a4715061a470834073408140714042302130832081203210a187a087a186a682a0827082a6728472)) = box29424_15_gram13_run32 := by decide +kernel

private def box29424_15_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram13_run32.bind (run row29424Orientation.signs 32 0xa05150418621542152a3904370829281a3719421a321a287a187a087b165617487329132928152619480a3707340814071402130832081203210a087904370828472764287329132a361a051a341523142319421842163217340423021308320))).map Grid.toRows)
private def box29424_15_gram13_run64 : Option (Grid 12) := box29424_15_gram13_run64Rows.map Grid.ofRows
private theorem box29424_15_gram13_run64_eq : (box29424_15_gram13_run32.bind (run row29424Orientation.signs 32 0xa05150418621542152a3904370829281a3719421a321a287a187a087b165617487329132928152619480a3707340814071402130832081203210a087904370828472764287329132a361a051a341523142319421842163217340423021308320)) = box29424_15_gram13_run64 := by decide +kernel

private def box29424_15_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram13_run64.bind (run row29424Orientation.signs 16 0xa05150418621542152a3904370829281a3719421a321a287a187a087b1656174))).map Grid.toRows)
private def box29424_15_gram13_run96 : Option (Grid 12) := box29424_15_gram13_run96Rows.map Grid.ofRows
private theorem box29424_15_gram13_run96_eq : (box29424_15_gram13_run64.bind (run row29424Orientation.signs 16 0xa05150418621542152a3904370829281a3719421a321a287a187a087b1656174)) = box29424_15_gram13_run96 := by decide +kernel

private theorem box29424_15_gram13_run : box29424_15_gram12_left.bind (run row29424Orientation.signs 112 0xa05150418621542152a3904370829281a3719421a321a287a187a087b165617487329132928152619480a3707340814071402130832081203210a087904370828472764287329132a361a051a34152314231942184216321734042302130832081203210a1876584a6746174928370827642873291329281a4715061a470834073408140714042302130832081203210a187a087a186a682a0827082a67284727642604287327140843042302130832081203210a28761747082873254718740734081407140213083203210b762706260213240214021306082328083408420) = box29424_15_gram13_run96 :=
  run_from_eq row29424Orientation.signs 32 80 0xa05150418621542152a3904370829281a3719421a321a287a187a087b165617487329132928152619480a3707340814071402130832081203210a087904370828472764287329132a361a051a34152314231942184216321734042302130832081203210a1876584a6746174928370827642873291329281a4715061a470834073408140714042302130832081203210a187a087a186a682a0827082a67284727642604287327140843042302130832081203210a28761747082873254718740734081407140213083203210b762706260213240214021306082328083408420 box29424_15_gram13_run0_eq (run_from_eq row29424Orientation.signs 32 48 0xa05150418621542152a3904370829281a3719421a321a287a187a087b165617487329132928152619480a3707340814071402130832081203210a087904370828472764287329132a361a051a34152314231942184216321734042302130832081203210a1876584a6746174928370827642873291329281a4715061a470834073408140714042302130832081203210a187a087a186a682a0827082a6728472 box29424_15_gram13_run32_eq (run_from_eq row29424Orientation.signs 32 16 0xa05150418621542152a3904370829281a3719421a321a287a187a087b165617487329132928152619480a3707340814071402130832081203210a087904370828472764287329132a361a051a341523142319421842163217340423021308320 box29424_15_gram13_run64_eq (box29424_15_gram13_run96_eq)))

private def box29424_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram13_run96 0 0 2 4 (-93457455146521) false).map Grid.toRows)
private def box29424_15_gram13_left : Option (Grid 12) := box29424_15_gram13_leftRows.map Grid.ofRows
private theorem box29424_15_gram13_left_eq : splitChild? row29424Orientation.signs box29424_15_gram13_run96 0 0 2 4 (-93457455146521) false = box29424_15_gram13_left := by decide +kernel

private def box29424_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram13_run96 0 0 2 4 (-93457455146521) true).map Grid.toRows)
private def box29424_15_gram13_right : Option (Grid 12) := box29424_15_gram13_rightRows.map Grid.ofRows
private theorem box29424_15_gram13_right_eq : splitChild? row29424Orientation.signs box29424_15_gram13_run96 0 0 2 4 (-93457455146521) true = box29424_15_gram13_right := by decide +kernel

private def box29424_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram13_left.bind (run row29424Orientation.signs 32 0xa45254815281a2615261a651a670a47065b995b796b5b79585a4a0846574617475a3b7639543973265b196815481a361a05195216321532197809480a670a470a3407340714085a7b397a087a186b1a5a6846174507475a352a3ba73b763904370828142804291329281a371a0517541862194216321602197809480a470a37073408140714081203210b397a687a287a087a18650a4a684a084a6746174b76390438672847287427642814270426042913292819421b321632197809480a470734081407140214084208120))).map Grid.toRows)
private def box29424_15_gram14_run0 : Option (Grid 12) := box29424_15_gram14_run0Rows.map Grid.ofRows
private theorem box29424_15_gram14_run0_eq : (box29424_15_gram13_left.bind (run row29424Orientation.signs 32 0xa45254815281a2615261a651a670a47065b995b796b5b79585a4a0846574617475a3b7639543973265b196815481a361a05195216321532197809480a670a470a3407340714085a7b397a087a186b1a5a6846174507475a352a3ba73b763904370828142804291329281a371a0517541862194216321602197809480a470a37073408140714081203210b397a687a287a087a18650a4a684a084a6746174b76390438672847287427642814270426042913292819421b321632197809480a470734081407140214084208120)) = box29424_15_gram14_run0 := by decide +kernel

private def box29424_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram14_run0.bind (run row29424Orientation.signs 32 0xa45254815281a2615261a651a670a47065b995b796b5b79585a4a0846574617475a3b7639543973265b196815481a361a05195216321532197809480a670a470a3407340714085a7b397a087a186b1a5a6846174507475a352a3ba73b763904370828142804291329281a371a0517541862194216321602197809480a470a37073408140714081203210b397))).map Grid.toRows)
private def box29424_15_gram14_run32 : Option (Grid 12) := box29424_15_gram14_run32Rows.map Grid.ofRows
private theorem box29424_15_gram14_run32_eq : (box29424_15_gram14_run0.bind (run row29424Orientation.signs 32 0xa45254815281a2615261a651a670a47065b995b796b5b79585a4a0846574617475a3b7639543973265b196815481a361a05195216321532197809480a670a470a3407340714085a7b397a087a186b1a5a6846174507475a352a3ba73b763904370828142804291329281a371a0517541862194216321602197809480a470a37073408140714081203210b397)) = box29424_15_gram14_run32 := by decide +kernel

private def box29424_15_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram14_run32.bind (run row29424Orientation.signs 32 0xa45254815281a2615261a651a670a47065b995b796b5b79585a4a0846574617475a3b7639543973265b196815481a361a05195216321532197809480a670a470a3407340714085a7b397a087))).map Grid.toRows)
private def box29424_15_gram14_run64 : Option (Grid 12) := box29424_15_gram14_run64Rows.map Grid.ofRows
private theorem box29424_15_gram14_run64_eq : (box29424_15_gram14_run32.bind (run row29424Orientation.signs 32 0xa45254815281a2615261a651a670a47065b995b796b5b79585a4a0846574617475a3b7639543973265b196815481a361a05195216321532197809480a670a470a3407340714085a7b397a087)) = box29424_15_gram14_run64 := by decide +kernel

private def box29424_15_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram14_run64.bind (run row29424Orientation.signs 6 0xa45254815281a2615261a651))).map Grid.toRows)
private def box29424_15_gram14_run96 : Option (Grid 12) := box29424_15_gram14_run96Rows.map Grid.ofRows
private theorem box29424_15_gram14_run96_eq : (box29424_15_gram14_run64.bind (run row29424Orientation.signs 6 0xa45254815281a2615261a651)) = box29424_15_gram14_run96 := by decide +kernel

private theorem box29424_15_gram14_run : box29424_15_gram13_left.bind (run row29424Orientation.signs 102 0xa45254815281a2615261a651a670a47065b995b796b5b79585a4a0846574617475a3b7639543973265b196815481a361a05195216321532197809480a670a470a3407340714085a7b397a087a186b1a5a6846174507475a352a3ba73b763904370828142804291329281a371a0517541862194216321602197809480a470a37073408140714081203210b397a687a287a087a18650a4a684a084a6746174b76390438672847287427642814270426042913292819421b321632197809480a470734081407140214084208120) = box29424_15_gram14_run96 :=
  run_from_eq row29424Orientation.signs 32 70 0xa45254815281a2615261a651a670a47065b995b796b5b79585a4a0846574617475a3b7639543973265b196815481a361a05195216321532197809480a670a470a3407340714085a7b397a087a186b1a5a6846174507475a352a3ba73b763904370828142804291329281a371a0517541862194216321602197809480a470a37073408140714081203210b397a687a287a087a18650a4a684a084a6746174b76390438672847287427642814270426042913292819421b321632197809480a470734081407140214084208120 box29424_15_gram14_run0_eq (run_from_eq row29424Orientation.signs 32 38 0xa45254815281a2615261a651a670a47065b995b796b5b79585a4a0846574617475a3b7639543973265b196815481a361a05195216321532197809480a670a470a3407340714085a7b397a087a186b1a5a6846174507475a352a3ba73b763904370828142804291329281a371a0517541862194216321602197809480a470a37073408140714081203210b397 box29424_15_gram14_run32_eq (run_from_eq row29424Orientation.signs 32 6 0xa45254815281a2615261a651a670a47065b995b796b5b79585a4a0846574617475a3b7639543973265b196815481a361a05195216321532197809480a670a470a3407340714085a7b397a087 box29424_15_gram14_run64_eq (box29424_15_gram14_run96_eq)))

def box29424_15_gram14 : Tree 12 := .close 102 0xa45254815281a2615261a651a670a47065b995b796b5b79585a4a0846574617475a3b7639543973265b196815481a361a05195216321532197809480a670a470a3407340714085a7b397a087a186b1a5a6846174507475a352a3ba73b763904370828142804291329281a371a0517541862194216321602197809480a470a37073408140714081203210b397a687a287a087a18650a4a684a084a6746174b76390438672847287427642814270426042913292819421b321632197809480a470734081407140214084208120
private theorem box29424_15_gram14_checked : box29424_15_gram14.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram14_run (by decide +kernel)

private def box29424_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram13_right.bind (run row29424Orientation.signs 2 0x31203240))).map Grid.toRows)
private def box29424_15_gram15_run0 : Option (Grid 12) := box29424_15_gram15_run0Rows.map Grid.ofRows
private theorem box29424_15_gram15_run0_eq : (box29424_15_gram13_right.bind (run row29424Orientation.signs 2 0x31203240)) = box29424_15_gram15_run0 := by decide +kernel

private theorem box29424_15_gram15_run : box29424_15_gram13_right.bind (run row29424Orientation.signs 2 0x31203240) = box29424_15_gram15_run0 :=
  box29424_15_gram15_run0_eq

def box29424_15_gram15 : Tree 12 := .close 2 0x31203240
private theorem box29424_15_gram15_checked : box29424_15_gram15.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram15_run (by decide +kernel)

def box29424_15_gram13 : Tree 12 := .split 112 0xa05150418621542152a3904370829281a3719421a321a287a187a087b165617487329132928152619480a3707340814071402130832081203210a087904370828472764287329132a361a051a34152314231942184216321734042302130832081203210a1876584a6746174928370827642873291329281a4715061a470834073408140714042302130832081203210a187a087a186a682a0827082a67284727642604287327140843042302130832081203210a28761747082873254718740734081407140213083203210b762706260213240214021306082328083408420 2 4 (-93457455146521) box29424_15_gram14 box29424_15_gram15
private theorem box29424_15_gram13_checked : box29424_15_gram13.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram13_run box29424_15_gram13_left_eq box29424_15_gram13_right_eq box29424_15_gram14_checked box29424_15_gram15_checked

private def box29424_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram12_right.bind (run row29424Orientation.signs 27 0xa682a382a082a28787327340832032107082b76287325461213083203210617487407340714021303210324021402130328083408420))).map Grid.toRows)
private def box29424_15_gram16_run0 : Option (Grid 12) := box29424_15_gram16_run0Rows.map Grid.ofRows
private theorem box29424_15_gram16_run0_eq : (box29424_15_gram12_right.bind (run row29424Orientation.signs 27 0xa682a382a082a28787327340832032107082b76287325461213083203210617487407340714021303210324021402130328083408420)) = box29424_15_gram16_run0 := by decide +kernel

private theorem box29424_15_gram16_run : box29424_15_gram12_right.bind (run row29424Orientation.signs 27 0xa682a382a082a28787327340832032107082b76287325461213083203210617487407340714021303210324021402130328083408420) = box29424_15_gram16_run0 :=
  box29424_15_gram16_run0_eq

private def box29424_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram16_run0 0 0 2 4 (-93457455146521) false).map Grid.toRows)
private def box29424_15_gram16_left : Option (Grid 12) := box29424_15_gram16_leftRows.map Grid.ofRows
private theorem box29424_15_gram16_left_eq : splitChild? row29424Orientation.signs box29424_15_gram16_run0 0 0 2 4 (-93457455146521) false = box29424_15_gram16_left := by decide +kernel

private def box29424_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram16_run0 0 0 2 4 (-93457455146521) true).map Grid.toRows)
private def box29424_15_gram16_right : Option (Grid 12) := box29424_15_gram16_rightRows.map Grid.ofRows
private theorem box29424_15_gram16_right_eq : splitChild? row29424Orientation.signs box29424_15_gram16_run0 0 0 2 4 (-93457455146521) true = box29424_15_gram16_right := by decide +kernel

private def box29424_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram16_left.bind (run row29424Orientation.signs 27 0xa673b763904394215421b32163216174913292815261a37073408140714081203210a087b16586728472874276427042523121408420))).map Grid.toRows)
private def box29424_15_gram17_run0 : Option (Grid 12) := box29424_15_gram17_run0Rows.map Grid.ofRows
private theorem box29424_15_gram17_run0_eq : (box29424_15_gram16_left.bind (run row29424Orientation.signs 27 0xa673b763904394215421b32163216174913292815261a37073408140714081203210a087b16586728472874276427042523121408420)) = box29424_15_gram17_run0 := by decide +kernel

private theorem box29424_15_gram17_run : box29424_15_gram16_left.bind (run row29424Orientation.signs 27 0xa673b763904394215421b32163216174913292815261a37073408140714081203210a087b16586728472874276427042523121408420) = box29424_15_gram17_run0 :=
  box29424_15_gram17_run0_eq

private def box29424_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram17_run0 0 0 0 8 (124080839101785) false).map Grid.toRows)
private def box29424_15_gram17_left : Option (Grid 12) := box29424_15_gram17_leftRows.map Grid.ofRows
private theorem box29424_15_gram17_left_eq : splitChild? row29424Orientation.signs box29424_15_gram17_run0 0 0 0 8 (124080839101785) false = box29424_15_gram17_left := by decide +kernel

private def box29424_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram17_run0 0 0 0 8 (124080839101785) true).map Grid.toRows)
private def box29424_15_gram17_right : Option (Grid 12) := box29424_15_gram17_rightRows.map Grid.ofRows
private theorem box29424_15_gram17_right_eq : splitChild? row29424Orientation.signs box29424_15_gram17_run0 0 0 0 8 (124080839101785) true = box29424_15_gram17_right := by decide +kernel

private def box29424_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram17_left.bind (run row29424Orientation.signs 32 0x109391b2b1929082b152913292b1b29192815281b261526165b995b691b6b18585a4954365b1b891968165815481b861a4708540b1a585a4a084ba735073b7635471a05196219480a470a09885a7b397a18650a4617475a3a673b763904391329281a371754194219780a470a37073407140a098b397a087a386a18690437082874291329281862197809480814084208120))).map Grid.toRows)
private def box29424_15_gram18_run0 : Option (Grid 12) := box29424_15_gram18_run0Rows.map Grid.ofRows
private theorem box29424_15_gram18_run0_eq : (box29424_15_gram17_left.bind (run row29424Orientation.signs 32 0x109391b2b1929082b152913292b1b29192815281b261526165b995b691b6b18585a4954365b1b891968165815481b861a4708540b1a585a4a084ba735073b7635471a05196219480a470a09885a7b397a18650a4617475a3a673b763904391329281a371754194219780a470a37073407140a098b397a087a386a18690437082874291329281862197809480814084208120)) = box29424_15_gram18_run0 := by decide +kernel

private def box29424_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram18_run0.bind (run row29424Orientation.signs 32 0x109391b2b1929082b152913292b1b29192815281b261526165b995b691b6b18585a4954365b1b891968165815481b861a4708540b1a585a4a084ba735073b7635471a05196219480a470a09885a7b397a186))).map Grid.toRows)
private def box29424_15_gram18_run32 : Option (Grid 12) := box29424_15_gram18_run32Rows.map Grid.ofRows
private theorem box29424_15_gram18_run32_eq : (box29424_15_gram18_run0.bind (run row29424Orientation.signs 32 0x109391b2b1929082b152913292b1b29192815281b261526165b995b691b6b18585a4954365b1b891968165815481b861a4708540b1a585a4a084ba735073b7635471a05196219480a470a09885a7b397a186)) = box29424_15_gram18_run32 := by decide +kernel

private def box29424_15_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram18_run32.bind (run row29424Orientation.signs 9 0x109391b2b1929082b152913292b1b2919281))).map Grid.toRows)
private def box29424_15_gram18_run64 : Option (Grid 12) := box29424_15_gram18_run64Rows.map Grid.ofRows
private theorem box29424_15_gram18_run64_eq : (box29424_15_gram18_run32.bind (run row29424Orientation.signs 9 0x109391b2b1929082b152913292b1b2919281)) = box29424_15_gram18_run64 := by decide +kernel

private theorem box29424_15_gram18_run : box29424_15_gram17_left.bind (run row29424Orientation.signs 73 0x109391b2b1929082b152913292b1b29192815281b261526165b995b691b6b18585a4954365b1b891968165815481b861a4708540b1a585a4a084ba735073b7635471a05196219480a470a09885a7b397a18650a4617475a3a673b763904391329281a371754194219780a470a37073407140a098b397a087a386a18690437082874291329281862197809480814084208120) = box29424_15_gram18_run64 :=
  run_from_eq row29424Orientation.signs 32 41 0x109391b2b1929082b152913292b1b29192815281b261526165b995b691b6b18585a4954365b1b891968165815481b861a4708540b1a585a4a084ba735073b7635471a05196219480a470a09885a7b397a18650a4617475a3a673b763904391329281a371754194219780a470a37073407140a098b397a087a386a18690437082874291329281862197809480814084208120 box29424_15_gram18_run0_eq (run_from_eq row29424Orientation.signs 32 9 0x109391b2b1929082b152913292b1b29192815281b261526165b995b691b6b18585a4954365b1b891968165815481b861a4708540b1a585a4a084ba735073b7635471a05196219480a470a09885a7b397a186 box29424_15_gram18_run32_eq (box29424_15_gram18_run64_eq))

def box29424_15_gram18 : Tree 12 := .close 73 0x109391b2b1929082b152913292b1b29192815281b261526165b995b691b6b18585a4954365b1b891968165815481b861a4708540b1a585a4a084ba735073b7635471a05196219480a470a09885a7b397a18650a4617475a3a673b763904391329281a371754194219780a470a37073407140a098b397a087a386a18690437082874291329281862197809480814084208120
private theorem box29424_15_gram18_checked : box29424_15_gram18.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram18_run (by decide +kernel)

private def box29424_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram17_right.bind (run row29424Orientation.signs 27 0xb397b763a470b397b7639780a098b39752a4b7639043b396a284a084962194219780a4709043913292819421a0989132928181408420))).map Grid.toRows)
private def box29424_15_gram19_run0 : Option (Grid 12) := box29424_15_gram19_run0Rows.map Grid.ofRows
private theorem box29424_15_gram19_run0_eq : (box29424_15_gram17_right.bind (run row29424Orientation.signs 27 0xb397b763a470b397b7639780a098b39752a4b7639043b396a284a084962194219780a4709043913292819421a0989132928181408420)) = box29424_15_gram19_run0 := by decide +kernel

private theorem box29424_15_gram19_run : box29424_15_gram17_right.bind (run row29424Orientation.signs 27 0xb397b763a470b397b7639780a098b39752a4b7639043b396a284a084962194219780a4709043913292819421a0989132928181408420) = box29424_15_gram19_run0 :=
  box29424_15_gram19_run0_eq

private def box29424_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram19_run0 0 0 2 4 (-98110555186945) false).map Grid.toRows)
private def box29424_15_gram19_left : Option (Grid 12) := box29424_15_gram19_leftRows.map Grid.ofRows
private theorem box29424_15_gram19_left_eq : splitChild? row29424Orientation.signs box29424_15_gram19_run0 0 0 2 4 (-98110555186945) false = box29424_15_gram19_left := by decide +kernel

private def box29424_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_15_gram19_run0 0 0 2 4 (-98110555186945) true).map Grid.toRows)
private def box29424_15_gram19_right : Option (Grid 12) := box29424_15_gram19_rightRows.map Grid.ofRows
private theorem box29424_15_gram19_right_eq : splitChild? row29424Orientation.signs box29424_15_gram19_run0 0 0 2 4 (-98110555186945) true = box29424_15_gram19_right := by decide +kernel

private def box29424_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram19_left.bind (run row29424Orientation.signs 30 0x916296b1923191b6b1a56174ba73b7639681a3716321a37073407140b397a087a1866174b76386728742764270429132928163213240814021408420))).map Grid.toRows)
private def box29424_15_gram20_run0 : Option (Grid 12) := box29424_15_gram20_run0Rows.map Grid.ofRows
private theorem box29424_15_gram20_run0_eq : (box29424_15_gram19_left.bind (run row29424Orientation.signs 30 0x916296b1923191b6b1a56174ba73b7639681a3716321a37073407140b397a087a1866174b76386728742764270429132928163213240814021408420)) = box29424_15_gram20_run0 := by decide +kernel

private theorem box29424_15_gram20_run : box29424_15_gram19_left.bind (run row29424Orientation.signs 30 0x916296b1923191b6b1a56174ba73b7639681a3716321a37073407140b397a087a1866174b76386728742764270429132928163213240814021408420) = box29424_15_gram20_run0 :=
  box29424_15_gram20_run0_eq

def box29424_15_gram20 : Tree 12 := .close 30 0x916296b1923191b6b1a56174ba73b7639681a3716321a37073407140b397a087a1866174b76386728742764270429132928163213240814021408420
private theorem box29424_15_gram20_checked : box29424_15_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box29424_15_gram20_run (by decide +kernel)

private def box29424_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram19_right.bind (run row29424Orientation.signs 32 0xb162b152b29192815281b261526165b995b7b1a585a4617475a3ba73b7639543973291328521942154216321a470a3707340714081203210b396a18652a4a284a0847642704296819281523196218621542163213240814021408420))).map Grid.toRows)
private def box29424_15_gram21_run0 : Option (Grid 12) := box29424_15_gram21_run0Rows.map Grid.ofRows
private theorem box29424_15_gram21_run0_eq : (box29424_15_gram19_right.bind (run row29424Orientation.signs 32 0xb162b152b29192815281b261526165b995b7b1a585a4617475a3ba73b7639543973291328521942154216321a470a3707340714081203210b396a18652a4a284a0847642704296819281523196218621542163213240814021408420)) = box29424_15_gram21_run0 := by decide +kernel

private def box29424_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram21_run0.bind (run row29424Orientation.signs 14 0xb162b152b29192815281b261526165b995b7b1a585a4617475a3ba73))).map Grid.toRows)
private def box29424_15_gram21_run32 : Option (Grid 12) := box29424_15_gram21_run32Rows.map Grid.ofRows
private theorem box29424_15_gram21_run32_eq : (box29424_15_gram21_run0.bind (run row29424Orientation.signs 14 0xb162b152b29192815281b261526165b995b7b1a585a4617475a3ba73)) = box29424_15_gram21_run32 := by decide +kernel

private theorem box29424_15_gram21_run : box29424_15_gram19_right.bind (run row29424Orientation.signs 46 0xb162b152b29192815281b261526165b995b7b1a585a4617475a3ba73b7639543973291328521942154216321a470a3707340714081203210b396a18652a4a284a0847642704296819281523196218621542163213240814021408420) = box29424_15_gram21_run32 :=
  run_from_eq row29424Orientation.signs 32 14 0xb162b152b29192815281b261526165b995b7b1a585a4617475a3ba73b7639543973291328521942154216321a470a3707340714081203210b396a18652a4a284a0847642704296819281523196218621542163213240814021408420 box29424_15_gram21_run0_eq (box29424_15_gram21_run32_eq)

def box29424_15_gram21 : Tree 12 := .close 46 0xb162b152b29192815281b261526165b995b7b1a585a4617475a3ba73b7639543973291328521942154216321a470a3707340714081203210b396a18652a4a284a0847642704296819281523196218621542163213240814021408420
private theorem box29424_15_gram21_checked : box29424_15_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram21_run (by decide +kernel)

def box29424_15_gram19 : Tree 12 := .split 27 0xb397b763a470b397b7639780a098b39752a4b7639043b396a284a084962194219780a4709043913292819421a0989132928181408420 2 4 (-98110555186945) box29424_15_gram20 box29424_15_gram21
private theorem box29424_15_gram19_checked : box29424_15_gram19.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram19_run box29424_15_gram19_left_eq box29424_15_gram19_right_eq box29424_15_gram20_checked box29424_15_gram21_checked

def box29424_15_gram17 : Tree 12 := .split 27 0xa673b763904394215421b32163216174913292815261a37073408140714081203210a087b16586728472874276427042523121408420 0 8 (124080839101785) box29424_15_gram18 box29424_15_gram19
private theorem box29424_15_gram17_checked : box29424_15_gram17.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram17_run box29424_15_gram17_left_eq box29424_15_gram17_right_eq box29424_15_gram18_checked box29424_15_gram19_checked

private def box29424_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram16_right.bind (run row29424Orientation.signs 2 0x31203240))).map Grid.toRows)
private def box29424_15_gram22_run0 : Option (Grid 12) := box29424_15_gram22_run0Rows.map Grid.ofRows
private theorem box29424_15_gram22_run0_eq : (box29424_15_gram16_right.bind (run row29424Orientation.signs 2 0x31203240)) = box29424_15_gram22_run0 := by decide +kernel

private theorem box29424_15_gram22_run : box29424_15_gram16_right.bind (run row29424Orientation.signs 2 0x31203240) = box29424_15_gram22_run0 :=
  box29424_15_gram22_run0_eq

def box29424_15_gram22 : Tree 12 := .close 2 0x31203240
private theorem box29424_15_gram22_checked : box29424_15_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram22_run (by decide +kernel)

def box29424_15_gram16 : Tree 12 := .split 27 0xa682a382a082a28787327340832032107082b76287325461213083203210617487407340714021303210324021402130328083408420 2 4 (-93457455146521) box29424_15_gram17 box29424_15_gram22
private theorem box29424_15_gram16_checked : box29424_15_gram16.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram16_run box29424_15_gram16_left_eq box29424_15_gram16_right_eq box29424_15_gram17_checked box29424_15_gram22_checked

def box29424_15_gram12 : Tree 12 := .split 0 0x0 0 8 (114947728173138) box29424_15_gram13 box29424_15_gram16
private theorem box29424_15_gram12_checked : box29424_15_gram12.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram12_run box29424_15_gram12_left_eq box29424_15_gram12_right_eq box29424_15_gram13_checked box29424_15_gram16_checked

private def box29424_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_15_gram11_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_15_gram23_run0 : Option (Grid 12) := box29424_15_gram23_run0Rows.map Grid.ofRows
private theorem box29424_15_gram23_run0_eq : (box29424_15_gram11_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_15_gram23_run0 := by decide +kernel

private theorem box29424_15_gram23_run : box29424_15_gram11_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_15_gram23_run0 :=
  box29424_15_gram23_run0_eq

def box29424_15_gram23 : Tree 12 := .close 1 0x7642
private theorem box29424_15_gram23_checked : box29424_15_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box29424_15_gram23_run (by decide +kernel)

def box29424_15_gram11 : Tree 12 := .split 2 0x83708760 2 4 (-66320013590486) box29424_15_gram12 box29424_15_gram23
private theorem box29424_15_gram11_checked : box29424_15_gram11.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram11_run box29424_15_gram11_left_eq box29424_15_gram11_right_eq box29424_15_gram12_checked box29424_15_gram23_checked

def box29424_15_gram9 : Tree 12 := .split 6 0x806270626031734084627642 0 8 (96681506315844) box29424_15_gram10 box29424_15_gram11
private theorem box29424_15_gram9_checked : box29424_15_gram9.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box29424_15_gram9_run box29424_15_gram9_left_eq box29424_15_gram9_right_eq box29424_15_gram10_checked box29424_15_gram11_checked

def box29424_15_gram1 : Tree 12 := .split 3 0x764060828720 2 4 (-102763655227369) box29424_15_gram2 box29424_15_gram9
theorem box29424_15_gram1_checked : box29424_15_gram1.checkToFrom row29424Orientation.signs (fun _ => false) box29424_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box29424_15_gram1_run box29424_15_gram1_left_eq box29424_15_gram1_right_eq box29424_15_gram2_checked box29424_15_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
