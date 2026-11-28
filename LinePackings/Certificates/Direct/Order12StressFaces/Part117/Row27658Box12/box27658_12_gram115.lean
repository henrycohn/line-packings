module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

/-! # Gram checks for row 27658 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram114_left.bind (run row27658Orientation.signs 6 0x321042512130b39732707310))).map Grid.toRows)
private def box27658_12_gram115_run0 : Option (Grid 12) := box27658_12_gram115_run0Rows.map Grid.ofRows
private theorem box27658_12_gram115_run0_eq : (box27658_12_gram114_left.bind (run row27658Orientation.signs 6 0x321042512130b39732707310)) = box27658_12_gram115_run0 := by decide +kernel

private theorem box27658_12_gram115_run : box27658_12_gram114_left.bind (run row27658Orientation.signs 6 0x321042512130b39732707310) = box27658_12_gram115_run0 :=
  box27658_12_gram115_run0_eq

private def box27658_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram115_run0 0 0 1 7 (-81929460027095) false).map Grid.toRows)
private def box27658_12_gram115_left : Option (Grid 12) := box27658_12_gram115_leftRows.map Grid.ofRows
private theorem box27658_12_gram115_left_eq : splitChild? row27658Orientation.signs box27658_12_gram115_run0 0 0 1 7 (-81929460027095) false = box27658_12_gram115_left := by decide +kernel

private def box27658_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram115_run0 0 0 1 7 (-81929460027095) true).map Grid.toRows)
private def box27658_12_gram115_right : Option (Grid 12) := box27658_12_gram115_rightRows.map Grid.ofRows
private theorem box27658_12_gram115_right_eq : splitChild? row27658Orientation.signs box27658_12_gram115_run0 0 0 1 7 (-81929460027095) true = box27658_12_gram115_right := by decide +kernel

private def box27658_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram115_left.bind (run row27658Orientation.signs 3 0x507454714071))).map Grid.toRows)
private def box27658_12_gram116_run0 : Option (Grid 12) := box27658_12_gram116_run0Rows.map Grid.ofRows
private theorem box27658_12_gram116_run0_eq : (box27658_12_gram115_left.bind (run row27658Orientation.signs 3 0x507454714071)) = box27658_12_gram116_run0 := by decide +kernel

private theorem box27658_12_gram116_run : box27658_12_gram115_left.bind (run row27658Orientation.signs 3 0x507454714071) = box27658_12_gram116_run0 :=
  box27658_12_gram116_run0_eq

private def box27658_12_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram116_run0 0 0 0 7 (81044925914454) false).map Grid.toRows)
private def box27658_12_gram116_left : Option (Grid 12) := box27658_12_gram116_leftRows.map Grid.ofRows
private theorem box27658_12_gram116_left_eq : splitChild? row27658Orientation.signs box27658_12_gram116_run0 0 0 0 7 (81044925914454) false = box27658_12_gram116_left := by decide +kernel

private def box27658_12_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram116_run0 0 0 0 7 (81044925914454) true).map Grid.toRows)
private def box27658_12_gram116_right : Option (Grid 12) := box27658_12_gram116_rightRows.map Grid.ofRows
private theorem box27658_12_gram116_right_eq : splitChild? row27658Orientation.signs box27658_12_gram116_run0 0 0 0 7 (81044925914454) true = box27658_12_gram116_right := by decide +kernel

private def box27658_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram116_left.bind (run row27658Orientation.signs 32 0x65bab296b1848273b621b521847073203210b296b184807392538132b2815271b621847095402130732053103210b284b1848273807381326132b28150218470b170213073203210b08482738073427140515021213073203210b283b083807382715071327021707310))).map Grid.toRows)
private def box27658_12_gram117_run0 : Option (Grid 12) := box27658_12_gram117_run0Rows.map Grid.ofRows
private theorem box27658_12_gram117_run0_eq : (box27658_12_gram116_left.bind (run row27658Orientation.signs 32 0x65bab296b1848273b621b521847073203210b296b184807392538132b2815271b621847095402130732053103210b284b1848273807381326132b28150218470b170213073203210b08482738073427140515021213073203210b283b083807382715071327021707310)) = box27658_12_gram117_run0 := by decide +kernel

private def box27658_12_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram117_run0.bind (run row27658Orientation.signs 21 0x65bab296b1848273b621b521847073203210b296b184807392538132b2815271b6218470954021307320))).map Grid.toRows)
private def box27658_12_gram117_run32 : Option (Grid 12) := box27658_12_gram117_run32Rows.map Grid.ofRows
private theorem box27658_12_gram117_run32_eq : (box27658_12_gram117_run0.bind (run row27658Orientation.signs 21 0x65bab296b1848273b621b521847073203210b296b184807392538132b2815271b6218470954021307320)) = box27658_12_gram117_run32 := by decide +kernel

private theorem box27658_12_gram117_run : box27658_12_gram116_left.bind (run row27658Orientation.signs 53 0x65bab296b1848273b621b521847073203210b296b184807392538132b2815271b621847095402130732053103210b284b1848273807381326132b28150218470b170213073203210b08482738073427140515021213073203210b283b083807382715071327021707310) = box27658_12_gram117_run32 :=
  run_from_eq row27658Orientation.signs 32 21 0x65bab296b1848273b621b521847073203210b296b184807392538132b2815271b621847095402130732053103210b284b1848273807381326132b28150218470b170213073203210b08482738073427140515021213073203210b283b083807382715071327021707310 box27658_12_gram117_run0_eq (box27658_12_gram117_run32_eq)

private def box27658_12_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram117_run32 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27658_12_gram117_left : Option (Grid 12) := box27658_12_gram117_leftRows.map Grid.ofRows
private theorem box27658_12_gram117_left_eq : splitChild? row27658Orientation.signs box27658_12_gram117_run32 0 0 1 7 (-87463589881359) false = box27658_12_gram117_left := by decide +kernel

private def box27658_12_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram117_run32 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27658_12_gram117_right : Option (Grid 12) := box27658_12_gram117_rightRows.map Grid.ofRows
private theorem box27658_12_gram117_right_eq : splitChild? row27658Orientation.signs box27658_12_gram117_run32 0 0 1 7 (-87463589881359) true = box27658_12_gram117_right := by decide +kernel

private def box27658_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram117_left.bind (run row27658Orientation.signs 32 0xb1a2b182813282b1b281a251b187b296a2659265a1659253a1b2b1a26152813282b1b281b721954065bab296b18492539053b1a2b28184714051b52195405310b296a265a165b18492536152813284715471827152715071))).map Grid.toRows)
private def box27658_12_gram118_run0 : Option (Grid 12) := box27658_12_gram118_run0Rows.map Grid.ofRows
private theorem box27658_12_gram118_run0_eq : (box27658_12_gram117_left.bind (run row27658Orientation.signs 32 0xb1a2b182813282b1b281a251b187b296a2659265a1659253a1b2b1a26152813282b1b281b721954065bab296b18492539053b1a2b28184714051b52195405310b296a265a165b18492536152813284715471827152715071)) = box27658_12_gram118_run0 := by decide +kernel

private def box27658_12_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram118_run0.bind (run row27658Orientation.signs 12 0xb1a2b182813282b1b281a251b187b296a2659265a1659253))).map Grid.toRows)
private def box27658_12_gram118_run32 : Option (Grid 12) := box27658_12_gram118_run32Rows.map Grid.ofRows
private theorem box27658_12_gram118_run32_eq : (box27658_12_gram118_run0.bind (run row27658Orientation.signs 12 0xb1a2b182813282b1b281a251b187b296a2659265a1659253)) = box27658_12_gram118_run32 := by decide +kernel

private theorem box27658_12_gram118_run : box27658_12_gram117_left.bind (run row27658Orientation.signs 44 0xb1a2b182813282b1b281a251b187b296a2659265a1659253a1b2b1a26152813282b1b281b721954065bab296b18492539053b1a2b28184714051b52195405310b296a265a165b18492536152813284715471827152715071) = box27658_12_gram118_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0xb1a2b182813282b1b281a251b187b296a2659265a1659253a1b2b1a26152813282b1b281b721954065bab296b18492539053b1a2b28184714051b52195405310b296a265a165b18492536152813284715471827152715071 box27658_12_gram118_run0_eq (box27658_12_gram118_run32_eq)

def box27658_12_gram118 : Tree 12 := .close 44 0xb1a2b182813282b1b281a251b187b296a2659265a1659253a1b2b1a26152813282b1b281b721954065bab296b18492539053b1a2b28184714051b52195405310b296a265a165b18492536152813284715471827152715071
private theorem box27658_12_gram118_checked : box27658_12_gram118.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram117_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram118_run (by decide +kernel)

private def box27658_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram117_right.bind (run row27658Orientation.signs 18 0x70317130732032b8b397b387b296827392539543b781547143715271b721437032707310))).map Grid.toRows)
private def box27658_12_gram119_run0 : Option (Grid 12) := box27658_12_gram119_run0Rows.map Grid.ofRows
private theorem box27658_12_gram119_run0_eq : (box27658_12_gram117_right.bind (run row27658Orientation.signs 18 0x70317130732032b8b397b387b296827392539543b781547143715271b721437032707310)) = box27658_12_gram119_run0 := by decide +kernel

private theorem box27658_12_gram119_run : box27658_12_gram117_right.bind (run row27658Orientation.signs 18 0x70317130732032b8b397b387b296827392539543b781547143715271b721437032707310) = box27658_12_gram119_run0 :=
  box27658_12_gram119_run0_eq

def box27658_12_gram119 : Tree 12 := .close 18 0x70317130732032b8b397b387b296827392539543b781547143715271b721437032707310
private theorem box27658_12_gram119_checked : box27658_12_gram119.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram117_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram119_run (by decide +kernel)

def box27658_12_gram117 : Tree 12 := .split 53 0x65bab296b1848273b621b521847073203210b296b184807392538132b2815271b621847095402130732053103210b284b1848273807381326132b28150218470b170213073203210b08482738073427140515021213073203210b283b083807382715071327021707310 1 7 (-87463589881359) box27658_12_gram118 box27658_12_gram119
private theorem box27658_12_gram117_checked : box27658_12_gram117.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram116_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram117_run box27658_12_gram117_left_eq box27658_12_gram117_right_eq box27658_12_gram118_checked box27658_12_gram119_checked

private def box27658_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram116_right.bind (run row27658Orientation.signs 8 0xb290b084b08380738072827132707310))).map Grid.toRows)
private def box27658_12_gram120_run0 : Option (Grid 12) := box27658_12_gram120_run0Rows.map Grid.ofRows
private theorem box27658_12_gram120_run0_eq : (box27658_12_gram116_right.bind (run row27658Orientation.signs 8 0xb290b084b08380738072827132707310)) = box27658_12_gram120_run0 := by decide +kernel

private theorem box27658_12_gram120_run : box27658_12_gram116_right.bind (run row27658Orientation.signs 8 0xb290b084b08380738072827132707310) = box27658_12_gram120_run0 :=
  box27658_12_gram120_run0_eq

private def box27658_12_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram120_run0 0 0 1 7 (-87463589881359) false).map Grid.toRows)
private def box27658_12_gram120_left : Option (Grid 12) := box27658_12_gram120_leftRows.map Grid.ofRows
private theorem box27658_12_gram120_left_eq : splitChild? row27658Orientation.signs box27658_12_gram120_run0 0 0 1 7 (-87463589881359) false = box27658_12_gram120_left := by decide +kernel

private def box27658_12_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram120_run0 0 0 1 7 (-87463589881359) true).map Grid.toRows)
private def box27658_12_gram120_right : Option (Grid 12) := box27658_12_gram120_rightRows.map Grid.ofRows
private theorem box27658_12_gram120_right_eq : splitChild? row27658Orientation.signs box27658_12_gram120_run0 0 0 1 7 (-87463589881359) true = box27658_12_gram120_right := by decide +kernel

private def box27658_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram120_left.bind (run row27658Orientation.signs 21 0xb2969253954053103210b284b08480736132b28184715471827152714271807150714071b17021707310))).map Grid.toRows)
private def box27658_12_gram121_run0 : Option (Grid 12) := box27658_12_gram121_run0Rows.map Grid.ofRows
private theorem box27658_12_gram121_run0_eq : (box27658_12_gram120_left.bind (run row27658Orientation.signs 21 0xb2969253954053103210b284b08480736132b28184715471827152714271807150714071b17021707310)) = box27658_12_gram121_run0 := by decide +kernel

private theorem box27658_12_gram121_run : box27658_12_gram120_left.bind (run row27658Orientation.signs 21 0xb2969253954053103210b284b08480736132b28184715471827152714271807150714071b17021707310) = box27658_12_gram121_run0 :=
  box27658_12_gram121_run0_eq

private def box27658_12_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram121_run0 0 0 0 7 (86490602357453) false).map Grid.toRows)
private def box27658_12_gram121_left : Option (Grid 12) := box27658_12_gram121_leftRows.map Grid.ofRows
private theorem box27658_12_gram121_left_eq : splitChild? row27658Orientation.signs box27658_12_gram121_run0 0 0 0 7 (86490602357453) false = box27658_12_gram121_left := by decide +kernel

private def box27658_12_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram121_run0 0 0 0 7 (86490602357453) true).map Grid.toRows)
private def box27658_12_gram121_right : Option (Grid 12) := box27658_12_gram121_rightRows.map Grid.ofRows
private theorem box27658_12_gram121_right_eq : splitChild? row27658Orientation.signs box27658_12_gram121_run0 0 0 0 7 (86490602357453) true = box27658_12_gram121_right := by decide +kernel

private def box27658_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram121_left.bind (run row27658Orientation.signs 31 0x21baa265a165b1826152b28165bab296b18492538132b621532184708270b5409540b284b184b08482738073613252714271407184703270b17021707310))).map Grid.toRows)
private def box27658_12_gram122_run0 : Option (Grid 12) := box27658_12_gram122_run0Rows.map Grid.ofRows
private theorem box27658_12_gram122_run0_eq : (box27658_12_gram121_left.bind (run row27658Orientation.signs 31 0x21baa265a165b1826152b28165bab296b18492538132b621532184708270b5409540b284b184b08482738073613252714271407184703270b17021707310)) = box27658_12_gram122_run0 := by decide +kernel

private theorem box27658_12_gram122_run : box27658_12_gram121_left.bind (run row27658Orientation.signs 31 0x21baa265a165b1826152b28165bab296b18492538132b621532184708270b5409540b284b184b08482738073613252714271407184703270b17021707310) = box27658_12_gram122_run0 :=
  box27658_12_gram122_run0_eq

def box27658_12_gram122 : Tree 12 := .close 31 0x21baa265a165b1826152b28165bab296b18492538132b621532184708270b5409540b284b184b08482738073613252714271407184703270b17021707310
private theorem box27658_12_gram122_checked : box27658_12_gram122.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram121_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram122_run (by decide +kernel)

private def box27658_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram121_right.bind (run row27658Orientation.signs 32 0xb1a2b18282b1b281b296a2659265a165b184819392536152987091709740954065ba9053b621532184708270b5409540b296b284b184b08481738073925390538132613252714271807150714071b6215321847082703270b17021707310))).map Grid.toRows)
private def box27658_12_gram123_run0 : Option (Grid 12) := box27658_12_gram123_run0Rows.map Grid.ofRows
private theorem box27658_12_gram123_run0_eq : (box27658_12_gram121_right.bind (run row27658Orientation.signs 32 0xb1a2b18282b1b281b296a2659265a165b184819392536152987091709740954065ba9053b621532184708270b5409540b296b284b184b08481738073925390538132613252714271807150714071b6215321847082703270b17021707310)) = box27658_12_gram123_run0 := by decide +kernel

private def box27658_12_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram123_run0.bind (run row27658Orientation.signs 15 0xb1a2b18282b1b281b296a2659265a165b184819392536152987091709740))).map Grid.toRows)
private def box27658_12_gram123_run32 : Option (Grid 12) := box27658_12_gram123_run32Rows.map Grid.ofRows
private theorem box27658_12_gram123_run32_eq : (box27658_12_gram123_run0.bind (run row27658Orientation.signs 15 0xb1a2b18282b1b281b296a2659265a165b184819392536152987091709740)) = box27658_12_gram123_run32 := by decide +kernel

private theorem box27658_12_gram123_run : box27658_12_gram121_right.bind (run row27658Orientation.signs 47 0xb1a2b18282b1b281b296a2659265a165b184819392536152987091709740954065ba9053b621532184708270b5409540b296b284b184b08481738073925390538132613252714271807150714071b6215321847082703270b17021707310) = box27658_12_gram123_run32 :=
  run_from_eq row27658Orientation.signs 32 15 0xb1a2b18282b1b281b296a2659265a165b184819392536152987091709740954065ba9053b621532184708270b5409540b296b284b184b08481738073925390538132613252714271807150714071b6215321847082703270b17021707310 box27658_12_gram123_run0_eq (box27658_12_gram123_run32_eq)

def box27658_12_gram123 : Tree 12 := .close 47 0xb1a2b18282b1b281b296a2659265a165b184819392536152987091709740954065ba9053b621532184708270b5409540b296b284b184b08481738073925390538132613252714271807150714071b6215321847082703270b17021707310
private theorem box27658_12_gram123_checked : box27658_12_gram123.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram121_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram123_run (by decide +kernel)

def box27658_12_gram121 : Tree 12 := .split 21 0xb2969253954053103210b284b08480736132b28184715471827152714271807150714071b17021707310 0 7 (86490602357453) box27658_12_gram122 box27658_12_gram123
private theorem box27658_12_gram121_checked : box27658_12_gram121.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram120_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram121_run box27658_12_gram121_left_eq box27658_12_gram121_right_eq box27658_12_gram122_checked box27658_12_gram123_checked

private def box27658_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram120_right.bind (run row27658Orientation.signs 29 0xb296b621b296b184819392536132b281987084708270b170917098409740954053103210b184b084807384715471527150714071327021707310))).map Grid.toRows)
private def box27658_12_gram124_run0 : Option (Grid 12) := box27658_12_gram124_run0Rows.map Grid.ofRows
private theorem box27658_12_gram124_run0_eq : (box27658_12_gram120_right.bind (run row27658Orientation.signs 29 0xb296b621b296b184819392536132b281987084708270b170917098409740954053103210b184b084807384715471527150714071327021707310)) = box27658_12_gram124_run0 := by decide +kernel

private theorem box27658_12_gram124_run : box27658_12_gram120_right.bind (run row27658Orientation.signs 29 0xb296b621b296b184819392536132b281987084708270b170917098409740954053103210b184b084807384715471527150714071327021707310) = box27658_12_gram124_run0 :=
  box27658_12_gram124_run0_eq

private def box27658_12_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram124_run0 0 0 0 7 (86490602357453) false).map Grid.toRows)
private def box27658_12_gram124_left : Option (Grid 12) := box27658_12_gram124_leftRows.map Grid.ofRows
private theorem box27658_12_gram124_left_eq : splitChild? row27658Orientation.signs box27658_12_gram124_run0 0 0 0 7 (86490602357453) false = box27658_12_gram124_left := by decide +kernel

private def box27658_12_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram124_run0 0 0 0 7 (86490602357453) true).map Grid.toRows)
private def box27658_12_gram124_right : Option (Grid 12) := box27658_12_gram124_rightRows.map Grid.ofRows
private theorem box27658_12_gram124_right_eq : splitChild? row27658Orientation.signs box27658_12_gram124_run0 0 0 0 7 (86490602357453) true = box27658_12_gram124_right := by decide +kernel

private def box27658_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram124_left.bind (run row27658Orientation.signs 19 0x84b2b281847082704270b296b18480739253813252714071b621532184708270327021707310))).map Grid.toRows)
private def box27658_12_gram125_run0 : Option (Grid 12) := box27658_12_gram125_run0Rows.map Grid.ofRows
private theorem box27658_12_gram125_run0_eq : (box27658_12_gram124_left.bind (run row27658Orientation.signs 19 0x84b2b281847082704270b296b18480739253813252714071b621532184708270327021707310)) = box27658_12_gram125_run0 := by decide +kernel

private theorem box27658_12_gram125_run : box27658_12_gram124_left.bind (run row27658Orientation.signs 19 0x84b2b281847082704270b296b18480739253813252714071b621532184708270327021707310) = box27658_12_gram125_run0 :=
  box27658_12_gram125_run0_eq

def box27658_12_gram125 : Tree 12 := .close 19 0x84b2b281847082704270b296b18480739253813252714071b621532184708270327021707310
private theorem box27658_12_gram125_checked : box27658_12_gram125.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram124_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram125_run (by decide +kernel)

private def box27658_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram124_right.bind (run row27658Orientation.signs 18 0x807484b2b482b281827042708130b29680739253527180714071b6215321327021707310))).map Grid.toRows)
private def box27658_12_gram126_run0 : Option (Grid 12) := box27658_12_gram126_run0Rows.map Grid.ofRows
private theorem box27658_12_gram126_run0_eq : (box27658_12_gram124_right.bind (run row27658Orientation.signs 18 0x807484b2b482b281827042708130b29680739253527180714071b6215321327021707310)) = box27658_12_gram126_run0 := by decide +kernel

private theorem box27658_12_gram126_run : box27658_12_gram124_right.bind (run row27658Orientation.signs 18 0x807484b2b482b281827042708130b29680739253527180714071b6215321327021707310) = box27658_12_gram126_run0 :=
  box27658_12_gram126_run0_eq

def box27658_12_gram126 : Tree 12 := .close 18 0x807484b2b482b281827042708130b29680739253527180714071b6215321327021707310
private theorem box27658_12_gram126_checked : box27658_12_gram126.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram124_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram126_run (by decide +kernel)

def box27658_12_gram124 : Tree 12 := .split 29 0xb296b621b296b184819392536132b281987084708270b170917098409740954053103210b184b084807384715471527150714071327021707310 0 7 (86490602357453) box27658_12_gram125 box27658_12_gram126
private theorem box27658_12_gram124_checked : box27658_12_gram124.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram120_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram124_run box27658_12_gram124_left_eq box27658_12_gram124_right_eq box27658_12_gram125_checked box27658_12_gram126_checked

def box27658_12_gram120 : Tree 12 := .split 8 0xb290b084b08380738072827132707310 1 7 (-87463589881359) box27658_12_gram121 box27658_12_gram124
private theorem box27658_12_gram120_checked : box27658_12_gram120.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram116_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram120_run box27658_12_gram120_left_eq box27658_12_gram120_right_eq box27658_12_gram121_checked box27658_12_gram124_checked

def box27658_12_gram116 : Tree 12 := .split 3 0x507454714071 0 7 (81044925914454) box27658_12_gram117 box27658_12_gram120
private theorem box27658_12_gram116_checked : box27658_12_gram116.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram115_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram116_run box27658_12_gram116_left_eq box27658_12_gram116_right_eq box27658_12_gram117_checked box27658_12_gram120_checked

private def box27658_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram115_right.bind (run row27658Orientation.signs 11 0x507132105074b283b083807382714071327021707310))).map Grid.toRows)
private def box27658_12_gram127_run0 : Option (Grid 12) := box27658_12_gram127_run0Rows.map Grid.ofRows
private theorem box27658_12_gram127_run0_eq : (box27658_12_gram115_right.bind (run row27658Orientation.signs 11 0x507132105074b283b083807382714071327021707310)) = box27658_12_gram127_run0 := by decide +kernel

private theorem box27658_12_gram127_run : box27658_12_gram115_right.bind (run row27658Orientation.signs 11 0x507132105074b283b083807382714071327021707310) = box27658_12_gram127_run0 :=
  box27658_12_gram127_run0_eq

private def box27658_12_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram127_run0 0 0 0 7 (81044925914454) false).map Grid.toRows)
private def box27658_12_gram127_left : Option (Grid 12) := box27658_12_gram127_leftRows.map Grid.ofRows
private theorem box27658_12_gram127_left_eq : splitChild? row27658Orientation.signs box27658_12_gram127_run0 0 0 0 7 (81044925914454) false = box27658_12_gram127_left := by decide +kernel

private def box27658_12_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram127_run0 0 0 0 7 (81044925914454) true).map Grid.toRows)
private def box27658_12_gram127_right : Option (Grid 12) := box27658_12_gram127_rightRows.map Grid.ofRows
private theorem box27658_12_gram127_right_eq : splitChild? row27658Orientation.signs box27658_12_gram127_run0 0 0 0 7 (81044925914454) true = box27658_12_gram127_right := by decide +kernel

private def box27658_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram127_left.bind (run row27658Orientation.signs 30 0x21b8b296b184b6839283987382738132b6818621b17021307320321086b9b397b084987382738073b643613243719870437032702170974073207310))).map Grid.toRows)
private def box27658_12_gram128_run0 : Option (Grid 12) := box27658_12_gram128_run0Rows.map Grid.ofRows
private theorem box27658_12_gram128_run0_eq : (box27658_12_gram127_left.bind (run row27658Orientation.signs 30 0x21b8b296b184b6839283987382738132b6818621b17021307320321086b9b397b084987382738073b643613243719870437032702170974073207310)) = box27658_12_gram128_run0 := by decide +kernel

private theorem box27658_12_gram128_run : box27658_12_gram127_left.bind (run row27658Orientation.signs 30 0x21b8b296b184b6839283987382738132b6818621b17021307320321086b9b397b084987382738073b643613243719870437032702170974073207310) = box27658_12_gram128_run0 :=
  box27658_12_gram128_run0_eq

def box27658_12_gram128 : Tree 12 := .close 30 0x21b8b296b184b6839283987382738132b6818621b17021307320321086b9b397b084987382738073b643613243719870437032702170974073207310
private theorem box27658_12_gram128_checked : box27658_12_gram128.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram127_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram128_run (by decide +kernel)

private def box27658_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram127_right.bind (run row27658Orientation.signs 23 0x813261325310321050218270b17021303210b0848073954021307320321021303210807140515021327021707310))).map Grid.toRows)
private def box27658_12_gram129_run0 : Option (Grid 12) := box27658_12_gram129_run0Rows.map Grid.ofRows
private theorem box27658_12_gram129_run0_eq : (box27658_12_gram127_right.bind (run row27658Orientation.signs 23 0x813261325310321050218270b17021303210b0848073954021307320321021303210807140515021327021707310)) = box27658_12_gram129_run0 := by decide +kernel

private theorem box27658_12_gram129_run : box27658_12_gram127_right.bind (run row27658Orientation.signs 23 0x813261325310321050218270b17021303210b0848073954021307320321021303210807140515021327021707310) = box27658_12_gram129_run0 :=
  box27658_12_gram129_run0_eq

private def box27658_12_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram129_run0 0 0 1 7 (-76395330172831) false).map Grid.toRows)
private def box27658_12_gram129_left : Option (Grid 12) := box27658_12_gram129_leftRows.map Grid.ofRows
private theorem box27658_12_gram129_left_eq : splitChild? row27658Orientation.signs box27658_12_gram129_run0 0 0 1 7 (-76395330172831) false = box27658_12_gram129_left := by decide +kernel

private def box27658_12_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram129_run0 0 0 1 7 (-76395330172831) true).map Grid.toRows)
private def box27658_12_gram129_right : Option (Grid 12) := box27658_12_gram129_rightRows.map Grid.ofRows
private theorem box27658_12_gram129_right_eq : splitChild? row27658Orientation.signs box27658_12_gram129_run0 0 0 1 7 (-76395330172831) true = box27658_12_gram129_right := by decide +kernel

private def box27658_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram129_left.bind (run row27658Orientation.signs 24 0xb296b18492538471b62195405310b296b284b184807392538132b28184715471827152714271807150714071b1707310))).map Grid.toRows)
private def box27658_12_gram130_run0 : Option (Grid 12) := box27658_12_gram130_run0Rows.map Grid.ofRows
private theorem box27658_12_gram130_run0_eq : (box27658_12_gram129_left.bind (run row27658Orientation.signs 24 0xb296b18492538471b62195405310b296b284b184807392538132b28184715471827152714271807150714071b1707310)) = box27658_12_gram130_run0 := by decide +kernel

private theorem box27658_12_gram130_run : box27658_12_gram129_left.bind (run row27658Orientation.signs 24 0xb296b18492538471b62195405310b296b284b184807392538132b28184715471827152714271807150714071b1707310) = box27658_12_gram130_run0 :=
  box27658_12_gram130_run0_eq

private def box27658_12_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram130_run0 0 0 0 7 (86490602357453) false).map Grid.toRows)
private def box27658_12_gram130_left : Option (Grid 12) := box27658_12_gram130_leftRows.map Grid.ofRows
private theorem box27658_12_gram130_left_eq : splitChild? row27658Orientation.signs box27658_12_gram130_run0 0 0 0 7 (86490602357453) false = box27658_12_gram130_left := by decide +kernel

private def box27658_12_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram130_run0 0 0 0 7 (86490602357453) true).map Grid.toRows)
private def box27658_12_gram130_right : Option (Grid 12) := box27658_12_gram130_rightRows.map Grid.ofRows
private theorem box27658_12_gram130_right_eq : splitChild? row27658Orientation.signs box27658_12_gram130_run0 0 0 0 7 (86490602357453) true = box27658_12_gram130_right := by decide +kernel

private def box27658_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram130_left.bind (run row27658Orientation.signs 15 0x32b8b397b296b3848273925343715271b721b62184704370327021707310))).map Grid.toRows)
private def box27658_12_gram131_run0 : Option (Grid 12) := box27658_12_gram131_run0Rows.map Grid.ofRows
private theorem box27658_12_gram131_run0_eq : (box27658_12_gram130_left.bind (run row27658Orientation.signs 15 0x32b8b397b296b3848273925343715271b721b62184704370327021707310)) = box27658_12_gram131_run0 := by decide +kernel

private theorem box27658_12_gram131_run : box27658_12_gram130_left.bind (run row27658Orientation.signs 15 0x32b8b397b296b3848273925343715271b721b62184704370327021707310) = box27658_12_gram131_run0 :=
  box27658_12_gram131_run0_eq

def box27658_12_gram131 : Tree 12 := .close 15 0x32b8b397b296b3848273925343715271b721b62184704370327021707310
private theorem box27658_12_gram131_checked : box27658_12_gram131.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram130_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram131_run (by decide +kernel)

private def box27658_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram130_right.bind (run row27658Orientation.signs 23 0xb48282b1b28184708270b187b296b1848073925381325271427180714071b721b621532184708270327021707310))).map Grid.toRows)
private def box27658_12_gram132_run0 : Option (Grid 12) := box27658_12_gram132_run0Rows.map Grid.ofRows
private theorem box27658_12_gram132_run0_eq : (box27658_12_gram130_right.bind (run row27658Orientation.signs 23 0xb48282b1b28184708270b187b296b1848073925381325271427180714071b721b621532184708270327021707310)) = box27658_12_gram132_run0 := by decide +kernel

private theorem box27658_12_gram132_run : box27658_12_gram130_right.bind (run row27658Orientation.signs 23 0xb48282b1b28184708270b187b296b1848073925381325271427180714071b721b621532184708270327021707310) = box27658_12_gram132_run0 :=
  box27658_12_gram132_run0_eq

def box27658_12_gram132 : Tree 12 := .close 23 0xb48282b1b28184708270b187b296b1848073925381325271427180714071b721b621532184708270327021707310
private theorem box27658_12_gram132_checked : box27658_12_gram132.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram130_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram132_run (by decide +kernel)

def box27658_12_gram130 : Tree 12 := .split 24 0xb296b18492538471b62195405310b296b284b184807392538132b28184715471827152714271807150714071b1707310 0 7 (86490602357453) box27658_12_gram131 box27658_12_gram132
private theorem box27658_12_gram130_checked : box27658_12_gram130.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram129_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram130_run box27658_12_gram130_left_eq box27658_12_gram130_right_eq box27658_12_gram131_checked box27658_12_gram132_checked

private def box27658_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram129_right.bind (run row27658Orientation.signs 32 0xb48282b1b28184718271427121303210b296b18492538132847182715271b621b170954021305310b296b284b08482738073925381326132b28184715471827142715071407132707310))).map Grid.toRows)
private def box27658_12_gram133_run0 : Option (Grid 12) := box27658_12_gram133_run0Rows.map Grid.ofRows
private theorem box27658_12_gram133_run0_eq : (box27658_12_gram129_right.bind (run row27658Orientation.signs 32 0xb48282b1b28184718271427121303210b296b18492538132847182715271b621b170954021305310b296b284b08482738073925381326132b28184715471827142715071407132707310)) = box27658_12_gram133_run0 := by decide +kernel

private def box27658_12_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram133_run0.bind (run row27658Orientation.signs 5 0xb48282b1b28184718271))).map Grid.toRows)
private def box27658_12_gram133_run32 : Option (Grid 12) := box27658_12_gram133_run32Rows.map Grid.ofRows
private theorem box27658_12_gram133_run32_eq : (box27658_12_gram133_run0.bind (run row27658Orientation.signs 5 0xb48282b1b28184718271)) = box27658_12_gram133_run32 := by decide +kernel

private theorem box27658_12_gram133_run : box27658_12_gram129_right.bind (run row27658Orientation.signs 37 0xb48282b1b28184718271427121303210b296b18492538132847182715271b621b170954021305310b296b284b08482738073925381326132b28184715471827142715071407132707310) = box27658_12_gram133_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0xb48282b1b28184718271427121303210b296b18492538132847182715271b621b170954021305310b296b284b08482738073925381326132b28184715471827142715071407132707310 box27658_12_gram133_run0_eq (box27658_12_gram133_run32_eq)

def box27658_12_gram133 : Tree 12 := .close 37 0xb48282b1b28184718271427121303210b296b18492538132847182715271b621b170954021305310b296b284b08482738073925381326132b28184715471827142715071407132707310
private theorem box27658_12_gram133_checked : box27658_12_gram133.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram129_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram133_run (by decide +kernel)

def box27658_12_gram129 : Tree 12 := .split 23 0x813261325310321050218270b17021303210b0848073954021307320321021303210807140515021327021707310 1 7 (-76395330172831) box27658_12_gram130 box27658_12_gram133
private theorem box27658_12_gram129_checked : box27658_12_gram129.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram127_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram129_run box27658_12_gram129_left_eq box27658_12_gram129_right_eq box27658_12_gram130_checked box27658_12_gram133_checked

def box27658_12_gram127 : Tree 12 := .split 11 0x507132105074b283b083807382714071327021707310 0 7 (81044925914454) box27658_12_gram128 box27658_12_gram129
private theorem box27658_12_gram127_checked : box27658_12_gram127.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram115_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram127_run box27658_12_gram127_left_eq box27658_12_gram127_right_eq box27658_12_gram128_checked box27658_12_gram129_checked

def box27658_12_gram115 : Tree 12 := .split 6 0x321042512130b39732707310 1 7 (-81929460027095) box27658_12_gram116 box27658_12_gram127
theorem box27658_12_gram115_checked : box27658_12_gram115.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram114_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram115_run box27658_12_gram115_left_eq box27658_12_gram115_right_eq box27658_12_gram116_checked box27658_12_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
