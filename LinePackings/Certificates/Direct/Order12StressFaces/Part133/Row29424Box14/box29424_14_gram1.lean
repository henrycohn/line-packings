module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box14.Bounds

/-! # Gram checks for row 29424 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram0_left.bind (run row29424Orientation.signs 3 0x764060828720))).map Grid.toRows)
private def box29424_14_gram1_run0 : Option (Grid 12) := box29424_14_gram1_run0Rows.map Grid.ofRows
private theorem box29424_14_gram1_run0_eq : (box29424_14_gram0_left.bind (run row29424Orientation.signs 3 0x764060828720)) = box29424_14_gram1_run0 := by decide +kernel

private theorem box29424_14_gram1_run : box29424_14_gram0_left.bind (run row29424Orientation.signs 3 0x764060828720) = box29424_14_gram1_run0 :=
  box29424_14_gram1_run0_eq

private def box29424_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram1_run0 0 0 2 4 (-102952171314187) false).map Grid.toRows)
private def box29424_14_gram1_left : Option (Grid 12) := box29424_14_gram1_leftRows.map Grid.ofRows
private theorem box29424_14_gram1_left_eq : splitChild? row29424Orientation.signs box29424_14_gram1_run0 0 0 2 4 (-102952171314187) false = box29424_14_gram1_left := by decide +kernel

private def box29424_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram1_run0 0 0 2 4 (-102952171314187) true).map Grid.toRows)
private def box29424_14_gram1_right : Option (Grid 12) := box29424_14_gram1_rightRows.map Grid.ofRows
private theorem box29424_14_gram1_right_eq : splitChild? row29424Orientation.signs box29424_14_gram1_run0 0 0 2 4 (-102952171314187) true = box29424_14_gram1_right := by decide +kernel

private def box29424_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram1_left.bind (run row29424Orientation.signs 9 0x804281308472876484724231834021408420))).map Grid.toRows)
private def box29424_14_gram2_run0 : Option (Grid 12) := box29424_14_gram2_run0Rows.map Grid.ofRows
private theorem box29424_14_gram2_run0_eq : (box29424_14_gram1_left.bind (run row29424Orientation.signs 9 0x804281308472876484724231834021408420)) = box29424_14_gram2_run0 := by decide +kernel

private theorem box29424_14_gram2_run : box29424_14_gram1_left.bind (run row29424Orientation.signs 9 0x804281308472876484724231834021408420) = box29424_14_gram2_run0 :=
  box29424_14_gram2_run0_eq

private def box29424_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram2_run0 0 0 0 8 (99410751923233) false).map Grid.toRows)
private def box29424_14_gram2_left : Option (Grid 12) := box29424_14_gram2_leftRows.map Grid.ofRows
private theorem box29424_14_gram2_left_eq : splitChild? row29424Orientation.signs box29424_14_gram2_run0 0 0 0 8 (99410751923233) false = box29424_14_gram2_left := by decide +kernel

private def box29424_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram2_run0 0 0 0 8 (99410751923233) true).map Grid.toRows)
private def box29424_14_gram2_right : Option (Grid 12) := box29424_14_gram2_rightRows.map Grid.ofRows
private theorem box29424_14_gram2_right_eq : splitChild? row29424Orientation.signs box29424_14_gram2_run0 0 0 0 8 (99410751923233) true = box29424_14_gram2_right := by decide +kernel

private def box29424_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram2_left.bind (run row29424Orientation.signs 3 0x847242808420))).map Grid.toRows)
private def box29424_14_gram3_run0 : Option (Grid 12) := box29424_14_gram3_run0Rows.map Grid.ofRows
private theorem box29424_14_gram3_run0_eq : (box29424_14_gram2_left.bind (run row29424Orientation.signs 3 0x847242808420)) = box29424_14_gram3_run0 := by decide +kernel

private theorem box29424_14_gram3_run : box29424_14_gram2_left.bind (run row29424Orientation.signs 3 0x847242808420) = box29424_14_gram3_run0 :=
  box29424_14_gram3_run0_eq

def box29424_14_gram3 : Tree 12 := .close 3 0x847242808420
private theorem box29424_14_gram3_checked : box29424_14_gram3.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram3_run (by decide +kernel)

private def box29424_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram2_right.bind (run row29424Orientation.signs 15 0xa28770828764867276424270708287647682862181408764847070828764))).map Grid.toRows)
private def box29424_14_gram4_run0 : Option (Grid 12) := box29424_14_gram4_run0Rows.map Grid.ofRows
private theorem box29424_14_gram4_run0_eq : (box29424_14_gram2_right.bind (run row29424Orientation.signs 15 0xa28770828764867276424270708287647682862181408764847070828764)) = box29424_14_gram4_run0 := by decide +kernel

private theorem box29424_14_gram4_run : box29424_14_gram2_right.bind (run row29424Orientation.signs 15 0xa28770828764867276424270708287647682862181408764847070828764) = box29424_14_gram4_run0 :=
  box29424_14_gram4_run0_eq

private def box29424_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram4_run0 0 0 2 4 (-123507245473658) false).map Grid.toRows)
private def box29424_14_gram4_left : Option (Grid 12) := box29424_14_gram4_leftRows.map Grid.ofRows
private theorem box29424_14_gram4_left_eq : splitChild? row29424Orientation.signs box29424_14_gram4_run0 0 0 2 4 (-123507245473658) false = box29424_14_gram4_left := by decide +kernel

private def box29424_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram4_run0 0 0 2 4 (-123507245473658) true).map Grid.toRows)
private def box29424_14_gram4_right : Option (Grid 12) := box29424_14_gram4_rightRows.map Grid.ofRows
private theorem box29424_14_gram4_right_eq : splitChild? row29424Orientation.signs box29424_14_gram4_run0 0 0 2 4 (-123507245473658) true = box29424_14_gram4_right := by decide +kernel

private def box29424_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram4_left.bind (run row29424Orientation.signs 1 0x7420))).map Grid.toRows)
private def box29424_14_gram5_run0 : Option (Grid 12) := box29424_14_gram5_run0Rows.map Grid.ofRows
private theorem box29424_14_gram5_run0_eq : (box29424_14_gram4_left.bind (run row29424Orientation.signs 1 0x7420)) = box29424_14_gram5_run0 := by decide +kernel

private theorem box29424_14_gram5_run : box29424_14_gram4_left.bind (run row29424Orientation.signs 1 0x7420) = box29424_14_gram5_run0 :=
  box29424_14_gram5_run0_eq

def box29424_14_gram5 : Tree 12 := .close 1 0x7420
private theorem box29424_14_gram5_checked : box29424_14_gram5.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram5_run (by decide +kernel)

private def box29424_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram4_right.bind (run row29424Orientation.signs 32 0x32402140a0872174876490837682a0518621734081407140a386a186a68470828142804250618621834063408140a68761748764a68260828672847276427140))).map Grid.toRows)
private def box29424_14_gram6_run0 : Option (Grid 12) := box29424_14_gram6_run0Rows.map Grid.ofRows
private theorem box29424_14_gram6_run0_eq : (box29424_14_gram4_right.bind (run row29424Orientation.signs 32 0x32402140a0872174876490837682a0518621734081407140a386a186a68470828142804250618621834063408140a68761748764a68260828672847276427140)) = box29424_14_gram6_run0 := by decide +kernel

private theorem box29424_14_gram6_run : box29424_14_gram4_right.bind (run row29424Orientation.signs 32 0x32402140a0872174876490837682a0518621734081407140a386a186a68470828142804250618621834063408140a68761748764a68260828672847276427140) = box29424_14_gram6_run0 :=
  box29424_14_gram6_run0_eq

private def box29424_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram6_run0 0 0 0 8 (119494803304087) false).map Grid.toRows)
private def box29424_14_gram6_left : Option (Grid 12) := box29424_14_gram6_leftRows.map Grid.ofRows
private theorem box29424_14_gram6_left_eq : splitChild? row29424Orientation.signs box29424_14_gram6_run0 0 0 0 8 (119494803304087) false = box29424_14_gram6_left := by decide +kernel

private def box29424_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram6_run0 0 0 0 8 (119494803304087) true).map Grid.toRows)
private def box29424_14_gram6_right : Option (Grid 12) := box29424_14_gram6_rightRows.map Grid.ofRows
private theorem box29424_14_gram6_right_eq : splitChild? row29424Orientation.signs box29424_14_gram6_run0 0 0 0 8 (119494803304087) true = box29424_14_gram6_right := by decide +kernel

private def box29424_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram6_left.bind (run row29424Orientation.signs 3 0x807470828420))).map Grid.toRows)
private def box29424_14_gram7_run0 : Option (Grid 12) := box29424_14_gram7_run0Rows.map Grid.ofRows
private theorem box29424_14_gram7_run0_eq : (box29424_14_gram6_left.bind (run row29424Orientation.signs 3 0x807470828420)) = box29424_14_gram7_run0 := by decide +kernel

private theorem box29424_14_gram7_run : box29424_14_gram6_left.bind (run row29424Orientation.signs 3 0x807470828420) = box29424_14_gram7_run0 :=
  box29424_14_gram7_run0_eq

def box29424_14_gram7 : Tree 12 := .close 3 0x807470828420
private theorem box29424_14_gram7_checked : box29424_14_gram7.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram7_run (by decide +kernel)

private def box29424_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram6_right.bind (run row29424Orientation.signs 32 0x81a5a16585a4a68454818561a651a47065b995b696b585a4a084a0549543708296816581548150819480a4708470814065b995b685a46584a084617487649073507395437682973291329681658154819281a0518621942194803280a47084708340734081407140a09885a7a18650a4a684a084617475a3907370829732913292815471a3717541a4708470a370734071402130a098a087a186a68487649083907376827082973291329281862197803280a47083408140))).map Grid.toRows)
private def box29424_14_gram8_run0 : Option (Grid 12) := box29424_14_gram8_run0Rows.map Grid.ofRows
private theorem box29424_14_gram8_run0_eq : (box29424_14_gram6_right.bind (run row29424Orientation.signs 32 0x81a5a16585a4a68454818561a651a47065b995b696b585a4a084a0549543708296816581548150819480a4708470814065b995b685a46584a084617487649073507395437682973291329681658154819281a0518621942194803280a47084708340734081407140a09885a7a18650a4a684a084617475a3907370829732913292815471a3717541a4708470a370734071402130a098a087a186a68487649083907376827082973291329281862197803280a47083408140)) = box29424_14_gram8_run0 := by decide +kernel

private def box29424_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram8_run0.bind (run row29424Orientation.signs 32 0x81a5a16585a4a68454818561a651a47065b995b696b585a4a084a0549543708296816581548150819480a4708470814065b995b685a46584a084617487649073507395437682973291329681658154819281a0518621942194803280a47084708340734081407140a09885a7a18650a4a684a084617475a3))).map Grid.toRows)
private def box29424_14_gram8_run32 : Option (Grid 12) := box29424_14_gram8_run32Rows.map Grid.ofRows
private theorem box29424_14_gram8_run32_eq : (box29424_14_gram8_run0.bind (run row29424Orientation.signs 32 0x81a5a16585a4a68454818561a651a47065b995b696b585a4a084a0549543708296816581548150819480a4708470814065b995b685a46584a084617487649073507395437682973291329681658154819281a0518621942194803280a47084708340734081407140a09885a7a18650a4a684a084617475a3)) = box29424_14_gram8_run32 := by decide +kernel

private def box29424_14_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram8_run32.bind (run row29424Orientation.signs 28 0x81a5a16585a4a68454818561a651a47065b995b696b585a4a084a0549543708296816581548150819480a4708470814065b995b685a46584))).map Grid.toRows)
private def box29424_14_gram8_run64 : Option (Grid 12) := box29424_14_gram8_run64Rows.map Grid.ofRows
private theorem box29424_14_gram8_run64_eq : (box29424_14_gram8_run32.bind (run row29424Orientation.signs 28 0x81a5a16585a4a68454818561a651a47065b995b696b585a4a084a0549543708296816581548150819480a4708470814065b995b685a46584)) = box29424_14_gram8_run64 := by decide +kernel

private theorem box29424_14_gram8_run : box29424_14_gram6_right.bind (run row29424Orientation.signs 92 0x81a5a16585a4a68454818561a651a47065b995b696b585a4a084a0549543708296816581548150819480a4708470814065b995b685a46584a084617487649073507395437682973291329681658154819281a0518621942194803280a47084708340734081407140a09885a7a18650a4a684a084617475a3907370829732913292815471a3717541a4708470a370734071402130a098a087a186a68487649083907376827082973291329281862197803280a47083408140) = box29424_14_gram8_run64 :=
  run_from_eq row29424Orientation.signs 32 60 0x81a5a16585a4a68454818561a651a47065b995b696b585a4a084a0549543708296816581548150819480a4708470814065b995b685a46584a084617487649073507395437682973291329681658154819281a0518621942194803280a47084708340734081407140a09885a7a18650a4a684a084617475a3907370829732913292815471a3717541a4708470a370734071402130a098a087a186a68487649083907376827082973291329281862197803280a47083408140 box29424_14_gram8_run0_eq (run_from_eq row29424Orientation.signs 32 28 0x81a5a16585a4a68454818561a651a47065b995b696b585a4a084a0549543708296816581548150819480a4708470814065b995b685a46584a084617487649073507395437682973291329681658154819281a0518621942194803280a47084708340734081407140a09885a7a18650a4a684a084617475a3 box29424_14_gram8_run32_eq (box29424_14_gram8_run64_eq))

def box29424_14_gram8 : Tree 12 := .close 92 0x81a5a16585a4a68454818561a651a47065b995b696b585a4a084a0549543708296816581548150819480a4708470814065b995b685a46584a084617487649073507395437682973291329681658154819281a0518621942194803280a47084708340734081407140a09885a7a18650a4a684a084617475a3907370829732913292815471a3717541a4708470a370734071402130a098a087a186a68487649083907376827082973291329281862197803280a47083408140
private theorem box29424_14_gram8_checked : box29424_14_gram8.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box29424_14_gram8_run (by decide +kernel)

def box29424_14_gram6 : Tree 12 := .split 32 0x32402140a0872174876490837682a0518621734081407140a386a186a68470828142804250618621834063408140a68761748764a68260828672847276427140 0 8 (119494803304087) box29424_14_gram7 box29424_14_gram8
private theorem box29424_14_gram6_checked : box29424_14_gram6.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram6_run box29424_14_gram6_left_eq box29424_14_gram6_right_eq box29424_14_gram7_checked box29424_14_gram8_checked

def box29424_14_gram4 : Tree 12 := .split 15 0xa28770828764867276424270708287647682862181408764847070828764 2 4 (-123507245473658) box29424_14_gram5 box29424_14_gram6
private theorem box29424_14_gram4_checked : box29424_14_gram4.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram4_run box29424_14_gram4_left_eq box29424_14_gram4_right_eq box29424_14_gram5_checked box29424_14_gram6_checked

def box29424_14_gram2 : Tree 12 := .split 9 0x804281308472876484724231834021408420 0 8 (99410751923233) box29424_14_gram3 box29424_14_gram4
private theorem box29424_14_gram2_checked : box29424_14_gram2.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box29424_14_gram2_run box29424_14_gram2_left_eq box29424_14_gram2_right_eq box29424_14_gram3_checked box29424_14_gram4_checked

private theorem box29424_14_gram9_run : box29424_14_gram1_right.bind (run row29424Orientation.signs 0 0x0) = box29424_14_gram1_right :=
  run_from_zero row29424Orientation.signs 0 box29424_14_gram1_right

private def box29424_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram1_right 0 0 2 4 (-65865266786449) false).map Grid.toRows)
private def box29424_14_gram9_left : Option (Grid 12) := box29424_14_gram9_leftRows.map Grid.ofRows
private theorem box29424_14_gram9_left_eq : splitChild? row29424Orientation.signs box29424_14_gram1_right 0 0 2 4 (-65865266786449) false = box29424_14_gram9_left := by decide +kernel

private def box29424_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram1_right 0 0 2 4 (-65865266786449) true).map Grid.toRows)
private def box29424_14_gram9_right : Option (Grid 12) := box29424_14_gram9_rightRows.map Grid.ofRows
private theorem box29424_14_gram9_right_eq : splitChild? row29424Orientation.signs box29424_14_gram1_right 0 0 2 4 (-65865266786449) true = box29424_14_gram9_right := by decide +kernel

private def box29424_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram9_left.bind (run row29424Orientation.signs 8 0x21748472876071408062706276426042))).map Grid.toRows)
private def box29424_14_gram10_run0 : Option (Grid 12) := box29424_14_gram10_run0Rows.map Grid.ofRows
private theorem box29424_14_gram10_run0_eq : (box29424_14_gram9_left.bind (run row29424Orientation.signs 8 0x21748472876071408062706276426042)) = box29424_14_gram10_run0 := by decide +kernel

private theorem box29424_14_gram10_run : box29424_14_gram9_left.bind (run row29424Orientation.signs 8 0x21748472876071408062706276426042) = box29424_14_gram10_run0 :=
  box29424_14_gram10_run0_eq

private def box29424_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram10_run0 0 0 0 8 (95048051975588) false).map Grid.toRows)
private def box29424_14_gram10_left : Option (Grid 12) := box29424_14_gram10_leftRows.map Grid.ofRows
private theorem box29424_14_gram10_left_eq : splitChild? row29424Orientation.signs box29424_14_gram10_run0 0 0 0 8 (95048051975588) false = box29424_14_gram10_left := by decide +kernel

private def box29424_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram10_run0 0 0 0 8 (95048051975588) true).map Grid.toRows)
private def box29424_14_gram10_right : Option (Grid 12) := box29424_14_gram10_rightRows.map Grid.ofRows
private theorem box29424_14_gram10_right_eq : splitChild? row29424Orientation.signs box29424_14_gram10_run0 0 0 0 8 (95048051975588) true = box29424_14_gram10_right := by decide +kernel

private def box29424_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram10_left.bind (run row29424Orientation.signs 14 0x70437382832032102130321032402140213032103280874083408420))).map Grid.toRows)
private def box29424_14_gram11_run0 : Option (Grid 12) := box29424_14_gram11_run0Rows.map Grid.ofRows
private theorem box29424_14_gram11_run0_eq : (box29424_14_gram10_left.bind (run row29424Orientation.signs 14 0x70437382832032102130321032402140213032103280874083408420)) = box29424_14_gram11_run0 := by decide +kernel

private theorem box29424_14_gram11_run : box29424_14_gram10_left.bind (run row29424Orientation.signs 14 0x70437382832032102130321032402140213032103280874083408420) = box29424_14_gram11_run0 :=
  box29424_14_gram11_run0_eq

def box29424_14_gram11 : Tree 12 := .close 14 0x70437382832032102130321032402140213032103280874083408420
private theorem box29424_14_gram11_checked : box29424_14_gram11.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram11_run (by decide +kernel)

private theorem box29424_14_gram12_run : box29424_14_gram10_right.bind (run row29424Orientation.signs 0 0x0) = box29424_14_gram10_right :=
  run_from_zero row29424Orientation.signs 0 box29424_14_gram10_right

private def box29424_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram10_right 0 0 2 4 (-84408719050318) false).map Grid.toRows)
private def box29424_14_gram12_left : Option (Grid 12) := box29424_14_gram12_leftRows.map Grid.ofRows
private theorem box29424_14_gram12_left_eq : splitChild? row29424Orientation.signs box29424_14_gram10_right 0 0 2 4 (-84408719050318) false = box29424_14_gram12_left := by decide +kernel

private def box29424_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram10_right 0 0 2 4 (-84408719050318) true).map Grid.toRows)
private def box29424_14_gram12_right : Option (Grid 12) := box29424_14_gram12_rightRows.map Grid.ofRows
private theorem box29424_14_gram12_right_eq : splitChild? row29424Orientation.signs box29424_14_gram10_right 0 0 2 4 (-84408719050318) true = box29424_14_gram12_right := by decide +kernel

private def box29424_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram12_left.bind (run row29424Orientation.signs 32 0xa186a6746174867284727062764260429132928152615061523142316021a4708140213081203210a0876174847276426042873221308320321021303210423021303210a0822130a287b76287325471b26173403240714083203210214021747042874083408420))).map Grid.toRows)
private def box29424_14_gram13_run0 : Option (Grid 12) := box29424_14_gram13_run0Rows.map Grid.ofRows
private theorem box29424_14_gram13_run0_eq : (box29424_14_gram12_left.bind (run row29424Orientation.signs 32 0xa186a6746174867284727062764260429132928152615061523142316021a4708140213081203210a0876174847276426042873221308320321021303210423021303210a0822130a287b76287325471b26173403240714083203210214021747042874083408420)) = box29424_14_gram13_run0 := by decide +kernel

private def box29424_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram13_run0.bind (run row29424Orientation.signs 20 0xa186a6746174867284727062764260429132928152615061523142316021a4708140213081203210))).map Grid.toRows)
private def box29424_14_gram13_run32 : Option (Grid 12) := box29424_14_gram13_run32Rows.map Grid.ofRows
private theorem box29424_14_gram13_run32_eq : (box29424_14_gram13_run0.bind (run row29424Orientation.signs 20 0xa186a6746174867284727062764260429132928152615061523142316021a4708140213081203210)) = box29424_14_gram13_run32 := by decide +kernel

private theorem box29424_14_gram13_run : box29424_14_gram12_left.bind (run row29424Orientation.signs 52 0xa186a6746174867284727062764260429132928152615061523142316021a4708140213081203210a0876174847276426042873221308320321021303210423021303210a0822130a287b76287325471b26173403240714083203210214021747042874083408420) = box29424_14_gram13_run32 :=
  run_from_eq row29424Orientation.signs 32 20 0xa186a6746174867284727062764260429132928152615061523142316021a4708140213081203210a0876174847276426042873221308320321021303210423021303210a0822130a287b76287325471b26173403240714083203210214021747042874083408420 box29424_14_gram13_run0_eq (box29424_14_gram13_run32_eq)

private def box29424_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram13_run32 0 0 0 8 (113401707894504) false).map Grid.toRows)
private def box29424_14_gram13_left : Option (Grid 12) := box29424_14_gram13_leftRows.map Grid.ofRows
private theorem box29424_14_gram13_left_eq : splitChild? row29424Orientation.signs box29424_14_gram13_run32 0 0 0 8 (113401707894504) false = box29424_14_gram13_left := by decide +kernel

private def box29424_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram13_run32 0 0 0 8 (113401707894504) true).map Grid.toRows)
private def box29424_14_gram13_right : Option (Grid 12) := box29424_14_gram13_rightRows.map Grid.ofRows
private theorem box29424_14_gram13_right_eq : splitChild? row29424Orientation.signs box29424_14_gram13_run32 0 0 0 8 (113401707894504) true = box29424_14_gram13_right := by decide +kernel

private def box29424_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram13_left.bind (run row29424Orientation.signs 32 0x81b5b18585a4b192913292b1b891b29154819281b861b261a47085b9a485b18585a4617495439132b89154819281b861a05153219480a4708540b185a18585a4a08450849043708287329132b891548192815281a051a470854073407140a187b18585a4a084b864507370828732913254819281b461a0519421a470854075407340714085a7a187a087b486b16550a465846174b86475a370828732913275a19281a371b461a051754150415421a470a370854073407140a187a08752a47082873291329281a471a051a341a470734081407140a287a187a0877382708287329132b89192815061a0518621842154218340734081407140842083208120))).map Grid.toRows)
private def box29424_14_gram14_run0 : Option (Grid 12) := box29424_14_gram14_run0Rows.map Grid.ofRows
private theorem box29424_14_gram14_run0_eq : (box29424_14_gram13_left.bind (run row29424Orientation.signs 32 0x81b5b18585a4b192913292b1b891b29154819281b861b261a47085b9a485b18585a4617495439132b89154819281b861a05153219480a4708540b185a18585a4a08450849043708287329132b891548192815281a051a470854073407140a187b18585a4a084b864507370828732913254819281b461a0519421a470854075407340714085a7a187a087b486b16550a465846174b86475a370828732913275a19281a371b461a051754150415421a470a370854073407140a187a08752a47082873291329281a471a051a341a470734081407140a287a187a0877382708287329132b89192815061a0518621842154218340734081407140842083208120)) = box29424_14_gram14_run0 := by decide +kernel

private def box29424_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram14_run0.bind (run row29424Orientation.signs 32 0x81b5b18585a4b192913292b1b891b29154819281b861b261a47085b9a485b18585a4617495439132b89154819281b861a05153219480a4708540b185a18585a4a08450849043708287329132b891548192815281a051a470854073407140a187b18585a4a084b864507370828732913254819281b461a0519421a470854075407340714085a7a187a087b486b16550a465846174b86475a370828732913275a19281a371b461a051754150415421a470a370854073407140a187a08752a4))).map Grid.toRows)
private def box29424_14_gram14_run32 : Option (Grid 12) := box29424_14_gram14_run32Rows.map Grid.ofRows
private theorem box29424_14_gram14_run32_eq : (box29424_14_gram14_run0.bind (run row29424Orientation.signs 32 0x81b5b18585a4b192913292b1b891b29154819281b861b261a47085b9a485b18585a4617495439132b89154819281b861a05153219480a4708540b185a18585a4a08450849043708287329132b891548192815281a051a470854073407140a187b18585a4a084b864507370828732913254819281b461a0519421a470854075407340714085a7a187a087b486b16550a465846174b86475a370828732913275a19281a371b461a051754150415421a470a370854073407140a187a08752a4)) = box29424_14_gram14_run32 := by decide +kernel

private def box29424_14_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram14_run32.bind (run row29424Orientation.signs 32 0x81b5b18585a4b192913292b1b891b29154819281b861b261a47085b9a485b18585a4617495439132b89154819281b861a05153219480a4708540b185a18585a4a08450849043708287329132b891548192815281a051a470854073407140a187b18585a4a084b864507370828732913254819281b461a0519421a4708540))).map Grid.toRows)
private def box29424_14_gram14_run64 : Option (Grid 12) := box29424_14_gram14_run64Rows.map Grid.ofRows
private theorem box29424_14_gram14_run64_eq : (box29424_14_gram14_run32.bind (run row29424Orientation.signs 32 0x81b5b18585a4b192913292b1b891b29154819281b861b261a47085b9a485b18585a4617495439132b89154819281b861a05153219480a4708540b185a18585a4a08450849043708287329132b891548192815281a051a470854073407140a187b18585a4a084b864507370828732913254819281b461a0519421a4708540)) = box29424_14_gram14_run64 := by decide +kernel

private def box29424_14_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram14_run64.bind (run row29424Orientation.signs 31 0x81b5b18585a4b192913292b1b891b29154819281b861b261a47085b9a485b18585a4617495439132b89154819281b861a05153219480a4708540b185a185))).map Grid.toRows)
private def box29424_14_gram14_run96 : Option (Grid 12) := box29424_14_gram14_run96Rows.map Grid.ofRows
private theorem box29424_14_gram14_run96_eq : (box29424_14_gram14_run64.bind (run row29424Orientation.signs 31 0x81b5b18585a4b192913292b1b891b29154819281b861b261a47085b9a485b18585a4617495439132b89154819281b861a05153219480a4708540b185a185)) = box29424_14_gram14_run96 := by decide +kernel

private theorem box29424_14_gram14_run : box29424_14_gram13_left.bind (run row29424Orientation.signs 127 0x81b5b18585a4b192913292b1b891b29154819281b861b261a47085b9a485b18585a4617495439132b89154819281b861a05153219480a4708540b185a18585a4a08450849043708287329132b891548192815281a051a470854073407140a187b18585a4a084b864507370828732913254819281b461a0519421a470854075407340714085a7a187a087b486b16550a465846174b86475a370828732913275a19281a371b461a051754150415421a470a370854073407140a187a08752a47082873291329281a471a051a341a470734081407140a287a187a0877382708287329132b89192815061a0518621842154218340734081407140842083208120) = box29424_14_gram14_run96 :=
  run_from_eq row29424Orientation.signs 32 95 0x81b5b18585a4b192913292b1b891b29154819281b861b261a47085b9a485b18585a4617495439132b89154819281b861a05153219480a4708540b185a18585a4a08450849043708287329132b891548192815281a051a470854073407140a187b18585a4a084b864507370828732913254819281b461a0519421a470854075407340714085a7a187a087b486b16550a465846174b86475a370828732913275a19281a371b461a051754150415421a470a370854073407140a187a08752a47082873291329281a471a051a341a470734081407140a287a187a0877382708287329132b89192815061a0518621842154218340734081407140842083208120 box29424_14_gram14_run0_eq (run_from_eq row29424Orientation.signs 32 63 0x81b5b18585a4b192913292b1b891b29154819281b861b261a47085b9a485b18585a4617495439132b89154819281b861a05153219480a4708540b185a18585a4a08450849043708287329132b891548192815281a051a470854073407140a187b18585a4a084b864507370828732913254819281b461a0519421a470854075407340714085a7a187a087b486b16550a465846174b86475a370828732913275a19281a371b461a051754150415421a470a370854073407140a187a08752a4 box29424_14_gram14_run32_eq (run_from_eq row29424Orientation.signs 32 31 0x81b5b18585a4b192913292b1b891b29154819281b861b261a47085b9a485b18585a4617495439132b89154819281b861a05153219480a4708540b185a18585a4a08450849043708287329132b891548192815281a051a470854073407140a187b18585a4a084b864507370828732913254819281b461a0519421a4708540 box29424_14_gram14_run64_eq (box29424_14_gram14_run96_eq)))

def box29424_14_gram14 : Tree 12 := .close 127 0x81b5b18585a4b192913292b1b891b29154819281b861b261a47085b9a485b18585a4617495439132b89154819281b861a05153219480a4708540b185a18585a4a08450849043708287329132b891548192815281a051a470854073407140a187b18585a4a084b864507370828732913254819281b461a0519421a470854075407340714085a7a187a087b486b16550a465846174b86475a370828732913275a19281a371b461a051754150415421a470a370854073407140a187a08752a47082873291329281a471a051a341a470734081407140a287a187a0877382708287329132b89192815061a0518621842154218340734081407140842083208120
private theorem box29424_14_gram14_checked : box29424_14_gram14.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram14_run (by decide +kernel)

private def box29424_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram13_right.bind (run row29424Orientation.signs 11 0x90439732942197807340714070829132903292818140))).map Grid.toRows)
private def box29424_14_gram15_run0 : Option (Grid 12) := box29424_14_gram15_run0Rows.map Grid.ofRows
private theorem box29424_14_gram15_run0_eq : (box29424_14_gram13_right.bind (run row29424Orientation.signs 11 0x90439732942197807340714070829132903292818140)) = box29424_14_gram15_run0 := by decide +kernel

private theorem box29424_14_gram15_run : box29424_14_gram13_right.bind (run row29424Orientation.signs 11 0x90439732942197807340714070829132903292818140) = box29424_14_gram15_run0 :=
  box29424_14_gram15_run0_eq

private def box29424_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram15_run0 0 0 0 8 (122578535853962) false).map Grid.toRows)
private def box29424_14_gram15_left : Option (Grid 12) := box29424_14_gram15_leftRows.map Grid.ofRows
private theorem box29424_14_gram15_left_eq : splitChild? row29424Orientation.signs box29424_14_gram15_run0 0 0 0 8 (122578535853962) false = box29424_14_gram15_left := by decide +kernel

private def box29424_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram15_run0 0 0 0 8 (122578535853962) true).map Grid.toRows)
private def box29424_14_gram15_right : Option (Grid 12) := box29424_14_gram15_rightRows.map Grid.ofRows
private theorem box29424_14_gram15_right_eq : splitChild? row29424Orientation.signs box29424_14_gram15_run0 0 0 0 8 (122578535853962) true = box29424_14_gram15_right := by decide +kernel

private def box29424_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram15_left.bind (run row29424Orientation.signs 32 0xb18585a4a0845084a054b8915481b861a4708540b18585a4a0845084a054b8915481a4708540b18585a45084a05454815081b861a4708540b18585a4a08450735471b861a4708540754085a7a08475a3a0515421a470a37075a8a187b16552a450a46584a0846174a35470828732928185215421a470a370854075407340714052a4a0515421a470a187a08752a450a47082873291329281a0515421a47073407140a287a08752a450a470828732a0515421a18752a450a45421a47073407140a098a287a08790437082873291329281942173408140a398708287329132b8919281a9718621842197808140843083208120))).map Grid.toRows)
private def box29424_14_gram16_run0 : Option (Grid 12) := box29424_14_gram16_run0Rows.map Grid.ofRows
private theorem box29424_14_gram16_run0_eq : (box29424_14_gram15_left.bind (run row29424Orientation.signs 32 0xb18585a4a0845084a054b8915481b861a4708540b18585a4a0845084a054b8915481a4708540b18585a45084a05454815081b861a4708540b18585a4a08450735471b861a4708540754085a7a08475a3a0515421a470a37075a8a187b16552a450a46584a0846174a35470828732928185215421a470a370854075407340714052a4a0515421a470a187a08752a450a47082873291329281a0515421a47073407140a287a08752a450a470828732a0515421a18752a450a45421a47073407140a098a287a08790437082873291329281942173408140a398708287329132b8919281a9718621842197808140843083208120)) = box29424_14_gram16_run0 := by decide +kernel

private def box29424_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram16_run0.bind (run row29424Orientation.signs 32 0xb18585a4a0845084a054b8915481b861a4708540b18585a4a0845084a054b8915481a4708540b18585a45084a05454815081b861a4708540b18585a4a08450735471b861a4708540754085a7a08475a3a0515421a470a37075a8a187b16552a450a46584a0846174a35470828732928185215421a470a370854075407340714052a4a0515421a470a187a08752a450a47082873291329281a0515421a47073407140a287a08752a450a470828732a0515421))).map Grid.toRows)
private def box29424_14_gram16_run32 : Option (Grid 12) := box29424_14_gram16_run32Rows.map Grid.ofRows
private theorem box29424_14_gram16_run32_eq : (box29424_14_gram16_run0.bind (run row29424Orientation.signs 32 0xb18585a4a0845084a054b8915481b861a4708540b18585a4a0845084a054b8915481a4708540b18585a45084a05454815081b861a4708540b18585a4a08450735471b861a4708540754085a7a08475a3a0515421a470a37075a8a187b16552a450a46584a0846174a35470828732928185215421a470a370854075407340714052a4a0515421a470a187a08752a450a47082873291329281a0515421a47073407140a287a08752a450a470828732a0515421)) = box29424_14_gram16_run32 := by decide +kernel

private def box29424_14_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram16_run32.bind (run row29424Orientation.signs 32 0xb18585a4a0845084a054b8915481b861a4708540b18585a4a0845084a054b8915481a4708540b18585a45084a05454815081b861a4708540b18585a4a08450735471b861a4708540754085a7a08475a3a0515421a470a37075a8a187b16552a450a46584a0846174a3547082873292818521))).map Grid.toRows)
private def box29424_14_gram16_run64 : Option (Grid 12) := box29424_14_gram16_run64Rows.map Grid.ofRows
private theorem box29424_14_gram16_run64_eq : (box29424_14_gram16_run32.bind (run row29424Orientation.signs 32 0xb18585a4a0845084a054b8915481b861a4708540b18585a4a0845084a054b8915481a4708540b18585a45084a05454815081b861a4708540b18585a4a08450735471b861a4708540754085a7a08475a3a0515421a470a37075a8a187b16552a450a46584a0846174a3547082873292818521)) = box29424_14_gram16_run64 := by decide +kernel

private def box29424_14_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram16_run64.bind (run row29424Orientation.signs 25 0xb18585a4a0845084a054b8915481b861a4708540b18585a4a0845084a054b8915481a4708540b18585a45084a05454815081))).map Grid.toRows)
private def box29424_14_gram16_run96 : Option (Grid 12) := box29424_14_gram16_run96Rows.map Grid.ofRows
private theorem box29424_14_gram16_run96_eq : (box29424_14_gram16_run64.bind (run row29424Orientation.signs 25 0xb18585a4a0845084a054b8915481b861a4708540b18585a4a0845084a054b8915481a4708540b18585a45084a05454815081)) = box29424_14_gram16_run96 := by decide +kernel

private theorem box29424_14_gram16_run : box29424_14_gram15_left.bind (run row29424Orientation.signs 121 0xb18585a4a0845084a054b8915481b861a4708540b18585a4a0845084a054b8915481a4708540b18585a45084a05454815081b861a4708540b18585a4a08450735471b861a4708540754085a7a08475a3a0515421a470a37075a8a187b16552a450a46584a0846174a35470828732928185215421a470a370854075407340714052a4a0515421a470a187a08752a450a47082873291329281a0515421a47073407140a287a08752a450a470828732a0515421a18752a450a45421a47073407140a098a287a08790437082873291329281942173408140a398708287329132b8919281a9718621842197808140843083208120) = box29424_14_gram16_run96 :=
  run_from_eq row29424Orientation.signs 32 89 0xb18585a4a0845084a054b8915481b861a4708540b18585a4a0845084a054b8915481a4708540b18585a45084a05454815081b861a4708540b18585a4a08450735471b861a4708540754085a7a08475a3a0515421a470a37075a8a187b16552a450a46584a0846174a35470828732928185215421a470a370854075407340714052a4a0515421a470a187a08752a450a47082873291329281a0515421a47073407140a287a08752a450a470828732a0515421a18752a450a45421a47073407140a098a287a08790437082873291329281942173408140a398708287329132b8919281a9718621842197808140843083208120 box29424_14_gram16_run0_eq (run_from_eq row29424Orientation.signs 32 57 0xb18585a4a0845084a054b8915481b861a4708540b18585a4a0845084a054b8915481a4708540b18585a45084a05454815081b861a4708540b18585a4a08450735471b861a4708540754085a7a08475a3a0515421a470a37075a8a187b16552a450a46584a0846174a35470828732928185215421a470a370854075407340714052a4a0515421a470a187a08752a450a47082873291329281a0515421a47073407140a287a08752a450a470828732a0515421 box29424_14_gram16_run32_eq (run_from_eq row29424Orientation.signs 32 25 0xb18585a4a0845084a054b8915481b861a4708540b18585a4a0845084a054b8915481a4708540b18585a45084a05454815081b861a4708540b18585a4a08450735471b861a4708540754085a7a08475a3a0515421a470a37075a8a187b16552a450a46584a0846174a3547082873292818521 box29424_14_gram16_run64_eq (box29424_14_gram16_run96_eq)))

private def box29424_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram16_run96 0 0 2 4 (-94731151258867) false).map Grid.toRows)
private def box29424_14_gram16_left : Option (Grid 12) := box29424_14_gram16_leftRows.map Grid.ofRows
private theorem box29424_14_gram16_left_eq : splitChild? row29424Orientation.signs box29424_14_gram16_run96 0 0 2 4 (-94731151258867) false = box29424_14_gram16_left := by decide +kernel

private def box29424_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram16_run96 0 0 2 4 (-94731151258867) true).map Grid.toRows)
private def box29424_14_gram16_right : Option (Grid 12) := box29424_14_gram16_rightRows.map Grid.ofRows
private theorem box29424_14_gram16_right_eq : splitChild? row29424Orientation.signs box29424_14_gram16_run96 0 0 2 4 (-94731151258867) true = box29424_14_gram16_right := by decide +kernel

private def box29424_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram16_left.bind (run row29424Orientation.signs 21 0x916296b19281814091b6b18585a46174847276429132b89154819281b8619621a4708540814021408420))).map Grid.toRows)
private def box29424_14_gram17_run0 : Option (Grid 12) := box29424_14_gram17_run0Rows.map Grid.ofRows
private theorem box29424_14_gram17_run0_eq : (box29424_14_gram16_left.bind (run row29424Orientation.signs 21 0x916296b19281814091b6b18585a46174847276429132b89154819281b8619621a4708540814021408420)) = box29424_14_gram17_run0 := by decide +kernel

private theorem box29424_14_gram17_run : box29424_14_gram16_left.bind (run row29424Orientation.signs 21 0x916296b19281814091b6b18585a46174847276429132b89154819281b8619621a4708540814021408420) = box29424_14_gram17_run0 :=
  box29424_14_gram17_run0_eq

def box29424_14_gram17 : Tree 12 := .close 21 0x916296b19281814091b6b18585a46174847276429132b89154819281b8619621a4708540814021408420
private theorem box29424_14_gram17_checked : box29424_14_gram17.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram17_run (by decide +kernel)

private def box29424_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram16_right.bind (run row29424Orientation.signs 2 0x31203240))).map Grid.toRows)
private def box29424_14_gram18_run0 : Option (Grid 12) := box29424_14_gram18_run0Rows.map Grid.ofRows
private theorem box29424_14_gram18_run0_eq : (box29424_14_gram16_right.bind (run row29424Orientation.signs 2 0x31203240)) = box29424_14_gram18_run0 := by decide +kernel

private theorem box29424_14_gram18_run : box29424_14_gram16_right.bind (run row29424Orientation.signs 2 0x31203240) = box29424_14_gram18_run0 :=
  box29424_14_gram18_run0_eq

def box29424_14_gram18 : Tree 12 := .close 2 0x31203240
private theorem box29424_14_gram18_checked : box29424_14_gram18.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box29424_14_gram18_run (by decide +kernel)

def box29424_14_gram16 : Tree 12 := .split 121 0xb18585a4a0845084a054b8915481b861a4708540b18585a4a0845084a054b8915481a4708540b18585a45084a05454815081b861a4708540b18585a4a08450735471b861a4708540754085a7a08475a3a0515421a470a37075a8a187b16552a450a46584a0846174a35470828732928185215421a470a370854075407340714052a4a0515421a470a187a08752a450a47082873291329281a0515421a47073407140a287a08752a450a470828732a0515421a18752a450a45421a47073407140a098a287a08790437082873291329281942173408140a398708287329132b8919281a9718621842197808140843083208120 2 4 (-94731151258867) box29424_14_gram17 box29424_14_gram18
private theorem box29424_14_gram16_checked : box29424_14_gram16.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box29424_14_gram16_run box29424_14_gram16_left_eq box29424_14_gram16_right_eq box29424_14_gram17_checked box29424_14_gram18_checked

private def box29424_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram15_right.bind (run row29424Orientation.signs 23 0x978073407140a398b396617490437082873291329281a97196219421632173407140708291329281814084208320))).map Grid.toRows)
private def box29424_14_gram19_run0 : Option (Grid 12) := box29424_14_gram19_run0Rows.map Grid.ofRows
private theorem box29424_14_gram19_run0_eq : (box29424_14_gram15_right.bind (run row29424Orientation.signs 23 0x978073407140a398b396617490437082873291329281a97196219421632173407140708291329281814084208320)) = box29424_14_gram19_run0 := by decide +kernel

private theorem box29424_14_gram19_run : box29424_14_gram15_right.bind (run row29424Orientation.signs 23 0x978073407140a398b396617490437082873291329281a97196219421632173407140708291329281814084208320) = box29424_14_gram19_run0 :=
  box29424_14_gram19_run0_eq

private def box29424_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram19_run0 0 0 2 4 (-94731151258867) false).map Grid.toRows)
private def box29424_14_gram19_left : Option (Grid 12) := box29424_14_gram19_leftRows.map Grid.ofRows
private theorem box29424_14_gram19_left_eq : splitChild? row29424Orientation.signs box29424_14_gram19_run0 0 0 2 4 (-94731151258867) false = box29424_14_gram19_left := by decide +kernel

private def box29424_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_14_gram19_run0 0 0 2 4 (-94731151258867) true).map Grid.toRows)
private def box29424_14_gram19_right : Option (Grid 12) := box29424_14_gram19_rightRows.map Grid.ofRows
private theorem box29424_14_gram19_right_eq : splitChild? row29424Orientation.signs box29424_14_gram19_run0 0 0 2 4 (-94731151258867) true = box29424_14_gram19_right := by decide +kernel

private def box29424_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram19_left.bind (run row29424Orientation.signs 32 0x81b585a4b1929132b891b29192815471b861b261a4708540754085a7b196b1a550a4a084617475a3ba73b7637062913275a19281a05175419621542163216021a470a37073407140a098b397a18652a450a4a0846174a673b7639043706291329281a37194215421632160219780a470a3707340714081203210a098b397a287a087a1866174b763904386727062874276426042913292818621942163216021814021408420))).map Grid.toRows)
private def box29424_14_gram20_run0 : Option (Grid 12) := box29424_14_gram20_run0Rows.map Grid.ofRows
private theorem box29424_14_gram20_run0_eq : (box29424_14_gram19_left.bind (run row29424Orientation.signs 32 0x81b585a4b1929132b891b29192815471b861b261a4708540754085a7b196b1a550a4a084617475a3ba73b7637062913275a19281a05175419621542163216021a470a37073407140a098b397a18652a450a4a0846174a673b7639043706291329281a37194215421632160219780a470a3707340714081203210a098b397a287a087a1866174b763904386727062874276426042913292818621942163216021814021408420)) = box29424_14_gram20_run0 := by decide +kernel

private def box29424_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram20_run0.bind (run row29424Orientation.signs 32 0x81b585a4b1929132b891b29192815471b861b261a4708540754085a7b196b1a550a4a084617475a3ba73b7637062913275a19281a05175419621542163216021a470a37073407140a098b397a18652a450a4a0846174a673b7639043706291329281a3719421))).map Grid.toRows)
private def box29424_14_gram20_run32 : Option (Grid 12) := box29424_14_gram20_run32Rows.map Grid.ofRows
private theorem box29424_14_gram20_run32_eq : (box29424_14_gram20_run0.bind (run row29424Orientation.signs 32 0x81b585a4b1929132b891b29192815471b861b261a4708540754085a7b196b1a550a4a084617475a3ba73b7637062913275a19281a05175419621542163216021a470a37073407140a098b397a18652a450a4a0846174a673b7639043706291329281a3719421)) = box29424_14_gram20_run32 := by decide +kernel

private def box29424_14_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram20_run32.bind (run row29424Orientation.signs 19 0x81b585a4b1929132b891b29192815471b861b261a4708540754085a7b196b1a550a4a0846174))).map Grid.toRows)
private def box29424_14_gram20_run64 : Option (Grid 12) := box29424_14_gram20_run64Rows.map Grid.ofRows
private theorem box29424_14_gram20_run64_eq : (box29424_14_gram20_run32.bind (run row29424Orientation.signs 19 0x81b585a4b1929132b891b29192815471b861b261a4708540754085a7b196b1a550a4a0846174)) = box29424_14_gram20_run64 := by decide +kernel

private theorem box29424_14_gram20_run : box29424_14_gram19_left.bind (run row29424Orientation.signs 83 0x81b585a4b1929132b891b29192815471b861b261a4708540754085a7b196b1a550a4a084617475a3ba73b7637062913275a19281a05175419621542163216021a470a37073407140a098b397a18652a450a4a0846174a673b7639043706291329281a37194215421632160219780a470a3707340714081203210a098b397a287a087a1866174b763904386727062874276426042913292818621942163216021814021408420) = box29424_14_gram20_run64 :=
  run_from_eq row29424Orientation.signs 32 51 0x81b585a4b1929132b891b29192815471b861b261a4708540754085a7b196b1a550a4a084617475a3ba73b7637062913275a19281a05175419621542163216021a470a37073407140a098b397a18652a450a4a0846174a673b7639043706291329281a37194215421632160219780a470a3707340714081203210a098b397a287a087a1866174b763904386727062874276426042913292818621942163216021814021408420 box29424_14_gram20_run0_eq (run_from_eq row29424Orientation.signs 32 19 0x81b585a4b1929132b891b29192815471b861b261a4708540754085a7b196b1a550a4a084617475a3ba73b7637062913275a19281a05175419621542163216021a470a37073407140a098b397a18652a450a4a0846174a673b7639043706291329281a3719421 box29424_14_gram20_run32_eq (box29424_14_gram20_run64_eq))

def box29424_14_gram20 : Tree 12 := .close 83 0x81b585a4b1929132b891b29192815471b861b261a4708540754085a7b196b1a550a4a084617475a3ba73b7637062913275a19281a05175419621542163216021a470a37073407140a098b397a18652a450a4a0846174a673b7639043706291329281a37194215421632160219780a470a3707340714081203210a098b397a287a087a1866174b763904386727062874276426042913292818621942163216021814021408420
private theorem box29424_14_gram20_checked : box29424_14_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box29424_14_gram20_run (by decide +kernel)

private def box29424_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram19_right.bind (run row29424Orientation.signs 2 0x31203240))).map Grid.toRows)
private def box29424_14_gram21_run0 : Option (Grid 12) := box29424_14_gram21_run0Rows.map Grid.ofRows
private theorem box29424_14_gram21_run0_eq : (box29424_14_gram19_right.bind (run row29424Orientation.signs 2 0x31203240)) = box29424_14_gram21_run0 := by decide +kernel

private theorem box29424_14_gram21_run : box29424_14_gram19_right.bind (run row29424Orientation.signs 2 0x31203240) = box29424_14_gram21_run0 :=
  box29424_14_gram21_run0_eq

def box29424_14_gram21 : Tree 12 := .close 2 0x31203240
private theorem box29424_14_gram21_checked : box29424_14_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box29424_14_gram21_run (by decide +kernel)

def box29424_14_gram19 : Tree 12 := .split 23 0x978073407140a398b396617490437082873291329281a97196219421632173407140708291329281814084208320 2 4 (-94731151258867) box29424_14_gram20 box29424_14_gram21
private theorem box29424_14_gram19_checked : box29424_14_gram19.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram19_run box29424_14_gram19_left_eq box29424_14_gram19_right_eq box29424_14_gram20_checked box29424_14_gram21_checked

def box29424_14_gram15 : Tree 12 := .split 11 0x90439732942197807340714070829132903292818140 0 8 (122578535853962) box29424_14_gram16 box29424_14_gram19
private theorem box29424_14_gram15_checked : box29424_14_gram15.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram15_run box29424_14_gram15_left_eq box29424_14_gram15_right_eq box29424_14_gram16_checked box29424_14_gram19_checked

def box29424_14_gram13 : Tree 12 := .split 52 0xa186a6746174867284727062764260429132928152615061523142316021a4708140213081203210a0876174847276426042873221308320321021303210423021303210a0822130a287b76287325471b26173403240714083203210214021747042874083408420 0 8 (113401707894504) box29424_14_gram14 box29424_14_gram15
private theorem box29424_14_gram13_checked : box29424_14_gram13.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box29424_14_gram13_run box29424_14_gram13_left_eq box29424_14_gram13_right_eq box29424_14_gram14_checked box29424_14_gram15_checked

private def box29424_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram12_right.bind (run row29424Orientation.signs 4 0x4230321032412140))).map Grid.toRows)
private def box29424_14_gram22_run0 : Option (Grid 12) := box29424_14_gram22_run0Rows.map Grid.ofRows
private theorem box29424_14_gram22_run0_eq : (box29424_14_gram12_right.bind (run row29424Orientation.signs 4 0x4230321032412140)) = box29424_14_gram22_run0 := by decide +kernel

private theorem box29424_14_gram22_run : box29424_14_gram12_right.bind (run row29424Orientation.signs 4 0x4230321032412140) = box29424_14_gram22_run0 :=
  box29424_14_gram22_run0_eq

def box29424_14_gram22 : Tree 12 := .close 4 0x4230321032412140
private theorem box29424_14_gram22_checked : box29424_14_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box29424_14_gram22_run (by decide +kernel)

def box29424_14_gram12 : Tree 12 := .split 0 0x0 2 4 (-84408719050318) box29424_14_gram13 box29424_14_gram22
private theorem box29424_14_gram12_checked : box29424_14_gram12.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram12_run box29424_14_gram12_left_eq box29424_14_gram12_right_eq box29424_14_gram13_checked box29424_14_gram22_checked

def box29424_14_gram10 : Tree 12 := .split 8 0x21748472876071408062706276426042 0 8 (95048051975588) box29424_14_gram11 box29424_14_gram12
private theorem box29424_14_gram10_checked : box29424_14_gram10.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box29424_14_gram10_run box29424_14_gram10_left_eq box29424_14_gram10_right_eq box29424_14_gram11_checked box29424_14_gram12_checked

private def box29424_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_14_gram9_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_14_gram23_run0 : Option (Grid 12) := box29424_14_gram23_run0Rows.map Grid.ofRows
private theorem box29424_14_gram23_run0_eq : (box29424_14_gram9_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_14_gram23_run0 := by decide +kernel

private theorem box29424_14_gram23_run : box29424_14_gram9_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_14_gram23_run0 :=
  box29424_14_gram23_run0_eq

def box29424_14_gram23 : Tree 12 := .close 1 0x7642
private theorem box29424_14_gram23_checked : box29424_14_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box29424_14_gram23_run (by decide +kernel)

def box29424_14_gram9 : Tree 12 := .split 0 0x0 2 4 (-65865266786449) box29424_14_gram10 box29424_14_gram23
private theorem box29424_14_gram9_checked : box29424_14_gram9.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box29424_14_gram9_run box29424_14_gram9_left_eq box29424_14_gram9_right_eq box29424_14_gram10_checked box29424_14_gram23_checked

def box29424_14_gram1 : Tree 12 := .split 3 0x764060828720 2 4 (-102952171314187) box29424_14_gram2 box29424_14_gram9
theorem box29424_14_gram1_checked : box29424_14_gram1.checkToFrom row29424Orientation.signs (fun _ => false) box29424_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box29424_14_gram1_run box29424_14_gram1_left_eq box29424_14_gram1_right_eq box29424_14_gram2_checked box29424_14_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
