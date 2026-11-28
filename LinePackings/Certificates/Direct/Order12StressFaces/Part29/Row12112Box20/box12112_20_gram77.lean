module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram76_left.bind (run row12112Orientation.signs 4 0x6032213032857283))).map Grid.toRows)
private def box12112_20_gram77_run0 : Option (Grid 12) := box12112_20_gram77_run0Rows.map Grid.ofRows
private theorem box12112_20_gram77_run0_eq : (box12112_20_gram76_left.bind (run row12112Orientation.signs 4 0x6032213032857283)) = box12112_20_gram77_run0 := by decide +kernel

private theorem box12112_20_gram77_run : box12112_20_gram76_left.bind (run row12112Orientation.signs 4 0x6032213032857283) = box12112_20_gram77_run0 :=
  box12112_20_gram77_run0_eq

private def box12112_20_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram77_run0 0 0 3 6 (-53692747327481) false).map Grid.toRows)
private def box12112_20_gram77_left : Option (Grid 12) := box12112_20_gram77_leftRows.map Grid.ofRows
private theorem box12112_20_gram77_left_eq : splitChild? row12112Orientation.signs box12112_20_gram77_run0 0 0 3 6 (-53692747327481) false = box12112_20_gram77_left := by decide +kernel

private def box12112_20_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram77_run0 0 0 3 6 (-53692747327481) true).map Grid.toRows)
private def box12112_20_gram77_right : Option (Grid 12) := box12112_20_gram77_rightRows.map Grid.ofRows
private theorem box12112_20_gram77_right_eq : splitChild? row12112Orientation.signs box12112_20_gram77_run0 0 0 3 6 (-53692747327481) true = box12112_20_gram77_right := by decide +kernel

private def box12112_20_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram77_left.bind (run row12112Orientation.signs 32 0x3296926393629271213032107163216361326398619776838673917261726398729821979276768386736398936595826582613072989276928576838673827372638632))).map Grid.toRows)
private def box12112_20_gram78_run0 : Option (Grid 12) := box12112_20_gram78_run0Rows.map Grid.ofRows
private theorem box12112_20_gram78_run0_eq : (box12112_20_gram77_left.bind (run row12112Orientation.signs 32 0x3296926393629271213032107163216361326398619776838673917261726398729821979276768386736398936595826582613072989276928576838673827372638632)) = box12112_20_gram78_run0 := by decide +kernel

private def box12112_20_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram78_run0.bind (run row12112Orientation.signs 2 0x32969263))).map Grid.toRows)
private def box12112_20_gram78_run32 : Option (Grid 12) := box12112_20_gram78_run32Rows.map Grid.ofRows
private theorem box12112_20_gram78_run32_eq : (box12112_20_gram78_run0.bind (run row12112Orientation.signs 2 0x32969263)) = box12112_20_gram78_run32 := by decide +kernel

private theorem box12112_20_gram78_run : box12112_20_gram77_left.bind (run row12112Orientation.signs 34 0x3296926393629271213032107163216361326398619776838673917261726398729821979276768386736398936595826582613072989276928576838673827372638632) = box12112_20_gram78_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x3296926393629271213032107163216361326398619776838673917261726398729821979276768386736398936595826582613072989276928576838673827372638632 box12112_20_gram78_run0_eq (box12112_20_gram78_run32_eq)

def box12112_20_gram78 : Tree 12 := .close 34 0x3296926393629271213032107163216361326398619776838673917261726398729821979276768386736398936595826582613072989276928576838673827372638632
private theorem box12112_20_gram78_checked : box12112_20_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram77_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram78_run (by decide +kernel)

private def box12112_20_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram77_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_20_gram79_run0 : Option (Grid 12) := box12112_20_gram79_run0Rows.map Grid.ofRows
private theorem box12112_20_gram79_run0_eq : (box12112_20_gram77_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_20_gram79_run0 := by decide +kernel

private theorem box12112_20_gram79_run : box12112_20_gram77_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_20_gram79_run0 :=
  box12112_20_gram79_run0_eq

private def box12112_20_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram79_run0 0 0 2 3 (47574847511677) false).map Grid.toRows)
private def box12112_20_gram79_left : Option (Grid 12) := box12112_20_gram79_leftRows.map Grid.ofRows
private theorem box12112_20_gram79_left_eq : splitChild? row12112Orientation.signs box12112_20_gram79_run0 0 0 2 3 (47574847511677) false = box12112_20_gram79_left := by decide +kernel

private def box12112_20_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram79_run0 0 0 2 3 (47574847511677) true).map Grid.toRows)
private def box12112_20_gram79_right : Option (Grid 12) := box12112_20_gram79_rightRows.map Grid.ofRows
private theorem box12112_20_gram79_right_eq : splitChild? row12112Orientation.signs box12112_20_gram79_run0 0 0 2 3 (47574847511677) true = box12112_20_gram79_right := by decide +kernel

private def box12112_20_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram79_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_20_gram80_run0 : Option (Grid 12) := box12112_20_gram80_run0Rows.map Grid.ofRows
private theorem box12112_20_gram80_run0_eq : (box12112_20_gram79_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_20_gram80_run0 := by decide +kernel

private theorem box12112_20_gram80_run : box12112_20_gram79_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_20_gram80_run0 :=
  box12112_20_gram80_run0_eq

private def box12112_20_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram80_run0 0 0 2 8 (-180381753194890) false).map Grid.toRows)
private def box12112_20_gram80_left : Option (Grid 12) := box12112_20_gram80_leftRows.map Grid.ofRows
private theorem box12112_20_gram80_left_eq : splitChild? row12112Orientation.signs box12112_20_gram80_run0 0 0 2 8 (-180381753194890) false = box12112_20_gram80_left := by decide +kernel

private def box12112_20_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram80_run0 0 0 2 8 (-180381753194890) true).map Grid.toRows)
private def box12112_20_gram80_right : Option (Grid 12) := box12112_20_gram80_rightRows.map Grid.ofRows
private theorem box12112_20_gram80_right_eq : splitChild? row12112Orientation.signs box12112_20_gram80_run0 0 0 2 8 (-180381753194890) true = box12112_20_gram80_right := by decide +kernel

private def box12112_20_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram80_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_20_gram81_run0 : Option (Grid 12) := box12112_20_gram81_run0Rows.map Grid.ofRows
private theorem box12112_20_gram81_run0_eq : (box12112_20_gram80_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_20_gram81_run0 := by decide +kernel

private theorem box12112_20_gram81_run : box12112_20_gram80_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_20_gram81_run0 :=
  box12112_20_gram81_run0_eq

def box12112_20_gram81 : Tree 12 := .close 1 0x8120
private theorem box12112_20_gram81_checked : box12112_20_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram80_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram81_run (by decide +kernel)

private theorem box12112_20_gram82_run : box12112_20_gram80_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram80_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram80_right

private def box12112_20_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram80_right 0 0 3 6 (-41812760623445) false).map Grid.toRows)
private def box12112_20_gram82_left : Option (Grid 12) := box12112_20_gram82_leftRows.map Grid.ofRows
private theorem box12112_20_gram82_left_eq : splitChild? row12112Orientation.signs box12112_20_gram80_right 0 0 3 6 (-41812760623445) false = box12112_20_gram82_left := by decide +kernel

private def box12112_20_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram80_right 0 0 3 6 (-41812760623445) true).map Grid.toRows)
private def box12112_20_gram82_right : Option (Grid 12) := box12112_20_gram82_rightRows.map Grid.ofRows
private theorem box12112_20_gram82_right_eq : splitChild? row12112Orientation.signs box12112_20_gram80_right 0 0 3 6 (-41812760623445) true = box12112_20_gram82_right := by decide +kernel

private def box12112_20_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram82_left.bind (run row12112Orientation.signs 5 0x92767683867372638632))).map Grid.toRows)
private def box12112_20_gram83_run0 : Option (Grid 12) := box12112_20_gram83_run0Rows.map Grid.ofRows
private theorem box12112_20_gram83_run0_eq : (box12112_20_gram82_left.bind (run row12112Orientation.signs 5 0x92767683867372638632)) = box12112_20_gram83_run0 := by decide +kernel

private theorem box12112_20_gram83_run : box12112_20_gram82_left.bind (run row12112Orientation.signs 5 0x92767683867372638632) = box12112_20_gram83_run0 :=
  box12112_20_gram83_run0_eq

private def box12112_20_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram83_run0 0 0 2 3 (35990283187963) false).map Grid.toRows)
private def box12112_20_gram83_left : Option (Grid 12) := box12112_20_gram83_leftRows.map Grid.ofRows
private theorem box12112_20_gram83_left_eq : splitChild? row12112Orientation.signs box12112_20_gram83_run0 0 0 2 3 (35990283187963) false = box12112_20_gram83_left := by decide +kernel

private def box12112_20_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram83_run0 0 0 2 3 (35990283187963) true).map Grid.toRows)
private def box12112_20_gram83_right : Option (Grid 12) := box12112_20_gram83_rightRows.map Grid.ofRows
private theorem box12112_20_gram83_right_eq : splitChild? row12112Orientation.signs box12112_20_gram83_run0 0 0 2 3 (35990283187963) true = box12112_20_gram83_right := by decide +kernel

private def box12112_20_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram83_left.bind (run row12112Orientation.signs 32 0x926392719361326163212130321061973296927697837263916371632163769192719761936161979783916371326197917693657163216395829271976161979176728391726532713261322130))).map Grid.toRows)
private def box12112_20_gram84_run0 : Option (Grid 12) := box12112_20_gram84_run0Rows.map Grid.ofRows
private theorem box12112_20_gram84_run0_eq : (box12112_20_gram83_left.bind (run row12112Orientation.signs 32 0x926392719361326163212130321061973296927697837263916371632163769192719761936161979783916371326197917693657163216395829271976161979176728391726532713261322130)) = box12112_20_gram84_run0 := by decide +kernel

private def box12112_20_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram84_run0.bind (run row12112Orientation.signs 7 0x9263927193613261632121303210))).map Grid.toRows)
private def box12112_20_gram84_run32 : Option (Grid 12) := box12112_20_gram84_run32Rows.map Grid.ofRows
private theorem box12112_20_gram84_run32_eq : (box12112_20_gram84_run0.bind (run row12112Orientation.signs 7 0x9263927193613261632121303210)) = box12112_20_gram84_run32 := by decide +kernel

private theorem box12112_20_gram84_run : box12112_20_gram83_left.bind (run row12112Orientation.signs 39 0x926392719361326163212130321061973296927697837263916371632163769192719761936161979783916371326197917693657163216395829271976161979176728391726532713261322130) = box12112_20_gram84_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x926392719361326163212130321061973296927697837263916371632163769192719761936161979783916371326197917693657163216395829271976161979176728391726532713261322130 box12112_20_gram84_run0_eq (box12112_20_gram84_run32_eq)

def box12112_20_gram84 : Tree 12 := .close 39 0x926392719361326163212130321061973296927697837263916371632163769192719761936161979783916371326197917693657163216395829271976161979176728391726532713261322130
private theorem box12112_20_gram84_checked : box12112_20_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram83_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram84_run (by decide +kernel)

private def box12112_20_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram83_right.bind (run row12112Orientation.signs 4 0x9862863292712130))).map Grid.toRows)
private def box12112_20_gram85_run0 : Option (Grid 12) := box12112_20_gram85_run0Rows.map Grid.ofRows
private theorem box12112_20_gram85_run0_eq : (box12112_20_gram83_right.bind (run row12112Orientation.signs 4 0x9862863292712130)) = box12112_20_gram85_run0 := by decide +kernel

private theorem box12112_20_gram85_run : box12112_20_gram83_right.bind (run row12112Orientation.signs 4 0x9862863292712130) = box12112_20_gram85_run0 :=
  box12112_20_gram85_run0_eq

def box12112_20_gram85 : Tree 12 := .close 4 0x9862863292712130
private theorem box12112_20_gram85_checked : box12112_20_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram83_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram85_run (by decide +kernel)

def box12112_20_gram83 : Tree 12 := .split 5 0x92767683867372638632 2 3 (35990283187963) box12112_20_gram84 box12112_20_gram85
private theorem box12112_20_gram83_checked : box12112_20_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram82_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram83_run box12112_20_gram83_left_eq box12112_20_gram83_right_eq box12112_20_gram84_checked box12112_20_gram85_checked

private def box12112_20_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram82_right.bind (run row12112Orientation.signs 6 0x728575639286768386736532))).map Grid.toRows)
private def box12112_20_gram86_run0 : Option (Grid 12) := box12112_20_gram86_run0Rows.map Grid.ofRows
private theorem box12112_20_gram86_run0_eq : (box12112_20_gram82_right.bind (run row12112Orientation.signs 6 0x728575639286768386736532)) = box12112_20_gram86_run0 := by decide +kernel

private theorem box12112_20_gram86_run : box12112_20_gram82_right.bind (run row12112Orientation.signs 6 0x728575639286768386736532) = box12112_20_gram86_run0 :=
  box12112_20_gram86_run0_eq

private def box12112_20_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram86_run0 0 0 2 3 (35990283187963) false).map Grid.toRows)
private def box12112_20_gram86_left : Option (Grid 12) := box12112_20_gram86_leftRows.map Grid.ofRows
private theorem box12112_20_gram86_left_eq : splitChild? row12112Orientation.signs box12112_20_gram86_run0 0 0 2 3 (35990283187963) false = box12112_20_gram86_left := by decide +kernel

private def box12112_20_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram86_run0 0 0 2 3 (35990283187963) true).map Grid.toRows)
private def box12112_20_gram86_right : Option (Grid 12) := box12112_20_gram86_rightRows.map Grid.ofRows
private theorem box12112_20_gram86_right_eq : splitChild? row12112Orientation.signs box12112_20_gram86_run0 0 0 2 3 (35990283187963) true = box12112_20_gram86_right := by decide +kernel

private def box12112_20_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram86_left.bind (run row12112Orientation.signs 10 0x753281636197a194713291767283917261322130))).map Grid.toRows)
private def box12112_20_gram87_run0 : Option (Grid 12) := box12112_20_gram87_run0Rows.map Grid.ofRows
private theorem box12112_20_gram87_run0_eq : (box12112_20_gram86_left.bind (run row12112Orientation.signs 10 0x753281636197a194713291767283917261322130)) = box12112_20_gram87_run0 := by decide +kernel

private theorem box12112_20_gram87_run : box12112_20_gram86_left.bind (run row12112Orientation.signs 10 0x753281636197a194713291767283917261322130) = box12112_20_gram87_run0 :=
  box12112_20_gram87_run0_eq

private def box12112_20_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram87_run0 0 0 2 8 (-171116701515967) false).map Grid.toRows)
private def box12112_20_gram87_left : Option (Grid 12) := box12112_20_gram87_leftRows.map Grid.ofRows
private theorem box12112_20_gram87_left_eq : splitChild? row12112Orientation.signs box12112_20_gram87_run0 0 0 2 8 (-171116701515967) false = box12112_20_gram87_left := by decide +kernel

private def box12112_20_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram87_run0 0 0 2 8 (-171116701515967) true).map Grid.toRows)
private def box12112_20_gram87_right : Option (Grid 12) := box12112_20_gram87_rightRows.map Grid.ofRows
private theorem box12112_20_gram87_right_eq : splitChild? row12112Orientation.signs box12112_20_gram87_run0 0 0 2 8 (-171116701515967) true = box12112_20_gram87_right := by decide +kernel

private def box12112_20_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram87_left.bind (run row12112Orientation.signs 1 0x5283))).map Grid.toRows)
private def box12112_20_gram88_run0 : Option (Grid 12) := box12112_20_gram88_run0Rows.map Grid.ofRows
private theorem box12112_20_gram88_run0_eq : (box12112_20_gram87_left.bind (run row12112Orientation.signs 1 0x5283)) = box12112_20_gram88_run0 := by decide +kernel

private theorem box12112_20_gram88_run : box12112_20_gram87_left.bind (run row12112Orientation.signs 1 0x5283) = box12112_20_gram88_run0 :=
  box12112_20_gram88_run0_eq

def box12112_20_gram88 : Tree 12 := .close 1 0x5283
private theorem box12112_20_gram88_checked : box12112_20_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram87_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram88_run (by decide +kernel)

private def box12112_20_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram87_right.bind (run row12112Orientation.signs 32 0x40818491907181969176978361979365906597839582813271327032927160314031439893659783216395828491439192716197917672859365958275326532713292719286a28572855382508281328032))).map Grid.toRows)
private def box12112_20_gram89_run0 : Option (Grid 12) := box12112_20_gram89_run0Rows.map Grid.ofRows
private theorem box12112_20_gram89_run0_eq : (box12112_20_gram87_right.bind (run row12112Orientation.signs 32 0x40818491907181969176978361979365906597839582813271327032927160314031439893659783216395828491439192716197917672859365958275326532713292719286a28572855382508281328032)) = box12112_20_gram89_run0 := by decide +kernel

private def box12112_20_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram89_run0.bind (run row12112Orientation.signs 9 0x408184919071819691769783619793659065))).map Grid.toRows)
private def box12112_20_gram89_run32 : Option (Grid 12) := box12112_20_gram89_run32Rows.map Grid.ofRows
private theorem box12112_20_gram89_run32_eq : (box12112_20_gram89_run0.bind (run row12112Orientation.signs 9 0x408184919071819691769783619793659065)) = box12112_20_gram89_run32 := by decide +kernel

private theorem box12112_20_gram89_run : box12112_20_gram87_right.bind (run row12112Orientation.signs 41 0x40818491907181969176978361979365906597839582813271327032927160314031439893659783216395828491439192716197917672859365958275326532713292719286a28572855382508281328032) = box12112_20_gram89_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x40818491907181969176978361979365906597839582813271327032927160314031439893659783216395828491439192716197917672859365958275326532713292719286a28572855382508281328032 box12112_20_gram89_run0_eq (box12112_20_gram89_run32_eq)

private def box12112_20_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram89_run32 0 0 3 6 (-35872767271427) false).map Grid.toRows)
private def box12112_20_gram89_left : Option (Grid 12) := box12112_20_gram89_leftRows.map Grid.ofRows
private theorem box12112_20_gram89_left_eq : splitChild? row12112Orientation.signs box12112_20_gram89_run32 0 0 3 6 (-35872767271427) false = box12112_20_gram89_left := by decide +kernel

private def box12112_20_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram89_run32 0 0 3 6 (-35872767271427) true).map Grid.toRows)
private def box12112_20_gram89_right : Option (Grid 12) := box12112_20_gram89_rightRows.map Grid.ofRows
private theorem box12112_20_gram89_right_eq : splitChild? row12112Orientation.signs box12112_20_gram89_run32 0 0 3 6 (-35872767271427) true = box12112_20_gram89_right := by decide +kernel

private def box12112_20_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram89_left.bind (run row12112Orientation.signs 32 0xa174a1647483a1637163a653a643a372a342a63264324231a721a3214321849074ba43985396728593659065a194a9647583956342632163a653a253a1726532b43240814361a34164314231a721432184904398a3b761975396819693659783426371632163a2539582b3729062649164814081927190714361a3416031a721849042104398a3b7619781969286b376b27691769365906576838673b263a1725062863265326132603243614310))).map Grid.toRows)
private def box12112_20_gram90_run0 : Option (Grid 12) := box12112_20_gram90_run0Rows.map Grid.ofRows
private theorem box12112_20_gram90_run0_eq : (box12112_20_gram89_left.bind (run row12112Orientation.signs 32 0xa174a1647483a1637163a653a643a372a342a63264324231a721a3214321849074ba43985396728593659065a194a9647583956342632163a653a253a1726532b43240814361a34164314231a721432184904398a3b761975396819693659783426371632163a2539582b3729062649164814081927190714361a3416031a721849042104398a3b7619781969286b376b27691769365906576838673b263a1725062863265326132603243614310)) = box12112_20_gram90_run0 := by decide +kernel

private def box12112_20_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram90_run0.bind (run row12112Orientation.signs 32 0xa174a1647483a1637163a653a643a372a342a63264324231a721a3214321849074ba43985396728593659065a194a9647583956342632163a653a253a1726532b43240814361a34164314231a721432184904398a3b761975396819693659783426371632163a2539582b3729062))).map Grid.toRows)
private def box12112_20_gram90_run32 : Option (Grid 12) := box12112_20_gram90_run32Rows.map Grid.ofRows
private theorem box12112_20_gram90_run32_eq : (box12112_20_gram90_run0.bind (run row12112Orientation.signs 32 0xa174a1647483a1637163a653a643a372a342a63264324231a721a3214321849074ba43985396728593659065a194a9647583956342632163a653a253a1726532b43240814361a34164314231a721432184904398a3b761975396819693659783426371632163a2539582b3729062)) = box12112_20_gram90_run32 := by decide +kernel

private def box12112_20_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram90_run32.bind (run row12112Orientation.signs 23 0xa174a1647483a1637163a653a643a372a342a63264324231a721a3214321849074ba43985396728593659065a194))).map Grid.toRows)
private def box12112_20_gram90_run64 : Option (Grid 12) := box12112_20_gram90_run64Rows.map Grid.ofRows
private theorem box12112_20_gram90_run64_eq : (box12112_20_gram90_run32.bind (run row12112Orientation.signs 23 0xa174a1647483a1637163a653a643a372a342a63264324231a721a3214321849074ba43985396728593659065a194)) = box12112_20_gram90_run64 := by decide +kernel

private theorem box12112_20_gram90_run : box12112_20_gram89_left.bind (run row12112Orientation.signs 87 0xa174a1647483a1637163a653a643a372a342a63264324231a721a3214321849074ba43985396728593659065a194a9647583956342632163a653a253a1726532b43240814361a34164314231a721432184904398a3b761975396819693659783426371632163a2539582b3729062649164814081927190714361a3416031a721849042104398a3b7619781969286b376b27691769365906576838673b263a1725062863265326132603243614310) = box12112_20_gram90_run64 :=
  run_from_eq row12112Orientation.signs 32 55 0xa174a1647483a1637163a653a643a372a342a63264324231a721a3214321849074ba43985396728593659065a194a9647583956342632163a653a253a1726532b43240814361a34164314231a721432184904398a3b761975396819693659783426371632163a2539582b3729062649164814081927190714361a3416031a721849042104398a3b7619781969286b376b27691769365906576838673b263a1725062863265326132603243614310 box12112_20_gram90_run0_eq (run_from_eq row12112Orientation.signs 32 23 0xa174a1647483a1637163a653a643a372a342a63264324231a721a3214321849074ba43985396728593659065a194a9647583956342632163a653a253a1726532b43240814361a34164314231a721432184904398a3b761975396819693659783426371632163a2539582b3729062 box12112_20_gram90_run32_eq (box12112_20_gram90_run64_eq))

def box12112_20_gram90 : Tree 12 := .close 87 0xa174a1647483a1637163a653a643a372a342a63264324231a721a3214321849074ba43985396728593659065a194a9647583956342632163a653a253a1726532b43240814361a34164314231a721432184904398a3b761975396819693659783426371632163a2539582b3729062649164814081927190714361a3416031a721849042104398a3b7619781969286b376b27691769365906576838673b263a1725062863265326132603243614310
private theorem box12112_20_gram90_checked : box12112_20_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram89_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram90_run (by decide +kernel)

private def box12112_20_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram89_right.bind (run row12112Orientation.signs 32 0x72a442a34263a253a3724372a742a342743264324271432174ba439842632163a253b4326432a3414231a721432184904398a3b7619793659783b263426371632163a2539582a1726481408192714361a341a7218490648042104398a3b761978196917672859365906597837563716321639582b372a17284914081927190714361619781969286b3769176936576838673b263816350626532613260314310))).map Grid.toRows)
private def box12112_20_gram91_run0 : Option (Grid 12) := box12112_20_gram91_run0Rows.map Grid.ofRows
private theorem box12112_20_gram91_run0_eq : (box12112_20_gram89_right.bind (run row12112Orientation.signs 32 0x72a442a34263a253a3724372a742a342743264324271432174ba439842632163a253b4326432a3414231a721432184904398a3b7619793659783b263426371632163a2539582a1726481408192714361a341a7218490648042104398a3b761978196917672859365906597837563716321639582b372a17284914081927190714361619781969286b3769176936576838673b263816350626532613260314310)) = box12112_20_gram91_run0 := by decide +kernel

private def box12112_20_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram91_run0.bind (run row12112Orientation.signs 32 0x72a442a34263a253a3724372a742a342743264324271432174ba439842632163a253b4326432a3414231a721432184904398a3b7619793659783b263426371632163a2539582a1726481408192714361a341a7218490648042104398a3b76197))).map Grid.toRows)
private def box12112_20_gram91_run32 : Option (Grid 12) := box12112_20_gram91_run32Rows.map Grid.ofRows
private theorem box12112_20_gram91_run32_eq : (box12112_20_gram91_run0.bind (run row12112Orientation.signs 32 0x72a442a34263a253a3724372a742a342743264324271432174ba439842632163a253b4326432a3414231a721432184904398a3b7619793659783b263426371632163a2539582a1726481408192714361a341a7218490648042104398a3b76197)) = box12112_20_gram91_run32 := by decide +kernel

private def box12112_20_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram91_run32.bind (run row12112Orientation.signs 16 0x72a442a34263a253a3724372a742a342743264324271432174ba439842632163))).map Grid.toRows)
private def box12112_20_gram91_run64 : Option (Grid 12) := box12112_20_gram91_run64Rows.map Grid.ofRows
private theorem box12112_20_gram91_run64_eq : (box12112_20_gram91_run32.bind (run row12112Orientation.signs 16 0x72a442a34263a253a3724372a742a342743264324271432174ba439842632163)) = box12112_20_gram91_run64 := by decide +kernel

private theorem box12112_20_gram91_run : box12112_20_gram89_right.bind (run row12112Orientation.signs 80 0x72a442a34263a253a3724372a742a342743264324271432174ba439842632163a253b4326432a3414231a721432184904398a3b7619793659783b263426371632163a2539582a1726481408192714361a341a7218490648042104398a3b761978196917672859365906597837563716321639582b372a17284914081927190714361619781969286b3769176936576838673b263816350626532613260314310) = box12112_20_gram91_run64 :=
  run_from_eq row12112Orientation.signs 32 48 0x72a442a34263a253a3724372a742a342743264324271432174ba439842632163a253b4326432a3414231a721432184904398a3b7619793659783b263426371632163a2539582a1726481408192714361a341a7218490648042104398a3b761978196917672859365906597837563716321639582b372a17284914081927190714361619781969286b3769176936576838673b263816350626532613260314310 box12112_20_gram91_run0_eq (run_from_eq row12112Orientation.signs 32 16 0x72a442a34263a253a3724372a742a342743264324271432174ba439842632163a253b4326432a3414231a721432184904398a3b7619793659783b263426371632163a2539582a1726481408192714361a341a7218490648042104398a3b76197 box12112_20_gram91_run32_eq (box12112_20_gram91_run64_eq))

def box12112_20_gram91 : Tree 12 := .close 80 0x72a442a34263a253a3724372a742a342743264324271432174ba439842632163a253b4326432a3414231a721432184904398a3b7619793659783b263426371632163a2539582a1726481408192714361a341a7218490648042104398a3b761978196917672859365906597837563716321639582b372a17284914081927190714361619781969286b3769176936576838673b263816350626532613260314310
private theorem box12112_20_gram91_checked : box12112_20_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram89_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram91_run (by decide +kernel)

def box12112_20_gram89 : Tree 12 := .split 41 0x40818491907181969176978361979365906597839582813271327032927160314031439893659783216395828491439192716197917672859365958275326532713292719286a28572855382508281328032 3 6 (-35872767271427) box12112_20_gram90 box12112_20_gram91
private theorem box12112_20_gram89_checked : box12112_20_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram87_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram89_run box12112_20_gram89_left_eq box12112_20_gram89_right_eq box12112_20_gram90_checked box12112_20_gram91_checked

def box12112_20_gram87 : Tree 12 := .split 10 0x753281636197a194713291767283917261322130 2 8 (-171116701515967) box12112_20_gram88 box12112_20_gram89
private theorem box12112_20_gram87_checked : box12112_20_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram86_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram87_run box12112_20_gram87_left_eq box12112_20_gram87_right_eq box12112_20_gram88_checked box12112_20_gram89_checked

private def box12112_20_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram86_right.bind (run row12112Orientation.signs 5 0x91839362813292712130))).map Grid.toRows)
private def box12112_20_gram92_run0 : Option (Grid 12) := box12112_20_gram92_run0Rows.map Grid.ofRows
private theorem box12112_20_gram92_run0_eq : (box12112_20_gram86_right.bind (run row12112Orientation.signs 5 0x91839362813292712130)) = box12112_20_gram92_run0 := by decide +kernel

private theorem box12112_20_gram92_run : box12112_20_gram86_right.bind (run row12112Orientation.signs 5 0x91839362813292712130) = box12112_20_gram92_run0 :=
  box12112_20_gram92_run0_eq

def box12112_20_gram92 : Tree 12 := .close 5 0x91839362813292712130
private theorem box12112_20_gram92_checked : box12112_20_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram86_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram92_run (by decide +kernel)

def box12112_20_gram86 : Tree 12 := .split 6 0x728575639286768386736532 2 3 (35990283187963) box12112_20_gram87 box12112_20_gram92
private theorem box12112_20_gram86_checked : box12112_20_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram82_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram86_run box12112_20_gram86_left_eq box12112_20_gram86_right_eq box12112_20_gram87_checked box12112_20_gram92_checked

def box12112_20_gram82 : Tree 12 := .split 0 0x0 3 6 (-41812760623445) box12112_20_gram83 box12112_20_gram86
private theorem box12112_20_gram82_checked : box12112_20_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram80_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram82_run box12112_20_gram82_left_eq box12112_20_gram82_right_eq box12112_20_gram83_checked box12112_20_gram86_checked

def box12112_20_gram80 : Tree 12 := .split 2 0x72838632 2 8 (-180381753194890) box12112_20_gram81 box12112_20_gram82
private theorem box12112_20_gram80_checked : box12112_20_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram79_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram80_run box12112_20_gram80_left_eq box12112_20_gram80_right_eq box12112_20_gram81_checked box12112_20_gram82_checked

private def box12112_20_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram79_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram93_run0 : Option (Grid 12) := box12112_20_gram93_run0Rows.map Grid.ofRows
private theorem box12112_20_gram93_run0_eq : (box12112_20_gram79_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram93_run0 := by decide +kernel

private theorem box12112_20_gram93_run : box12112_20_gram79_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram93_run0 :=
  box12112_20_gram93_run0_eq

def box12112_20_gram93 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram93_checked : box12112_20_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram79_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram93_run (by decide +kernel)

def box12112_20_gram79 : Tree 12 := .split 1 0x6130 2 3 (47574847511677) box12112_20_gram80 box12112_20_gram93
private theorem box12112_20_gram79_checked : box12112_20_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram77_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram79_run box12112_20_gram79_left_eq box12112_20_gram79_right_eq box12112_20_gram80_checked box12112_20_gram93_checked

def box12112_20_gram77 : Tree 12 := .split 4 0x6032213032857283 3 6 (-53692747327481) box12112_20_gram78 box12112_20_gram79
theorem box12112_20_gram77_checked : box12112_20_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram76_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram77_run box12112_20_gram77_left_eq box12112_20_gram77_right_eq box12112_20_gram78_checked box12112_20_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
