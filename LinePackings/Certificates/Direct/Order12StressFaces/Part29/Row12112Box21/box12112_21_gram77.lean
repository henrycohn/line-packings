module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram76_left.bind (run row12112Orientation.signs 4 0x2130328572838632))).map Grid.toRows)
private def box12112_21_gram77_run0 : Option (Grid 12) := box12112_21_gram77_run0Rows.map Grid.ofRows
private theorem box12112_21_gram77_run0_eq : (box12112_21_gram76_left.bind (run row12112Orientation.signs 4 0x2130328572838632)) = box12112_21_gram77_run0 := by decide +kernel

private theorem box12112_21_gram77_run : box12112_21_gram76_left.bind (run row12112Orientation.signs 4 0x2130328572838632) = box12112_21_gram77_run0 :=
  box12112_21_gram77_run0_eq

private def box12112_21_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram77_run0 0 0 3 6 (-53188228579910) false).map Grid.toRows)
private def box12112_21_gram77_left : Option (Grid 12) := box12112_21_gram77_leftRows.map Grid.ofRows
private theorem box12112_21_gram77_left_eq : splitChild? row12112Orientation.signs box12112_21_gram77_run0 0 0 3 6 (-53188228579910) false = box12112_21_gram77_left := by decide +kernel

private def box12112_21_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram77_run0 0 0 3 6 (-53188228579910) true).map Grid.toRows)
private def box12112_21_gram77_right : Option (Grid 12) := box12112_21_gram77_rightRows.map Grid.ofRows
private theorem box12112_21_gram77_right_eq : splitChild? row12112Orientation.signs box12112_21_gram77_run0 0 0 3 6 (-53188228579910) true = box12112_21_gram77_right := by decide +kernel

private def box12112_21_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram77_left.bind (run row12112Orientation.signs 32 0x632121306197329691769263936271326132927121303210639886737263216363986197768386736172639821979172936261307298927692857683867372638632))).map Grid.toRows)
private def box12112_21_gram78_run0 : Option (Grid 12) := box12112_21_gram78_run0Rows.map Grid.ofRows
private theorem box12112_21_gram78_run0_eq : (box12112_21_gram77_left.bind (run row12112Orientation.signs 32 0x632121306197329691769263936271326132927121303210639886737263216363986197768386736172639821979172936261307298927692857683867372638632)) = box12112_21_gram78_run0 := by decide +kernel

private def box12112_21_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram78_run0.bind (run row12112Orientation.signs 1 0x6321))).map Grid.toRows)
private def box12112_21_gram78_run32 : Option (Grid 12) := box12112_21_gram78_run32Rows.map Grid.ofRows
private theorem box12112_21_gram78_run32_eq : (box12112_21_gram78_run0.bind (run row12112Orientation.signs 1 0x6321)) = box12112_21_gram78_run32 := by decide +kernel

private theorem box12112_21_gram78_run : box12112_21_gram77_left.bind (run row12112Orientation.signs 33 0x632121306197329691769263936271326132927121303210639886737263216363986197768386736172639821979172936261307298927692857683867372638632) = box12112_21_gram78_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x632121306197329691769263936271326132927121303210639886737263216363986197768386736172639821979172936261307298927692857683867372638632 box12112_21_gram78_run0_eq (box12112_21_gram78_run32_eq)

def box12112_21_gram78 : Tree 12 := .close 33 0x632121306197329691769263936271326132927121303210639886737263216363986197768386736172639821979172936261307298927692857683867372638632
private theorem box12112_21_gram78_checked : box12112_21_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram77_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram78_run (by decide +kernel)

private def box12112_21_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram77_right.bind (run row12112Orientation.signs 4 0x6172768372636130))).map Grid.toRows)
private def box12112_21_gram79_run0 : Option (Grid 12) := box12112_21_gram79_run0Rows.map Grid.ofRows
private theorem box12112_21_gram79_run0_eq : (box12112_21_gram77_right.bind (run row12112Orientation.signs 4 0x6172768372636130)) = box12112_21_gram79_run0 := by decide +kernel

private theorem box12112_21_gram79_run : box12112_21_gram77_right.bind (run row12112Orientation.signs 4 0x6172768372636130) = box12112_21_gram79_run0 :=
  box12112_21_gram79_run0_eq

private def box12112_21_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram79_run0 0 0 2 3 (47548255356798) false).map Grid.toRows)
private def box12112_21_gram79_left : Option (Grid 12) := box12112_21_gram79_leftRows.map Grid.ofRows
private theorem box12112_21_gram79_left_eq : splitChild? row12112Orientation.signs box12112_21_gram79_run0 0 0 2 3 (47548255356798) false = box12112_21_gram79_left := by decide +kernel

private def box12112_21_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram79_run0 0 0 2 3 (47548255356798) true).map Grid.toRows)
private def box12112_21_gram79_right : Option (Grid 12) := box12112_21_gram79_rightRows.map Grid.ofRows
private theorem box12112_21_gram79_right_eq : splitChild? row12112Orientation.signs box12112_21_gram79_run0 0 0 2 3 (47548255356798) true = box12112_21_gram79_right := by decide +kernel

private def box12112_21_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram79_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_21_gram80_run0 : Option (Grid 12) := box12112_21_gram80_run0Rows.map Grid.ofRows
private theorem box12112_21_gram80_run0_eq : (box12112_21_gram79_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_21_gram80_run0 := by decide +kernel

private theorem box12112_21_gram80_run : box12112_21_gram79_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_21_gram80_run0 :=
  box12112_21_gram80_run0_eq

private def box12112_21_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram80_run0 0 0 2 8 (-179947508414443) false).map Grid.toRows)
private def box12112_21_gram80_left : Option (Grid 12) := box12112_21_gram80_leftRows.map Grid.ofRows
private theorem box12112_21_gram80_left_eq : splitChild? row12112Orientation.signs box12112_21_gram80_run0 0 0 2 8 (-179947508414443) false = box12112_21_gram80_left := by decide +kernel

private def box12112_21_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram80_run0 0 0 2 8 (-179947508414443) true).map Grid.toRows)
private def box12112_21_gram80_right : Option (Grid 12) := box12112_21_gram80_rightRows.map Grid.ofRows
private theorem box12112_21_gram80_right_eq : splitChild? row12112Orientation.signs box12112_21_gram80_run0 0 0 2 8 (-179947508414443) true = box12112_21_gram80_right := by decide +kernel

private def box12112_21_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram80_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram81_run0 : Option (Grid 12) := box12112_21_gram81_run0Rows.map Grid.ofRows
private theorem box12112_21_gram81_run0_eq : (box12112_21_gram80_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram81_run0 := by decide +kernel

private theorem box12112_21_gram81_run : box12112_21_gram80_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram81_run0 :=
  box12112_21_gram81_run0_eq

def box12112_21_gram81 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram81_checked : box12112_21_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram80_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram81_run (by decide +kernel)

private theorem box12112_21_gram82_run : box12112_21_gram80_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram80_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram80_right

private def box12112_21_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram80_right 0 0 3 6 (-41322778275606) false).map Grid.toRows)
private def box12112_21_gram82_left : Option (Grid 12) := box12112_21_gram82_leftRows.map Grid.ofRows
private theorem box12112_21_gram82_left_eq : splitChild? row12112Orientation.signs box12112_21_gram80_right 0 0 3 6 (-41322778275606) false = box12112_21_gram82_left := by decide +kernel

private def box12112_21_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram80_right 0 0 3 6 (-41322778275606) true).map Grid.toRows)
private def box12112_21_gram82_right : Option (Grid 12) := box12112_21_gram82_rightRows.map Grid.ofRows
private theorem box12112_21_gram82_right_eq : splitChild? row12112Orientation.signs box12112_21_gram80_right 0 0 3 6 (-41322778275606) true = box12112_21_gram82_right := by decide +kernel

private def box12112_21_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram82_left.bind (run row12112Orientation.signs 4 0x9276768372638632))).map Grid.toRows)
private def box12112_21_gram83_run0 : Option (Grid 12) := box12112_21_gram83_run0Rows.map Grid.ofRows
private theorem box12112_21_gram83_run0_eq : (box12112_21_gram82_left.bind (run row12112Orientation.signs 4 0x9276768372638632)) = box12112_21_gram83_run0 := by decide +kernel

private theorem box12112_21_gram83_run : box12112_21_gram82_left.bind (run row12112Orientation.signs 4 0x9276768372638632) = box12112_21_gram83_run0 :=
  box12112_21_gram83_run0_eq

private def box12112_21_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram83_run0 0 0 2 3 (36249428774579) false).map Grid.toRows)
private def box12112_21_gram83_left : Option (Grid 12) := box12112_21_gram83_leftRows.map Grid.ofRows
private theorem box12112_21_gram83_left_eq : splitChild? row12112Orientation.signs box12112_21_gram83_run0 0 0 2 3 (36249428774579) false = box12112_21_gram83_left := by decide +kernel

private def box12112_21_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram83_run0 0 0 2 3 (36249428774579) true).map Grid.toRows)
private def box12112_21_gram83_right : Option (Grid 12) := box12112_21_gram83_rightRows.map Grid.ofRows
private theorem box12112_21_gram83_right_eq : splitChild? row12112Orientation.signs box12112_21_gram83_run0 0 0 2 3 (36249428774579) true = box12112_21_gram83_right := by decide +kernel

private def box12112_21_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram83_left.bind (run row12112Orientation.signs 32 0x32969263927132109276726321637691976132106197978391632163619791769365978371639582927197616197917693659582917265327132613292712130))).map Grid.toRows)
private def box12112_21_gram84_run0 : Option (Grid 12) := box12112_21_gram84_run0Rows.map Grid.ofRows
private theorem box12112_21_gram84_run0_eq : (box12112_21_gram83_left.bind (run row12112Orientation.signs 32 0x32969263927132109276726321637691976132106197978391632163619791769365978371639582927197616197917693659582917265327132613292712130)) = box12112_21_gram84_run0 := by decide +kernel

private theorem box12112_21_gram84_run : box12112_21_gram83_left.bind (run row12112Orientation.signs 32 0x32969263927132109276726321637691976132106197978391632163619791769365978371639582927197616197917693659582917265327132613292712130) = box12112_21_gram84_run0 :=
  box12112_21_gram84_run0_eq

def box12112_21_gram84 : Tree 12 := .close 32 0x32969263927132109276726321637691976132106197978391632163619791769365978371639582927197616197917693659582917265327132613292712130
private theorem box12112_21_gram84_checked : box12112_21_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram83_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram84_run (by decide +kernel)

private def box12112_21_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram83_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram85_run0 : Option (Grid 12) := box12112_21_gram85_run0Rows.map Grid.ofRows
private theorem box12112_21_gram85_run0_eq : (box12112_21_gram83_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram85_run0 := by decide +kernel

private theorem box12112_21_gram85_run : box12112_21_gram83_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram85_run0 :=
  box12112_21_gram85_run0_eq

def box12112_21_gram85 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram85_checked : box12112_21_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram83_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram85_run (by decide +kernel)

def box12112_21_gram83 : Tree 12 := .split 4 0x9276768372638632 2 3 (36249428774579) box12112_21_gram84 box12112_21_gram85
private theorem box12112_21_gram83_checked : box12112_21_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram82_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram83_run box12112_21_gram83_left_eq box12112_21_gram83_right_eq box12112_21_gram84_checked box12112_21_gram85_checked

private def box12112_21_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram82_right.bind (run row12112Orientation.signs 4 0x9286b37676838673))).map Grid.toRows)
private def box12112_21_gram86_run0 : Option (Grid 12) := box12112_21_gram86_run0Rows.map Grid.ofRows
private theorem box12112_21_gram86_run0_eq : (box12112_21_gram82_right.bind (run row12112Orientation.signs 4 0x9286b37676838673)) = box12112_21_gram86_run0 := by decide +kernel

private theorem box12112_21_gram86_run : box12112_21_gram82_right.bind (run row12112Orientation.signs 4 0x9286b37676838673) = box12112_21_gram86_run0 :=
  box12112_21_gram86_run0_eq

private def box12112_21_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram86_run0 0 0 2 3 (36249428774579) false).map Grid.toRows)
private def box12112_21_gram86_left : Option (Grid 12) := box12112_21_gram86_leftRows.map Grid.ofRows
private theorem box12112_21_gram86_left_eq : splitChild? row12112Orientation.signs box12112_21_gram86_run0 0 0 2 3 (36249428774579) false = box12112_21_gram86_left := by decide +kernel

private def box12112_21_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram86_run0 0 0 2 3 (36249428774579) true).map Grid.toRows)
private def box12112_21_gram86_right : Option (Grid 12) := box12112_21_gram86_rightRows.map Grid.ofRows
private theorem box12112_21_gram86_right_eq : splitChild? row12112Orientation.signs box12112_21_gram86_run0 0 0 2 3 (36249428774579) true = box12112_21_gram86_right := by decide +kernel

private def box12112_21_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram86_left.bind (run row12112Orientation.signs 23 0xb372753281969176a194b26381632163b37271326197b2769176728572837563b263917265327132613260322130))).map Grid.toRows)
private def box12112_21_gram87_run0 : Option (Grid 12) := box12112_21_gram87_run0Rows.map Grid.ofRows
private theorem box12112_21_gram87_run0_eq : (box12112_21_gram86_left.bind (run row12112Orientation.signs 23 0xb372753281969176a194b26381632163b37271326197b2769176728572837563b263917265327132613260322130)) = box12112_21_gram87_run0 := by decide +kernel

private theorem box12112_21_gram87_run : box12112_21_gram86_left.bind (run row12112Orientation.signs 23 0xb372753281969176a194b26381632163b37271326197b2769176728572837563b263917265327132613260322130) = box12112_21_gram87_run0 :=
  box12112_21_gram87_run0_eq

private def box12112_21_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram87_run0 0 0 2 8 (-171036958774307) false).map Grid.toRows)
private def box12112_21_gram87_left : Option (Grid 12) := box12112_21_gram87_leftRows.map Grid.ofRows
private theorem box12112_21_gram87_left_eq : splitChild? row12112Orientation.signs box12112_21_gram87_run0 0 0 2 8 (-171036958774307) false = box12112_21_gram87_left := by decide +kernel

private def box12112_21_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram87_run0 0 0 2 8 (-171036958774307) true).map Grid.toRows)
private def box12112_21_gram87_right : Option (Grid 12) := box12112_21_gram87_rightRows.map Grid.ofRows
private theorem box12112_21_gram87_right_eq : splitChild? row12112Orientation.signs box12112_21_gram87_run0 0 0 2 8 (-171036958774307) true = box12112_21_gram87_right := by decide +kernel

private def box12112_21_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram87_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram88_run0 : Option (Grid 12) := box12112_21_gram88_run0Rows.map Grid.ofRows
private theorem box12112_21_gram88_run0_eq : (box12112_21_gram87_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram88_run0 := by decide +kernel

private theorem box12112_21_gram88_run : box12112_21_gram87_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram88_run0 :=
  box12112_21_gram88_run0_eq

def box12112_21_gram88 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram88_checked : box12112_21_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram87_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram88_run (by decide +kernel)

private def box12112_21_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram87_right.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a342a63264324271a321432174ba42632163a25364324231a721a32143214398a3b76197917672859365978342632163a2539582a1727532b432643271329271a3414231a7214321849042104398a3b76197936590659783426321639582a17271326481408192719071436160318490431042104398619781969176728593659065978321639582753271328491408192719071603140314398619791767285936595827532653271327032849192719286a285728590655382508281328032))).map Grid.toRows)
private def box12112_21_gram89_run0 : Option (Grid 12) := box12112_21_gram89_run0Rows.map Grid.ofRows
private theorem box12112_21_gram89_run0_eq : (box12112_21_gram87_right.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a342a63264324271a321432174ba42632163a25364324231a721a32143214398a3b76197917672859365978342632163a2539582a1727532b432643271329271a3414231a7214321849042104398a3b76197936590659783426321639582a17271326481408192719071436160318490431042104398619781969176728593659065978321639582753271328491408192719071603140314398619791767285936595827532653271327032849192719286a285728590655382508281328032)) = box12112_21_gram89_run0 := by decide +kernel

private def box12112_21_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram89_run0.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a342a63264324271a321432174ba42632163a25364324231a721a32143214398a3b76197917672859365978342632163a2539582a1727532b432643271329271a3414231a7214321849042104398a3b76197936590659783426321639582a1727132648140819271907143616031849043104210439861978196917672859365))).map Grid.toRows)
private def box12112_21_gram89_run32 : Option (Grid 12) := box12112_21_gram89_run32Rows.map Grid.ofRows
private theorem box12112_21_gram89_run32_eq : (box12112_21_gram89_run0.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a342a63264324271a321432174ba42632163a25364324231a721a32143214398a3b76197917672859365978342632163a2539582a1727532b432643271329271a3414231a7214321849042104398a3b76197936590659783426321639582a1727132648140819271907143616031849043104210439861978196917672859365)) = box12112_21_gram89_run32 := by decide +kernel

private def box12112_21_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram89_run32.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a342a63264324271a321432174ba42632163a25364324231a721a32143214398a3b76197917672859365978342632163a2539582a1727532b432643271329271))).map Grid.toRows)
private def box12112_21_gram89_run64 : Option (Grid 12) := box12112_21_gram89_run64Rows.map Grid.ofRows
private theorem box12112_21_gram89_run64_eq : (box12112_21_gram89_run32.bind (run row12112Orientation.signs 32 0xa653a64343a2a372a342a63264324271a321432174ba42632163a25364324231a721a32143214398a3b76197917672859365978342632163a2539582a1727532b432643271329271)) = box12112_21_gram89_run64 := by decide +kernel

private def box12112_21_gram89_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram89_run64.bind (run row12112Orientation.signs 4 0xa653a64343a2a372))).map Grid.toRows)
private def box12112_21_gram89_run96 : Option (Grid 12) := box12112_21_gram89_run96Rows.map Grid.ofRows
private theorem box12112_21_gram89_run96_eq : (box12112_21_gram89_run64.bind (run row12112Orientation.signs 4 0xa653a64343a2a372)) = box12112_21_gram89_run96 := by decide +kernel

private theorem box12112_21_gram89_run : box12112_21_gram87_right.bind (run row12112Orientation.signs 100 0xa653a64343a2a372a342a63264324271a321432174ba42632163a25364324231a721a32143214398a3b76197917672859365978342632163a2539582a1727532b432643271329271a3414231a7214321849042104398a3b76197936590659783426321639582a17271326481408192719071436160318490431042104398619781969176728593659065978321639582753271328491408192719071603140314398619791767285936595827532653271327032849192719286a285728590655382508281328032) = box12112_21_gram89_run96 :=
  run_from_eq row12112Orientation.signs 32 68 0xa653a64343a2a372a342a63264324271a321432174ba42632163a25364324231a721a32143214398a3b76197917672859365978342632163a2539582a1727532b432643271329271a3414231a7214321849042104398a3b76197936590659783426321639582a17271326481408192719071436160318490431042104398619781969176728593659065978321639582753271328491408192719071603140314398619791767285936595827532653271327032849192719286a285728590655382508281328032 box12112_21_gram89_run0_eq (run_from_eq row12112Orientation.signs 32 36 0xa653a64343a2a372a342a63264324271a321432174ba42632163a25364324231a721a32143214398a3b76197917672859365978342632163a2539582a1727532b432643271329271a3414231a7214321849042104398a3b76197936590659783426321639582a1727132648140819271907143616031849043104210439861978196917672859365 box12112_21_gram89_run32_eq (run_from_eq row12112Orientation.signs 32 4 0xa653a64343a2a372a342a63264324271a321432174ba42632163a25364324231a721a32143214398a3b76197917672859365978342632163a2539582a1727532b432643271329271 box12112_21_gram89_run64_eq (box12112_21_gram89_run96_eq)))

def box12112_21_gram89 : Tree 12 := .close 100 0xa653a64343a2a372a342a63264324271a321432174ba42632163a25364324231a721a32143214398a3b76197917672859365978342632163a2539582a1727532b432643271329271a3414231a7214321849042104398a3b76197936590659783426321639582a17271326481408192719071436160318490431042104398619781969176728593659065978321639582753271328491408192719071603140314398619791767285936595827532653271327032849192719286a285728590655382508281328032
private theorem box12112_21_gram89_checked : box12112_21_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram87_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram89_run (by decide +kernel)

def box12112_21_gram87 : Tree 12 := .split 23 0xb372753281969176a194b26381632163b37271326197b2769176728572837563b263917265327132613260322130 2 8 (-171036958774307) box12112_21_gram88 box12112_21_gram89
private theorem box12112_21_gram87_checked : box12112_21_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram86_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram87_run box12112_21_gram87_left_eq box12112_21_gram87_right_eq box12112_21_gram88_checked box12112_21_gram89_checked

private def box12112_21_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram86_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram90_run0 : Option (Grid 12) := box12112_21_gram90_run0Rows.map Grid.ofRows
private theorem box12112_21_gram90_run0_eq : (box12112_21_gram86_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram90_run0 := by decide +kernel

private theorem box12112_21_gram90_run : box12112_21_gram86_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram90_run0 :=
  box12112_21_gram90_run0_eq

def box12112_21_gram90 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram90_checked : box12112_21_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram86_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram90_run (by decide +kernel)

def box12112_21_gram86 : Tree 12 := .split 4 0x9286b37676838673 2 3 (36249428774579) box12112_21_gram87 box12112_21_gram90
private theorem box12112_21_gram86_checked : box12112_21_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram82_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram86_run box12112_21_gram86_left_eq box12112_21_gram86_right_eq box12112_21_gram87_checked box12112_21_gram90_checked

def box12112_21_gram82 : Tree 12 := .split 0 0x0 3 6 (-41322778275606) box12112_21_gram83 box12112_21_gram86
private theorem box12112_21_gram82_checked : box12112_21_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram80_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram82_run box12112_21_gram82_left_eq box12112_21_gram82_right_eq box12112_21_gram83_checked box12112_21_gram86_checked

def box12112_21_gram80 : Tree 12 := .split 1 0x7283 2 8 (-179947508414443) box12112_21_gram81 box12112_21_gram82
private theorem box12112_21_gram80_checked : box12112_21_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram79_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram80_run box12112_21_gram80_left_eq box12112_21_gram80_right_eq box12112_21_gram81_checked box12112_21_gram82_checked

private def box12112_21_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram79_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram91_run0 : Option (Grid 12) := box12112_21_gram91_run0Rows.map Grid.ofRows
private theorem box12112_21_gram91_run0_eq : (box12112_21_gram79_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram91_run0 := by decide +kernel

private theorem box12112_21_gram91_run : box12112_21_gram79_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram91_run0 :=
  box12112_21_gram91_run0_eq

def box12112_21_gram91 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram91_checked : box12112_21_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram79_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram91_run (by decide +kernel)

def box12112_21_gram79 : Tree 12 := .split 4 0x6172768372636130 2 3 (47548255356798) box12112_21_gram80 box12112_21_gram91
private theorem box12112_21_gram79_checked : box12112_21_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram77_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram79_run box12112_21_gram79_left_eq box12112_21_gram79_right_eq box12112_21_gram80_checked box12112_21_gram91_checked

def box12112_21_gram77 : Tree 12 := .split 4 0x2130328572838632 3 6 (-53188228579910) box12112_21_gram78 box12112_21_gram79
theorem box12112_21_gram77_checked : box12112_21_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram76_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram77_run box12112_21_gram77_left_eq box12112_21_gram77_right_eq box12112_21_gram78_checked box12112_21_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
