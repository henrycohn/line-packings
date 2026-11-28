module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box05.Bounds

/-! # Gram checks for row 22839 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22839_5_gram29_run : box22839_5_gram28_left.bind (run row22839Orientation.signs 0 0x0) = box22839_5_gram28_left :=
  run_from_zero row22839Orientation.signs 0 box22839_5_gram28_left

private def box22839_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram28_left 0 0 0 5 (163003265537630) false).map Grid.toRows)
private def box22839_5_gram29_left : Option (Grid 12) := box22839_5_gram29_leftRows.map Grid.ofRows
private theorem box22839_5_gram29_left_eq : splitChild? row22839Orientation.signs box22839_5_gram28_left 0 0 0 5 (163003265537630) false = box22839_5_gram29_left := by decide +kernel

private def box22839_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram28_left 0 0 0 5 (163003265537630) true).map Grid.toRows)
private def box22839_5_gram29_right : Option (Grid 12) := box22839_5_gram29_rightRows.map Grid.ofRows
private theorem box22839_5_gram29_right_eq : splitChild? row22839Orientation.signs box22839_5_gram28_left 0 0 0 5 (163003265537630) true = box22839_5_gram29_right := by decide +kernel

private def box22839_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram29_left.bind (run row22839Orientation.signs 23 0x50212150213032515021215021305320321050212150213032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box22839_5_gram30_run0 : Option (Grid 12) := box22839_5_gram30_run0Rows.map Grid.ofRows
private theorem box22839_5_gram30_run0_eq : (box22839_5_gram29_left.bind (run row22839Orientation.signs 23 0x50212150213032515021215021305320321050212150213032105021215021303210502121502130321050212150)) = box22839_5_gram30_run0 := by decide +kernel

private theorem box22839_5_gram30_run : box22839_5_gram29_left.bind (run row22839Orientation.signs 23 0x50212150213032515021215021305320321050212150213032105021215021303210502121502130321050212150) = box22839_5_gram30_run0 :=
  box22839_5_gram30_run0_eq

def box22839_5_gram30 : Tree 12 := .close 23 0x50212150213032515021215021305320321050212150213032105021215021303210502121502130321050212150
private theorem box22839_5_gram30_checked : box22839_5_gram30.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram30_run (by decide +kernel)

private theorem box22839_5_gram31_run : box22839_5_gram29_right.bind (run row22839Orientation.signs 0 0x0) = box22839_5_gram29_right :=
  run_from_zero row22839Orientation.signs 0 box22839_5_gram29_right

private def box22839_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram29_right 0 0 4 5 (137568341385063) false).map Grid.toRows)
private def box22839_5_gram31_left : Option (Grid 12) := box22839_5_gram31_leftRows.map Grid.ofRows
private theorem box22839_5_gram31_left_eq : splitChild? row22839Orientation.signs box22839_5_gram29_right 0 0 4 5 (137568341385063) false = box22839_5_gram31_left := by decide +kernel

private def box22839_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram29_right 0 0 4 5 (137568341385063) true).map Grid.toRows)
private def box22839_5_gram31_right : Option (Grid 12) := box22839_5_gram31_rightRows.map Grid.ofRows
private theorem box22839_5_gram31_right_eq : splitChild? row22839Orientation.signs box22839_5_gram29_right 0 0 4 5 (137568341385063) true = box22839_5_gram31_right := by decide +kernel

private def box22839_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram31_left.bind (run row22839Orientation.signs 4 0xb396635295416540))).map Grid.toRows)
private def box22839_5_gram32_run0 : Option (Grid 12) := box22839_5_gram32_run0Rows.map Grid.ofRows
private theorem box22839_5_gram32_run0_eq : (box22839_5_gram31_left.bind (run row22839Orientation.signs 4 0xb396635295416540)) = box22839_5_gram32_run0 := by decide +kernel

private theorem box22839_5_gram32_run : box22839_5_gram31_left.bind (run row22839Orientation.signs 4 0xb396635295416540) = box22839_5_gram32_run0 :=
  box22839_5_gram32_run0_eq

private def box22839_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram32_run0 0 0 0 5 (184503882058870) false).map Grid.toRows)
private def box22839_5_gram32_left : Option (Grid 12) := box22839_5_gram32_leftRows.map Grid.ofRows
private theorem box22839_5_gram32_left_eq : splitChild? row22839Orientation.signs box22839_5_gram32_run0 0 0 0 5 (184503882058870) false = box22839_5_gram32_left := by decide +kernel

private def box22839_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram32_run0 0 0 0 5 (184503882058870) true).map Grid.toRows)
private def box22839_5_gram32_right : Option (Grid 12) := box22839_5_gram32_rightRows.map Grid.ofRows
private theorem box22839_5_gram32_right_eq : splitChild? row22839Orientation.signs box22839_5_gram32_run0 0 0 0 5 (184503882058870) true = box22839_5_gram32_right := by decide +kernel

private def box22839_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram32_left.bind (run row22839Orientation.signs 27 0x8574854184bab8a4b854854184bab895b890b960b4608475b054b460b054b460b062b265b05465406490954060524051853165405310))).map Grid.toRows)
private def box22839_5_gram33_run0 : Option (Grid 12) := box22839_5_gram33_run0Rows.map Grid.ofRows
private theorem box22839_5_gram33_run0_eq : (box22839_5_gram32_left.bind (run row22839Orientation.signs 27 0x8574854184bab8a4b854854184bab895b890b960b4608475b054b460b054b460b062b265b05465406490954060524051853165405310)) = box22839_5_gram33_run0 := by decide +kernel

private theorem box22839_5_gram33_run : box22839_5_gram32_left.bind (run row22839Orientation.signs 27 0x8574854184bab8a4b854854184bab895b890b960b4608475b054b460b054b460b062b265b05465406490954060524051853165405310) = box22839_5_gram33_run0 :=
  box22839_5_gram33_run0_eq

def box22839_5_gram33 : Tree 12 := .close 27 0x8574854184bab8a4b854854184bab895b890b960b4608475b054b460b054b460b062b265b05465406490954060524051853165405310
private theorem box22839_5_gram33_checked : box22839_5_gram33.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram33_run (by decide +kernel)

private theorem box22839_5_gram34_run : box22839_5_gram32_right.bind (run row22839Orientation.signs 0 0x0) = box22839_5_gram32_right :=
  run_from_zero row22839Orientation.signs 0 box22839_5_gram32_right

private def box22839_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram32_right 0 0 4 5 (126162315185888) false).map Grid.toRows)
private def box22839_5_gram34_left : Option (Grid 12) := box22839_5_gram34_leftRows.map Grid.ofRows
private theorem box22839_5_gram34_left_eq : splitChild? row22839Orientation.signs box22839_5_gram32_right 0 0 4 5 (126162315185888) false = box22839_5_gram34_left := by decide +kernel

private def box22839_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram32_right 0 0 4 5 (126162315185888) true).map Grid.toRows)
private def box22839_5_gram34_right : Option (Grid 12) := box22839_5_gram34_rightRows.map Grid.ofRows
private theorem box22839_5_gram34_right_eq : splitChild? row22839Orientation.signs box22839_5_gram32_right 0 0 4 5 (126162315185888) true = box22839_5_gram34_right := by decide +kernel

private theorem box22839_5_gram35_run : box22839_5_gram34_left.bind (run row22839Orientation.signs 0 0x0) = box22839_5_gram34_left :=
  run_from_zero row22839Orientation.signs 0 box22839_5_gram34_left

private def box22839_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram34_left 0 0 0 5 (195254190319490) false).map Grid.toRows)
private def box22839_5_gram35_left : Option (Grid 12) := box22839_5_gram35_leftRows.map Grid.ofRows
private theorem box22839_5_gram35_left_eq : splitChild? row22839Orientation.signs box22839_5_gram34_left 0 0 0 5 (195254190319490) false = box22839_5_gram35_left := by decide +kernel

private def box22839_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram34_left 0 0 0 5 (195254190319490) true).map Grid.toRows)
private def box22839_5_gram35_right : Option (Grid 12) := box22839_5_gram35_rightRows.map Grid.ofRows
private theorem box22839_5_gram35_right_eq : splitChild? row22839Orientation.signs box22839_5_gram34_left 0 0 0 5 (195254190319490) true = box22839_5_gram35_right := by decide +kernel

private def box22839_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram35_left.bind (run row22839Orientation.signs 32 0x80438042824084bab895b960b460b9a6b054b062b460b265b054b0626540b2659853605265404253802164909540605282714351805140518531215065405310))).map Grid.toRows)
private def box22839_5_gram36_run0 : Option (Grid 12) := box22839_5_gram36_run0Rows.map Grid.ofRows
private theorem box22839_5_gram36_run0_eq : (box22839_5_gram35_left.bind (run row22839Orientation.signs 32 0x80438042824084bab895b960b460b9a6b054b062b460b265b054b0626540b2659853605265404253802164909540605282714351805140518531215065405310)) = box22839_5_gram36_run0 := by decide +kernel

private theorem box22839_5_gram36_run : box22839_5_gram35_left.bind (run row22839Orientation.signs 32 0x80438042824084bab895b960b460b9a6b054b062b460b265b054b0626540b2659853605265404253802164909540605282714351805140518531215065405310) = box22839_5_gram36_run0 :=
  box22839_5_gram36_run0_eq

def box22839_5_gram36 : Tree 12 := .close 32 0x80438042824084bab895b960b460b9a6b054b062b460b265b054b0626540b2659853605265404253802164909540605282714351805140518531215065405310
private theorem box22839_5_gram36_checked : box22839_5_gram36.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram36_run (by decide +kernel)

private def box22839_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram35_right.bind (run row22839Orientation.signs 1 0x5310))).map Grid.toRows)
private def box22839_5_gram37_run0 : Option (Grid 12) := box22839_5_gram37_run0Rows.map Grid.ofRows
private theorem box22839_5_gram37_run0_eq : (box22839_5_gram35_right.bind (run row22839Orientation.signs 1 0x5310)) = box22839_5_gram37_run0 := by decide +kernel

private theorem box22839_5_gram37_run : box22839_5_gram35_right.bind (run row22839Orientation.signs 1 0x5310) = box22839_5_gram37_run0 :=
  box22839_5_gram37_run0_eq

private def box22839_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram37_run0 0 0 4 5 (120459302086301) false).map Grid.toRows)
private def box22839_5_gram37_left : Option (Grid 12) := box22839_5_gram37_leftRows.map Grid.ofRows
private theorem box22839_5_gram37_left_eq : splitChild? row22839Orientation.signs box22839_5_gram37_run0 0 0 4 5 (120459302086301) false = box22839_5_gram37_left := by decide +kernel

private def box22839_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram37_run0 0 0 4 5 (120459302086301) true).map Grid.toRows)
private def box22839_5_gram37_right : Option (Grid 12) := box22839_5_gram37_rightRows.map Grid.ofRows
private theorem box22839_5_gram37_right_eq : splitChild? row22839Orientation.signs box22839_5_gram37_run0 0 0 4 5 (120459302086301) true = box22839_5_gram37_right := by decide +kernel

private def box22839_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram37_left.bind (run row22839Orientation.signs 2 0xb3544351))).map Grid.toRows)
private def box22839_5_gram38_run0 : Option (Grid 12) := box22839_5_gram38_run0Rows.map Grid.ofRows
private theorem box22839_5_gram38_run0_eq : (box22839_5_gram37_left.bind (run row22839Orientation.signs 2 0xb3544351)) = box22839_5_gram38_run0 := by decide +kernel

private theorem box22839_5_gram38_run : box22839_5_gram37_left.bind (run row22839Orientation.signs 2 0xb3544351) = box22839_5_gram38_run0 :=
  box22839_5_gram38_run0_eq

private def box22839_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram38_run0 0 0 0 5 (200629344449800) false).map Grid.toRows)
private def box22839_5_gram38_left : Option (Grid 12) := box22839_5_gram38_leftRows.map Grid.ofRows
private theorem box22839_5_gram38_left_eq : splitChild? row22839Orientation.signs box22839_5_gram38_run0 0 0 0 5 (200629344449800) false = box22839_5_gram38_left := by decide +kernel

private def box22839_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram38_run0 0 0 0 5 (200629344449800) true).map Grid.toRows)
private def box22839_5_gram38_right : Option (Grid 12) := box22839_5_gram38_rightRows.map Grid.ofRows
private theorem box22839_5_gram38_right_eq : splitChild? row22839Orientation.signs box22839_5_gram38_run0 0 0 0 5 (200629344449800) true = box22839_5_gram38_right := by decide +kernel

private def box22839_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram38_left.bind (run row22839Orientation.signs 21 0x84bab895b8a49853853284328271b960b4604250954084303210b9a67154b054b0434351405121505310))).map Grid.toRows)
private def box22839_5_gram39_run0 : Option (Grid 12) := box22839_5_gram39_run0Rows.map Grid.ofRows
private theorem box22839_5_gram39_run0_eq : (box22839_5_gram38_left.bind (run row22839Orientation.signs 21 0x84bab895b8a49853853284328271b960b4604250954084303210b9a67154b054b0434351405121505310)) = box22839_5_gram39_run0 := by decide +kernel

private theorem box22839_5_gram39_run : box22839_5_gram38_left.bind (run row22839Orientation.signs 21 0x84bab895b8a49853853284328271b960b4604250954084303210b9a67154b054b0434351405121505310) = box22839_5_gram39_run0 :=
  box22839_5_gram39_run0_eq

def box22839_5_gram39 : Tree 12 := .close 21 0x84bab895b8a49853853284328271b960b4604250954084303210b9a67154b054b0434351405121505310
private theorem box22839_5_gram39_checked : box22839_5_gram39.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram39_run (by decide +kernel)

private def box22839_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram38_right.bind (run row22839Orientation.signs 18 0x84bab89584328271b960b4603210b9a67154b054985342539543b0434351405121505310))).map Grid.toRows)
private def box22839_5_gram40_run0 : Option (Grid 12) := box22839_5_gram40_run0Rows.map Grid.ofRows
private theorem box22839_5_gram40_run0_eq : (box22839_5_gram38_right.bind (run row22839Orientation.signs 18 0x84bab89584328271b960b4603210b9a67154b054985342539543b0434351405121505310)) = box22839_5_gram40_run0 := by decide +kernel

private theorem box22839_5_gram40_run : box22839_5_gram38_right.bind (run row22839Orientation.signs 18 0x84bab89584328271b960b4603210b9a67154b054985342539543b0434351405121505310) = box22839_5_gram40_run0 :=
  box22839_5_gram40_run0_eq

def box22839_5_gram40 : Tree 12 := .close 18 0x84bab89584328271b960b4603210b9a67154b054985342539543b0434351405121505310
private theorem box22839_5_gram40_checked : box22839_5_gram40.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box22839_5_gram40_run (by decide +kernel)

def box22839_5_gram38 : Tree 12 := .split 2 0xb3544351 0 5 (200629344449800) box22839_5_gram39 box22839_5_gram40
private theorem box22839_5_gram38_checked : box22839_5_gram38.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box22839_5_gram38_run box22839_5_gram38_left_eq box22839_5_gram38_right_eq box22839_5_gram39_checked box22839_5_gram40_checked

private def box22839_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram37_right.bind (run row22839Orientation.signs 27 0x84328240324084bab89584328271b960b460b9a67154b054985342532153b0437532b495b35480328271954132404253914343514051))).map Grid.toRows)
private def box22839_5_gram41_run0 : Option (Grid 12) := box22839_5_gram41_run0Rows.map Grid.ofRows
private theorem box22839_5_gram41_run0_eq : (box22839_5_gram37_right.bind (run row22839Orientation.signs 27 0x84328240324084bab89584328271b960b460b9a67154b054985342532153b0437532b495b35480328271954132404253914343514051)) = box22839_5_gram41_run0 := by decide +kernel

private theorem box22839_5_gram41_run : box22839_5_gram37_right.bind (run row22839Orientation.signs 27 0x84328240324084bab89584328271b960b460b9a67154b054985342532153b0437532b495b35480328271954132404253914343514051) = box22839_5_gram41_run0 :=
  box22839_5_gram41_run0_eq

def box22839_5_gram41 : Tree 12 := .close 27 0x84328240324084bab89584328271b960b460b9a67154b054985342532153b0437532b495b35480328271954132404253914343514051
private theorem box22839_5_gram41_checked : box22839_5_gram41.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box22839_5_gram41_run (by decide +kernel)

def box22839_5_gram37 : Tree 12 := .split 1 0x5310 4 5 (120459302086301) box22839_5_gram38 box22839_5_gram41
private theorem box22839_5_gram37_checked : box22839_5_gram37.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram37_run box22839_5_gram37_left_eq box22839_5_gram37_right_eq box22839_5_gram38_checked box22839_5_gram41_checked

def box22839_5_gram35 : Tree 12 := .split 0 0x0 0 5 (195254190319490) box22839_5_gram36 box22839_5_gram37
private theorem box22839_5_gram35_checked : box22839_5_gram35.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box22839_5_gram35_run box22839_5_gram35_left_eq box22839_5_gram35_right_eq box22839_5_gram36_checked box22839_5_gram37_checked

private def box22839_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram34_right.bind (run row22839Orientation.signs 1 0xa154))).map Grid.toRows)
private def box22839_5_gram42_run0 : Option (Grid 12) := box22839_5_gram42_run0Rows.map Grid.ofRows
private theorem box22839_5_gram42_run0_eq : (box22839_5_gram34_right.bind (run row22839Orientation.signs 1 0xa154)) = box22839_5_gram42_run0 := by decide +kernel

private theorem box22839_5_gram42_run : box22839_5_gram34_right.bind (run row22839Orientation.signs 1 0xa154) = box22839_5_gram42_run0 :=
  box22839_5_gram42_run0_eq

private def box22839_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram42_run0 0 0 0 5 (195254190319490) false).map Grid.toRows)
private def box22839_5_gram42_left : Option (Grid 12) := box22839_5_gram42_leftRows.map Grid.ofRows
private theorem box22839_5_gram42_left_eq : splitChild? row22839Orientation.signs box22839_5_gram42_run0 0 0 0 5 (195254190319490) false = box22839_5_gram42_left := by decide +kernel

private def box22839_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram42_run0 0 0 0 5 (195254190319490) true).map Grid.toRows)
private def box22839_5_gram42_right : Option (Grid 12) := box22839_5_gram42_rightRows.map Grid.ofRows
private theorem box22839_5_gram42_right_eq : splitChild? row22839Orientation.signs box22839_5_gram42_run0 0 0 0 5 (195254190319490) true = box22839_5_gram42_right := by decide +kernel

private def box22839_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram42_left.bind (run row22839Orientation.signs 18 0xa5737532a0413210a398b354a3549853a743954360527351435140518531215065405310))).map Grid.toRows)
private def box22839_5_gram43_run0 : Option (Grid 12) := box22839_5_gram43_run0Rows.map Grid.ofRows
private theorem box22839_5_gram43_run0_eq : (box22839_5_gram42_left.bind (run row22839Orientation.signs 18 0xa5737532a0413210a398b354a3549853a743954360527351435140518531215065405310)) = box22839_5_gram43_run0 := by decide +kernel

private theorem box22839_5_gram43_run : box22839_5_gram42_left.bind (run row22839Orientation.signs 18 0xa5737532a0413210a398b354a3549853a743954360527351435140518531215065405310) = box22839_5_gram43_run0 :=
  box22839_5_gram43_run0_eq

private def box22839_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram43_run0 0 0 4 5 (131865328285475) false).map Grid.toRows)
private def box22839_5_gram43_left : Option (Grid 12) := box22839_5_gram43_leftRows.map Grid.ofRows
private theorem box22839_5_gram43_left_eq : splitChild? row22839Orientation.signs box22839_5_gram43_run0 0 0 4 5 (131865328285475) false = box22839_5_gram43_left := by decide +kernel

private def box22839_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram43_run0 0 0 4 5 (131865328285475) true).map Grid.toRows)
private def box22839_5_gram43_right : Option (Grid 12) := box22839_5_gram43_rightRows.map Grid.ofRows
private theorem box22839_5_gram43_right_eq : splitChild? row22839Orientation.signs box22839_5_gram43_run0 0 0 4 5 (131865328285475) true = box22839_5_gram43_right := by decide +kernel

private def box22839_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram43_left.bind (run row22839Orientation.signs 32 0x843084bab8a980a9a0b6a6b5b895b095b0a4b960b460a640a5406540b9a6b054a0839853b04380328571827195416490b460b354a3547154a0549143b043904343514051))).map Grid.toRows)
private def box22839_5_gram44_run0 : Option (Grid 12) := box22839_5_gram44_run0Rows.map Grid.ofRows
private theorem box22839_5_gram44_run0_eq : (box22839_5_gram43_left.bind (run row22839Orientation.signs 32 0x843084bab8a980a9a0b6a6b5b895b095b0a4b960b460a640a5406540b9a6b054a0839853b04380328571827195416490b460b354a3547154a0549143b043904343514051)) = box22839_5_gram44_run0 := by decide +kernel

private def box22839_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram44_run0.bind (run row22839Orientation.signs 2 0x843084ba))).map Grid.toRows)
private def box22839_5_gram44_run32 : Option (Grid 12) := box22839_5_gram44_run32Rows.map Grid.ofRows
private theorem box22839_5_gram44_run32_eq : (box22839_5_gram44_run0.bind (run row22839Orientation.signs 2 0x843084ba)) = box22839_5_gram44_run32 := by decide +kernel

private theorem box22839_5_gram44_run : box22839_5_gram43_left.bind (run row22839Orientation.signs 34 0x843084bab8a980a9a0b6a6b5b895b095b0a4b960b460a640a5406540b9a6b054a0839853b04380328571827195416490b460b354a3547154a0549143b043904343514051) = box22839_5_gram44_run32 :=
  run_from_eq row22839Orientation.signs 32 2 0x843084bab8a980a9a0b6a6b5b895b095b0a4b960b460a640a5406540b9a6b054a0839853b04380328571827195416490b460b354a3547154a0549143b043904343514051 box22839_5_gram44_run0_eq (box22839_5_gram44_run32_eq)

def box22839_5_gram44 : Tree 12 := .close 34 0x843084bab8a980a9a0b6a6b5b895b095b0a4b960b460a640a5406540b9a6b054a0839853b04380328571827195416490b460b354a3547154a0549143b043904343514051
private theorem box22839_5_gram44_checked : box22839_5_gram44.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram43_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram44_run (by decide +kernel)

private def box22839_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram43_right.bind (run row22839Orientation.signs 32 0x60baa0b6b095b0a4a083b960b460a640a398b9a68095b054a0839853b04380328571827195416490b460a398b354a3547154985395439143b043904343514051))).map Grid.toRows)
private def box22839_5_gram45_run0 : Option (Grid 12) := box22839_5_gram45_run0Rows.map Grid.ofRows
private theorem box22839_5_gram45_run0_eq : (box22839_5_gram43_right.bind (run row22839Orientation.signs 32 0x60baa0b6b095b0a4a083b960b460a640a398b9a68095b054a0839853b04380328571827195416490b460a398b354a3547154985395439143b043904343514051)) = box22839_5_gram45_run0 := by decide +kernel

private theorem box22839_5_gram45_run : box22839_5_gram43_right.bind (run row22839Orientation.signs 32 0x60baa0b6b095b0a4a083b960b460a640a398b9a68095b054a0839853b04380328571827195416490b460a398b354a3547154985395439143b043904343514051) = box22839_5_gram45_run0 :=
  box22839_5_gram45_run0_eq

def box22839_5_gram45 : Tree 12 := .close 32 0x60baa0b6b095b0a4a083b960b460a640a398b9a68095b054a0839853b04380328571827195416490b460a398b354a3547154985395439143b043904343514051
private theorem box22839_5_gram45_checked : box22839_5_gram45.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box22839_5_gram45_run (by decide +kernel)

def box22839_5_gram43 : Tree 12 := .split 18 0xa5737532a0413210a398b354a3549853a743954360527351435140518531215065405310 4 5 (131865328285475) box22839_5_gram44 box22839_5_gram45
private theorem box22839_5_gram43_checked : box22839_5_gram43.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram42_left = true :=
  Tree.checkToFrom_split_eq box22839_5_gram43_run box22839_5_gram43_left_eq box22839_5_gram43_right_eq box22839_5_gram44_checked box22839_5_gram45_checked

private def box22839_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram42_right.bind (run row22839Orientation.signs 6 0x215391438271435132505310))).map Grid.toRows)
private def box22839_5_gram46_run0 : Option (Grid 12) := box22839_5_gram46_run0Rows.map Grid.ofRows
private theorem box22839_5_gram46_run0_eq : (box22839_5_gram42_right.bind (run row22839Orientation.signs 6 0x215391438271435132505310)) = box22839_5_gram46_run0 := by decide +kernel

private theorem box22839_5_gram46_run : box22839_5_gram42_right.bind (run row22839Orientation.signs 6 0x215391438271435132505310) = box22839_5_gram46_run0 :=
  box22839_5_gram46_run0_eq

private def box22839_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram46_run0 0 0 4 5 (131865328285475) false).map Grid.toRows)
private def box22839_5_gram46_left : Option (Grid 12) := box22839_5_gram46_leftRows.map Grid.ofRows
private theorem box22839_5_gram46_left_eq : splitChild? row22839Orientation.signs box22839_5_gram46_run0 0 0 4 5 (131865328285475) false = box22839_5_gram46_left := by decide +kernel

private def box22839_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram46_run0 0 0 4 5 (131865328285475) true).map Grid.toRows)
private def box22839_5_gram46_right : Option (Grid 12) := box22839_5_gram46_rightRows.map Grid.ofRows
private theorem box22839_5_gram46_right_eq : splitChild? row22839Orientation.signs box22839_5_gram46_run0 0 0 4 5 (131865328285475) true = box22839_5_gram46_right := by decide +kernel

private def box22839_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram46_left.bind (run row22839Orientation.signs 32 0x843084bab8a980a9a0b6b895b095b0a4a0839853853280328271b960b460a640a398b9a6b054a08398532153b0438032a04164903240a398b495b354a354a154425395439043435140519541))).map Grid.toRows)
private def box22839_5_gram47_run0 : Option (Grid 12) := box22839_5_gram47_run0Rows.map Grid.ofRows
private theorem box22839_5_gram47_run0_eq : (box22839_5_gram46_left.bind (run row22839Orientation.signs 32 0x843084bab8a980a9a0b6b895b095b0a4a0839853853280328271b960b460a640a398b9a6b054a08398532153b0438032a04164903240a398b495b354a354a154425395439043435140519541)) = box22839_5_gram47_run0 := by decide +kernel

private def box22839_5_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram47_run0.bind (run row22839Orientation.signs 6 0x843084bab8a980a9a0b6b895))).map Grid.toRows)
private def box22839_5_gram47_run32 : Option (Grid 12) := box22839_5_gram47_run32Rows.map Grid.ofRows
private theorem box22839_5_gram47_run32_eq : (box22839_5_gram47_run0.bind (run row22839Orientation.signs 6 0x843084bab8a980a9a0b6b895)) = box22839_5_gram47_run32 := by decide +kernel

private theorem box22839_5_gram47_run : box22839_5_gram46_left.bind (run row22839Orientation.signs 38 0x843084bab8a980a9a0b6b895b095b0a4a0839853853280328271b960b460a640a398b9a6b054a08398532153b0438032a04164903240a398b495b354a354a154425395439043435140519541) = box22839_5_gram47_run32 :=
  run_from_eq row22839Orientation.signs 32 6 0x843084bab8a980a9a0b6b895b095b0a4a0839853853280328271b960b460a640a398b9a6b054a08398532153b0438032a04164903240a398b495b354a354a154425395439043435140519541 box22839_5_gram47_run0_eq (box22839_5_gram47_run32_eq)

def box22839_5_gram47 : Tree 12 := .close 38 0x843084bab8a980a9a0b6b895b095b0a4a0839853853280328271b960b460a640a398b9a6b054a08398532153b0438032a04164903240a398b495b354a354a154425395439043435140519541
private theorem box22839_5_gram47_checked : box22839_5_gram47.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram47_run (by decide +kernel)

private def box22839_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram46_right.bind (run row22839Orientation.signs 25 0x84bab8a9b895b960b4608430b9a6b05480939853b05260428532827164903240b495b2959253425395439043435140519541))).map Grid.toRows)
private def box22839_5_gram48_run0 : Option (Grid 12) := box22839_5_gram48_run0Rows.map Grid.ofRows
private theorem box22839_5_gram48_run0_eq : (box22839_5_gram46_right.bind (run row22839Orientation.signs 25 0x84bab8a9b895b960b4608430b9a6b05480939853b05260428532827164903240b495b2959253425395439043435140519541)) = box22839_5_gram48_run0 := by decide +kernel

private theorem box22839_5_gram48_run : box22839_5_gram46_right.bind (run row22839Orientation.signs 25 0x84bab8a9b895b960b4608430b9a6b05480939853b05260428532827164903240b495b2959253425395439043435140519541) = box22839_5_gram48_run0 :=
  box22839_5_gram48_run0_eq

def box22839_5_gram48 : Tree 12 := .close 25 0x84bab8a9b895b960b4608430b9a6b05480939853b05260428532827164903240b495b2959253425395439043435140519541
private theorem box22839_5_gram48_checked : box22839_5_gram48.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box22839_5_gram48_run (by decide +kernel)

def box22839_5_gram46 : Tree 12 := .split 6 0x215391438271435132505310 4 5 (131865328285475) box22839_5_gram47 box22839_5_gram48
private theorem box22839_5_gram46_checked : box22839_5_gram46.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram42_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram46_run box22839_5_gram46_left_eq box22839_5_gram46_right_eq box22839_5_gram47_checked box22839_5_gram48_checked

def box22839_5_gram42 : Tree 12 := .split 1 0xa154 0 5 (195254190319490) box22839_5_gram43 box22839_5_gram46
private theorem box22839_5_gram42_checked : box22839_5_gram42.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram42_run box22839_5_gram42_left_eq box22839_5_gram42_right_eq box22839_5_gram43_checked box22839_5_gram46_checked

def box22839_5_gram34 : Tree 12 := .split 0 0x0 4 5 (126162315185888) box22839_5_gram35 box22839_5_gram42
private theorem box22839_5_gram34_checked : box22839_5_gram34.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram34_run box22839_5_gram34_left_eq box22839_5_gram34_right_eq box22839_5_gram35_checked box22839_5_gram42_checked

def box22839_5_gram32 : Tree 12 := .split 4 0xb396635295416540 0 5 (184503882058870) box22839_5_gram33 box22839_5_gram34
private theorem box22839_5_gram32_checked : box22839_5_gram32.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box22839_5_gram32_run box22839_5_gram32_left_eq box22839_5_gram32_right_eq box22839_5_gram33_checked box22839_5_gram34_checked

private def box22839_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram31_right.bind (run row22839Orientation.signs 2 0x43754051))).map Grid.toRows)
private def box22839_5_gram49_run0 : Option (Grid 12) := box22839_5_gram49_run0Rows.map Grid.ofRows
private theorem box22839_5_gram49_run0_eq : (box22839_5_gram31_right.bind (run row22839Orientation.signs 2 0x43754051)) = box22839_5_gram49_run0 := by decide +kernel

private theorem box22839_5_gram49_run : box22839_5_gram31_right.bind (run row22839Orientation.signs 2 0x43754051) = box22839_5_gram49_run0 :=
  box22839_5_gram49_run0_eq

private def box22839_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram49_run0 0 0 0 5 (184503882058870) false).map Grid.toRows)
private def box22839_5_gram49_left : Option (Grid 12) := box22839_5_gram49_leftRows.map Grid.ofRows
private theorem box22839_5_gram49_left_eq : splitChild? row22839Orientation.signs box22839_5_gram49_run0 0 0 0 5 (184503882058870) false = box22839_5_gram49_left := by decide +kernel

private def box22839_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram49_run0 0 0 0 5 (184503882058870) true).map Grid.toRows)
private def box22839_5_gram49_right : Option (Grid 12) := box22839_5_gram49_rightRows.map Grid.ofRows
private theorem box22839_5_gram49_right_eq : splitChild? row22839Orientation.signs box22839_5_gram49_run0 0 0 0 5 (184503882058870) true = box22839_5_gram49_right := by decide +kernel

private def box22839_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram49_left.bind (run row22839Orientation.signs 12 0x215364904390a57391436052735143514051853165405310))).map Grid.toRows)
private def box22839_5_gram50_run0 : Option (Grid 12) := box22839_5_gram50_run0Rows.map Grid.ofRows
private theorem box22839_5_gram50_run0_eq : (box22839_5_gram49_left.bind (run row22839Orientation.signs 12 0x215364904390a57391436052735143514051853165405310)) = box22839_5_gram50_run0 := by decide +kernel

private theorem box22839_5_gram50_run : box22839_5_gram49_left.bind (run row22839Orientation.signs 12 0x215364904390a57391436052735143514051853165405310) = box22839_5_gram50_run0 :=
  box22839_5_gram50_run0_eq

private def box22839_5_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram50_run0 0 0 4 5 (148974367584237) false).map Grid.toRows)
private def box22839_5_gram50_left : Option (Grid 12) := box22839_5_gram50_leftRows.map Grid.ofRows
private theorem box22839_5_gram50_left_eq : splitChild? row22839Orientation.signs box22839_5_gram50_run0 0 0 4 5 (148974367584237) false = box22839_5_gram50_left := by decide +kernel

private def box22839_5_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram50_run0 0 0 4 5 (148974367584237) true).map Grid.toRows)
private def box22839_5_gram50_right : Option (Grid 12) := box22839_5_gram50_rightRows.map Grid.ofRows
private theorem box22839_5_gram50_right_eq : splitChild? row22839Orientation.signs box22839_5_gram50_run0 0 0 4 5 (148974367584237) true = box22839_5_gram50_right := by decide +kernel

private def box22839_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram50_left.bind (run row22839Orientation.signs 32 0x548343828541824084bab895b960b460b054b051b460b154b054b051b460b154b054b051b460b154b051b460b9a6b154b051b4608095b1549853b051b460b154b054b051b46095408475b15482534253405195413210))).map Grid.toRows)
private def box22839_5_gram51_run0 : Option (Grid 12) := box22839_5_gram51_run0Rows.map Grid.ofRows
private theorem box22839_5_gram51_run0_eq : (box22839_5_gram50_left.bind (run row22839Orientation.signs 32 0x548343828541824084bab895b960b460b054b051b460b154b054b051b460b154b054b051b460b154b051b460b9a6b154b051b4608095b1549853b051b460b154b054b051b46095408475b15482534253405195413210)) = box22839_5_gram51_run0 := by decide +kernel

private def box22839_5_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram51_run0.bind (run row22839Orientation.signs 11 0x548343828541824084bab895b960b460b054b051b460))).map Grid.toRows)
private def box22839_5_gram51_run32 : Option (Grid 12) := box22839_5_gram51_run32Rows.map Grid.ofRows
private theorem box22839_5_gram51_run32_eq : (box22839_5_gram51_run0.bind (run row22839Orientation.signs 11 0x548343828541824084bab895b960b460b054b051b460)) = box22839_5_gram51_run32 := by decide +kernel

private theorem box22839_5_gram51_run : box22839_5_gram50_left.bind (run row22839Orientation.signs 43 0x548343828541824084bab895b960b460b054b051b460b154b054b051b460b154b054b051b460b154b051b460b9a6b154b051b4608095b1549853b051b460b154b054b051b46095408475b15482534253405195413210) = box22839_5_gram51_run32 :=
  run_from_eq row22839Orientation.signs 32 11 0x548343828541824084bab895b960b460b054b051b460b154b054b051b460b154b054b051b460b154b051b460b9a6b154b051b4608095b1549853b051b460b154b054b051b46095408475b15482534253405195413210 box22839_5_gram51_run0_eq (box22839_5_gram51_run32_eq)

def box22839_5_gram51 : Tree 12 := .close 43 0x548343828541824084bab895b960b460b054b051b460b154b054b051b460b154b054b051b460b154b051b460b9a6b154b051b4608095b1549853b051b460b154b054b051b46095408475b15482534253405195413210
private theorem box22839_5_gram51_checked : box22839_5_gram51.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram50_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram51_run (by decide +kernel)

private def box22839_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram50_right.bind (run row22839Orientation.signs 32 0xa18585a4a174a154a573a7537532a7818451324085a9a398a5b6a6b5a354a1549853843065baa5b6a6b58571a640a54080a471949754a054a083975342537532654032408430a598a398a09580958475a354985342534351405195419540))).map Grid.toRows)
private def box22839_5_gram52_run0 : Option (Grid 12) := box22839_5_gram52_run0Rows.map Grid.ofRows
private theorem box22839_5_gram52_run0_eq : (box22839_5_gram50_right.bind (run row22839Orientation.signs 32 0xa18585a4a174a154a573a7537532a7818451324085a9a398a5b6a6b5a354a1549853843065baa5b6a6b58571a640a54080a471949754a054a083975342537532654032408430a598a398a09580958475a354985342534351405195419540)) = box22839_5_gram52_run0 := by decide +kernel

private def box22839_5_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram52_run0.bind (run row22839Orientation.signs 15 0xa18585a4a174a154a573a7537532a7818451324085a9a398a5b6a6b5a354))).map Grid.toRows)
private def box22839_5_gram52_run32 : Option (Grid 12) := box22839_5_gram52_run32Rows.map Grid.ofRows
private theorem box22839_5_gram52_run32_eq : (box22839_5_gram52_run0.bind (run row22839Orientation.signs 15 0xa18585a4a174a154a573a7537532a7818451324085a9a398a5b6a6b5a354)) = box22839_5_gram52_run32 := by decide +kernel

private theorem box22839_5_gram52_run : box22839_5_gram50_right.bind (run row22839Orientation.signs 47 0xa18585a4a174a154a573a7537532a7818451324085a9a398a5b6a6b5a354a1549853843065baa5b6a6b58571a640a54080a471949754a054a083975342537532654032408430a598a398a09580958475a354985342534351405195419540) = box22839_5_gram52_run32 :=
  run_from_eq row22839Orientation.signs 32 15 0xa18585a4a174a154a573a7537532a7818451324085a9a398a5b6a6b5a354a1549853843065baa5b6a6b58571a640a54080a471949754a054a083975342537532654032408430a598a398a09580958475a354985342534351405195419540 box22839_5_gram52_run0_eq (box22839_5_gram52_run32_eq)

def box22839_5_gram52 : Tree 12 := .close 47 0xa18585a4a174a154a573a7537532a7818451324085a9a398a5b6a6b5a354a1549853843065baa5b6a6b58571a640a54080a471949754a054a083975342537532654032408430a598a398a09580958475a354985342534351405195419540
private theorem box22839_5_gram52_checked : box22839_5_gram52.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram50_right = true :=
  Tree.checkToFrom_close_eq box22839_5_gram52_run (by decide +kernel)

def box22839_5_gram50 : Tree 12 := .split 12 0x215364904390a57391436052735143514051853165405310 4 5 (148974367584237) box22839_5_gram51 box22839_5_gram52
private theorem box22839_5_gram50_checked : box22839_5_gram50.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram49_left = true :=
  Tree.checkToFrom_split_eq box22839_5_gram50_run box22839_5_gram50_left_eq box22839_5_gram50_right_eq box22839_5_gram51_checked box22839_5_gram52_checked

private def box22839_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram49_right.bind (run row22839Orientation.signs 4 0x9143439043515310))).map Grid.toRows)
private def box22839_5_gram53_run0 : Option (Grid 12) := box22839_5_gram53_run0Rows.map Grid.ofRows
private theorem box22839_5_gram53_run0_eq : (box22839_5_gram49_right.bind (run row22839Orientation.signs 4 0x9143439043515310)) = box22839_5_gram53_run0 := by decide +kernel

private theorem box22839_5_gram53_run : box22839_5_gram49_right.bind (run row22839Orientation.signs 4 0x9143439043515310) = box22839_5_gram53_run0 :=
  box22839_5_gram53_run0_eq

private def box22839_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram53_run0 0 0 4 5 (148974367584237) false).map Grid.toRows)
private def box22839_5_gram53_left : Option (Grid 12) := box22839_5_gram53_leftRows.map Grid.ofRows
private theorem box22839_5_gram53_left_eq : splitChild? row22839Orientation.signs box22839_5_gram53_run0 0 0 4 5 (148974367584237) false = box22839_5_gram53_left := by decide +kernel

private def box22839_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram53_run0 0 0 4 5 (148974367584237) true).map Grid.toRows)
private def box22839_5_gram53_right : Option (Grid 12) := box22839_5_gram53_rightRows.map Grid.ofRows
private theorem box22839_5_gram53_right_eq : splitChild? row22839Orientation.signs box22839_5_gram53_run0 0 0 4 5 (148974367584237) true = box22839_5_gram53_right := by decide +kernel

private def box22839_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram53_left.bind (run row22839Orientation.signs 17 0xa0833240b9a66593809342533240a398985342539541439063403240a35442539043))).map Grid.toRows)
private def box22839_5_gram54_run0 : Option (Grid 12) := box22839_5_gram54_run0Rows.map Grid.ofRows
private theorem box22839_5_gram54_run0_eq : (box22839_5_gram53_left.bind (run row22839Orientation.signs 17 0xa0833240b9a66593809342533240a398985342539541439063403240a35442539043)) = box22839_5_gram54_run0 := by decide +kernel

private theorem box22839_5_gram54_run : box22839_5_gram53_left.bind (run row22839Orientation.signs 17 0xa0833240b9a66593809342533240a398985342539541439063403240a35442539043) = box22839_5_gram54_run0 :=
  box22839_5_gram54_run0_eq

private def box22839_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram54_run0 0 0 0 5 (195254190319490) false).map Grid.toRows)
private def box22839_5_gram54_left : Option (Grid 12) := box22839_5_gram54_leftRows.map Grid.ofRows
private theorem box22839_5_gram54_left_eq : splitChild? row22839Orientation.signs box22839_5_gram54_run0 0 0 0 5 (195254190319490) false = box22839_5_gram54_left := by decide +kernel

private def box22839_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram54_run0 0 0 0 5 (195254190319490) true).map Grid.toRows)
private def box22839_5_gram54_right : Option (Grid 12) := box22839_5_gram54_rightRows.map Grid.ofRows
private theorem box22839_5_gram54_right_eq : splitChild? row22839Orientation.signs box22839_5_gram54_run0 0 0 0 5 (195254190319490) true = box22839_5_gram54_right := by decide +kernel

private def box22839_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram54_left.bind (run row22839Orientation.signs 32 0x60b5b0a46593a083635260528051b46065ba85a9a398a5b6a6b5b095b054659398536352b052b960a640a5406340b9a6b295b095a0546593a0836352b05295416490a6409240a598a398b295a0958095a354659398539253425395439143904363526052435140515310))).map Grid.toRows)
private def box22839_5_gram55_run0 : Option (Grid 12) := box22839_5_gram55_run0Rows.map Grid.ofRows
private theorem box22839_5_gram55_run0_eq : (box22839_5_gram54_left.bind (run row22839Orientation.signs 32 0x60b5b0a46593a083635260528051b46065ba85a9a398a5b6a6b5b095b054659398536352b052b960a640a5406340b9a6b295b095a0546593a0836352b05295416490a6409240a598a398b295a0958095a354659398539253425395439143904363526052435140515310)) = box22839_5_gram55_run0 := by decide +kernel

private def box22839_5_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram55_run0.bind (run row22839Orientation.signs 21 0x60b5b0a46593a083635260528051b46065ba85a9a398a5b6a6b5b095b054659398536352b052b960a640))).map Grid.toRows)
private def box22839_5_gram55_run32 : Option (Grid 12) := box22839_5_gram55_run32Rows.map Grid.ofRows
private theorem box22839_5_gram55_run32_eq : (box22839_5_gram55_run0.bind (run row22839Orientation.signs 21 0x60b5b0a46593a083635260528051b46065ba85a9a398a5b6a6b5b095b054659398536352b052b960a640)) = box22839_5_gram55_run32 := by decide +kernel

private theorem box22839_5_gram55_run : box22839_5_gram54_left.bind (run row22839Orientation.signs 53 0x60b5b0a46593a083635260528051b46065ba85a9a398a5b6a6b5b095b054659398536352b052b960a640a5406340b9a6b295b095a0546593a0836352b05295416490a6409240a598a398b295a0958095a354659398539253425395439143904363526052435140515310) = box22839_5_gram55_run32 :=
  run_from_eq row22839Orientation.signs 32 21 0x60b5b0a46593a083635260528051b46065ba85a9a398a5b6a6b5b095b054659398536352b052b960a640a5406340b9a6b295b095a0546593a0836352b05295416490a6409240a598a398b295a0958095a354659398539253425395439143904363526052435140515310 box22839_5_gram55_run0_eq (box22839_5_gram55_run32_eq)

def box22839_5_gram55 : Tree 12 := .close 53 0x60b5b0a46593a083635260528051b46065ba85a9a398a5b6a6b5b095b054659398536352b052b960a640a5406340b9a6b295b095a0546593a0836352b05295416490a6409240a598a398b295a0958095a354659398539253425395439143904363526052435140515310
private theorem box22839_5_gram55_checked : box22839_5_gram55.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram55_run (by decide +kernel)

private def box22839_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram54_right.bind (run row22839Orientation.signs 31 0x90b5b0a4a0839043b960b460a398b095a354b054809398539543b052604285328271649043903240b495b295a09592534253215395439043435140515310))).map Grid.toRows)
private def box22839_5_gram56_run0 : Option (Grid 12) := box22839_5_gram56_run0Rows.map Grid.ofRows
private theorem box22839_5_gram56_run0_eq : (box22839_5_gram54_right.bind (run row22839Orientation.signs 31 0x90b5b0a4a0839043b960b460a398b095a354b054809398539543b052604285328271649043903240b495b295a09592534253215395439043435140515310)) = box22839_5_gram56_run0 := by decide +kernel

private theorem box22839_5_gram56_run : box22839_5_gram54_right.bind (run row22839Orientation.signs 31 0x90b5b0a4a0839043b960b460a398b095a354b054809398539543b052604285328271649043903240b495b295a09592534253215395439043435140515310) = box22839_5_gram56_run0 :=
  box22839_5_gram56_run0_eq

def box22839_5_gram56 : Tree 12 := .close 31 0x90b5b0a4a0839043b960b460a398b095a354b054809398539543b052604285328271649043903240b495b295a09592534253215395439043435140515310
private theorem box22839_5_gram56_checked : box22839_5_gram56.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box22839_5_gram56_run (by decide +kernel)

def box22839_5_gram54 : Tree 12 := .split 17 0xa0833240b9a66593809342533240a398985342539541439063403240a35442539043 0 5 (195254190319490) box22839_5_gram55 box22839_5_gram56
private theorem box22839_5_gram54_checked : box22839_5_gram54.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram53_left = true :=
  Tree.checkToFrom_split_eq box22839_5_gram54_run box22839_5_gram54_left_eq box22839_5_gram54_right_eq box22839_5_gram55_checked box22839_5_gram56_checked

private def box22839_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram53_right.bind (run row22839Orientation.signs 32 0xa5b6a6b565936352a541a64065baa198a5b6a6b56593a0839853635260428571a5419541534164904390a640a1987194a35465938093a0839853975342539143904360428571954153416490439063403240a39871949754a354809398539753425395439143904343514051a5419541))).map Grid.toRows)
private def box22839_5_gram57_run0 : Option (Grid 12) := box22839_5_gram57_run0Rows.map Grid.ofRows
private theorem box22839_5_gram57_run0_eq : (box22839_5_gram53_right.bind (run row22839Orientation.signs 32 0xa5b6a6b565936352a541a64065baa198a5b6a6b56593a0839853635260428571a5419541534164904390a640a1987194a35465938093a0839853975342539143904360428571954153416490439063403240a39871949754a354809398539753425395439143904343514051a5419541)) = box22839_5_gram57_run0 := by decide +kernel

private def box22839_5_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram57_run0.bind (run row22839Orientation.signs 24 0xa5b6a6b565936352a541a64065baa198a5b6a6b56593a0839853635260428571a5419541534164904390a640a1987194))).map Grid.toRows)
private def box22839_5_gram57_run32 : Option (Grid 12) := box22839_5_gram57_run32Rows.map Grid.ofRows
private theorem box22839_5_gram57_run32_eq : (box22839_5_gram57_run0.bind (run row22839Orientation.signs 24 0xa5b6a6b565936352a541a64065baa198a5b6a6b56593a0839853635260428571a5419541534164904390a640a1987194)) = box22839_5_gram57_run32 := by decide +kernel

private theorem box22839_5_gram57_run : box22839_5_gram53_right.bind (run row22839Orientation.signs 56 0xa5b6a6b565936352a541a64065baa198a5b6a6b56593a0839853635260428571a5419541534164904390a640a1987194a35465938093a0839853975342539143904360428571954153416490439063403240a39871949754a354809398539753425395439143904343514051a5419541) = box22839_5_gram57_run32 :=
  run_from_eq row22839Orientation.signs 32 24 0xa5b6a6b565936352a541a64065baa198a5b6a6b56593a0839853635260428571a5419541534164904390a640a1987194a35465938093a0839853975342539143904360428571954153416490439063403240a39871949754a354809398539753425395439143904343514051a5419541 box22839_5_gram57_run0_eq (box22839_5_gram57_run32_eq)

def box22839_5_gram57 : Tree 12 := .close 56 0xa5b6a6b565936352a541a64065baa198a5b6a6b56593a0839853635260428571a5419541534164904390a640a1987194a35465938093a0839853975342539143904360428571954153416490439063403240a39871949754a354809398539753425395439143904343514051a5419541
private theorem box22839_5_gram57_checked : box22839_5_gram57.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram53_right = true :=
  Tree.checkToFrom_close_eq box22839_5_gram57_run (by decide +kernel)

def box22839_5_gram53 : Tree 12 := .split 4 0x9143439043515310 4 5 (148974367584237) box22839_5_gram54 box22839_5_gram57
private theorem box22839_5_gram53_checked : box22839_5_gram53.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram49_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram53_run box22839_5_gram53_left_eq box22839_5_gram53_right_eq box22839_5_gram54_checked box22839_5_gram57_checked

def box22839_5_gram49 : Tree 12 := .split 2 0x43754051 0 5 (184503882058870) box22839_5_gram50 box22839_5_gram53
private theorem box22839_5_gram49_checked : box22839_5_gram49.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram49_run box22839_5_gram49_left_eq box22839_5_gram49_right_eq box22839_5_gram50_checked box22839_5_gram53_checked

def box22839_5_gram31 : Tree 12 := .split 0 0x0 4 5 (137568341385063) box22839_5_gram32 box22839_5_gram49
private theorem box22839_5_gram31_checked : box22839_5_gram31.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram31_run box22839_5_gram31_left_eq box22839_5_gram31_right_eq box22839_5_gram32_checked box22839_5_gram49_checked

def box22839_5_gram29 : Tree 12 := .split 0 0x0 0 5 (163003265537630) box22839_5_gram30 box22839_5_gram31
theorem box22839_5_gram29_checked : box22839_5_gram29.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box22839_5_gram29_run box22839_5_gram29_left_eq box22839_5_gram29_right_eq box22839_5_gram30_checked box22839_5_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
