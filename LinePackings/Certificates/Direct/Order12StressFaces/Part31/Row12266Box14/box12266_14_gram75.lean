module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box14.Bounds

/-! # Gram checks for row 12266 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12266_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram1_right.bind (run row12266Orientation.signs 3 0x42a67496a964))).map Grid.toRows)
private def box12266_14_gram75_run0 : Option (Grid 12) := box12266_14_gram75_run0Rows.map Grid.ofRows
private theorem box12266_14_gram75_run0_eq : (box12266_14_gram1_right.bind (run row12266Orientation.signs 3 0x42a67496a964)) = box12266_14_gram75_run0 := by decide +kernel

private theorem box12266_14_gram75_run : box12266_14_gram1_right.bind (run row12266Orientation.signs 3 0x42a67496a964) = box12266_14_gram75_run0 :=
  box12266_14_gram75_run0_eq

private def box12266_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram75_run0 0 0 3 6 (115280204358797) false).map Grid.toRows)
private def box12266_14_gram75_left : Option (Grid 12) := box12266_14_gram75_leftRows.map Grid.ofRows
private theorem box12266_14_gram75_left_eq : splitChild? row12266Orientation.signs box12266_14_gram75_run0 0 0 3 6 (115280204358797) false = box12266_14_gram75_left := by decide +kernel

private def box12266_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram75_run0 0 0 3 6 (115280204358797) true).map Grid.toRows)
private def box12266_14_gram75_right : Option (Grid 12) := box12266_14_gram75_rightRows.map Grid.ofRows
private theorem box12266_14_gram75_right_eq : splitChild? row12266Orientation.signs box12266_14_gram75_run0 0 0 3 6 (115280204358797) true = box12266_14_gram75_right := by decide +kernel

private def box12266_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram75_left.bind (run row12266Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12266_14_gram76_run0 : Option (Grid 12) := box12266_14_gram76_run0Rows.map Grid.ofRows
private theorem box12266_14_gram76_run0_eq : (box12266_14_gram75_left.bind (run row12266Orientation.signs 1 0x6173)) = box12266_14_gram76_run0 := by decide +kernel

private theorem box12266_14_gram76_run : box12266_14_gram75_left.bind (run row12266Orientation.signs 1 0x6173) = box12266_14_gram76_run0 :=
  box12266_14_gram76_run0_eq

private def box12266_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram76_run0 0 0 3 4 (73916127129659) false).map Grid.toRows)
private def box12266_14_gram76_left : Option (Grid 12) := box12266_14_gram76_leftRows.map Grid.ofRows
private theorem box12266_14_gram76_left_eq : splitChild? row12266Orientation.signs box12266_14_gram76_run0 0 0 3 4 (73916127129659) false = box12266_14_gram76_left := by decide +kernel

private def box12266_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram76_run0 0 0 3 4 (73916127129659) true).map Grid.toRows)
private def box12266_14_gram76_right : Option (Grid 12) := box12266_14_gram76_rightRows.map Grid.ofRows
private theorem box12266_14_gram76_right_eq : splitChild? row12266Orientation.signs box12266_14_gram76_run0 0 0 3 4 (73916127129659) true = box12266_14_gram76_right := by decide +kernel

private def box12266_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram76_left.bind (run row12266Orientation.signs 3 0xa79474314031))).map Grid.toRows)
private def box12266_14_gram77_run0 : Option (Grid 12) := box12266_14_gram77_run0Rows.map Grid.ofRows
private theorem box12266_14_gram77_run0_eq : (box12266_14_gram76_left.bind (run row12266Orientation.signs 3 0xa79474314031)) = box12266_14_gram77_run0 := by decide +kernel

private theorem box12266_14_gram77_run : box12266_14_gram76_left.bind (run row12266Orientation.signs 3 0xa79474314031) = box12266_14_gram77_run0 :=
  box12266_14_gram77_run0_eq

private def box12266_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram77_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box12266_14_gram77_left : Option (Grid 12) := box12266_14_gram77_leftRows.map Grid.ofRows
private theorem box12266_14_gram77_left_eq : splitChild? row12266Orientation.signs box12266_14_gram77_run0 0 0 4 6 (-73916127129659) false = box12266_14_gram77_left := by decide +kernel

private def box12266_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram77_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box12266_14_gram77_right : Option (Grid 12) := box12266_14_gram77_rightRows.map Grid.ofRows
private theorem box12266_14_gram77_right_eq : splitChild? row12266Orientation.signs box12266_14_gram77_run0 0 0 4 6 (-73916127129659) true = box12266_14_gram77_right := by decide +kernel

private def box12266_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram77_left.bind (run row12266Orientation.signs 24 0x9430431093a6a376a39463944093407370634391903160316394619491749143934174a6a794917474a691a4a194a964))).map Grid.toRows)
private def box12266_14_gram78_run0 : Option (Grid 12) := box12266_14_gram78_run0Rows.map Grid.ofRows
private theorem box12266_14_gram78_run0_eq : (box12266_14_gram77_left.bind (run row12266Orientation.signs 24 0x9430431093a6a376a39463944093407370634391903160316394619491749143934174a6a794917474a691a4a194a964)) = box12266_14_gram78_run0 := by decide +kernel

private theorem box12266_14_gram78_run : box12266_14_gram77_left.bind (run row12266Orientation.signs 24 0x9430431093a6a376a39463944093407370634391903160316394619491749143934174a6a794917474a691a4a194a964) = box12266_14_gram78_run0 :=
  box12266_14_gram78_run0_eq

def box12266_14_gram78 : Tree 12 := .close 24 0x9430431093a6a376a39463944093407370634391903160316394619491749143934174a6a794917474a691a4a194a964
private theorem box12266_14_gram78_checked : box12266_14_gram78.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram77_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram78_run (by decide +kernel)

private def box12266_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram77_right.bind (run row12266Orientation.signs 4 0x6073704374966043))).map Grid.toRows)
private def box12266_14_gram79_run0 : Option (Grid 12) := box12266_14_gram79_run0Rows.map Grid.ofRows
private theorem box12266_14_gram79_run0_eq : (box12266_14_gram77_right.bind (run row12266Orientation.signs 4 0x6073704374966043)) = box12266_14_gram79_run0 := by decide +kernel

private theorem box12266_14_gram79_run : box12266_14_gram77_right.bind (run row12266Orientation.signs 4 0x6073704374966043) = box12266_14_gram79_run0 :=
  box12266_14_gram79_run0_eq

def box12266_14_gram79 : Tree 12 := .close 4 0x6073704374966043
private theorem box12266_14_gram79_checked : box12266_14_gram79.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram79_run (by decide +kernel)

def box12266_14_gram77 : Tree 12 := .split 3 0xa79474314031 4 6 (-73916127129659) box12266_14_gram78 box12266_14_gram79
private theorem box12266_14_gram77_checked : box12266_14_gram77.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram77_run box12266_14_gram77_left_eq box12266_14_gram77_right_eq box12266_14_gram78_checked box12266_14_gram79_checked

private def box12266_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram76_right.bind (run row12266Orientation.signs 2 0x60434031))).map Grid.toRows)
private def box12266_14_gram80_run0 : Option (Grid 12) := box12266_14_gram80_run0Rows.map Grid.ofRows
private theorem box12266_14_gram80_run0_eq : (box12266_14_gram76_right.bind (run row12266Orientation.signs 2 0x60434031)) = box12266_14_gram80_run0 := by decide +kernel

private theorem box12266_14_gram80_run : box12266_14_gram76_right.bind (run row12266Orientation.signs 2 0x60434031) = box12266_14_gram80_run0 :=
  box12266_14_gram80_run0_eq

private def box12266_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram80_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box12266_14_gram80_left : Option (Grid 12) := box12266_14_gram80_leftRows.map Grid.ofRows
private theorem box12266_14_gram80_left_eq : splitChild? row12266Orientation.signs box12266_14_gram80_run0 0 0 4 6 (-73916127129659) false = box12266_14_gram80_left := by decide +kernel

private def box12266_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram80_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box12266_14_gram80_right : Option (Grid 12) := box12266_14_gram80_rightRows.map Grid.ofRows
private theorem box12266_14_gram80_right_eq : splitChild? row12266Orientation.signs box12266_14_gram80_run0 0 0 4 6 (-73916127129659) true = box12266_14_gram80_right := by decide +kernel

private def box12266_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram80_left.bind (run row12266Orientation.signs 6 0x213032404210213032404210))).map Grid.toRows)
private def box12266_14_gram81_run0 : Option (Grid 12) := box12266_14_gram81_run0Rows.map Grid.ofRows
private theorem box12266_14_gram81_run0_eq : (box12266_14_gram80_left.bind (run row12266Orientation.signs 6 0x213032404210213032404210)) = box12266_14_gram81_run0 := by decide +kernel

private theorem box12266_14_gram81_run : box12266_14_gram80_left.bind (run row12266Orientation.signs 6 0x213032404210213032404210) = box12266_14_gram81_run0 :=
  box12266_14_gram81_run0_eq

private def box12266_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram81_run0 0 0 3 6 (72029283308753) false).map Grid.toRows)
private def box12266_14_gram81_left : Option (Grid 12) := box12266_14_gram81_leftRows.map Grid.ofRows
private theorem box12266_14_gram81_left_eq : splitChild? row12266Orientation.signs box12266_14_gram81_run0 0 0 3 6 (72029283308753) false = box12266_14_gram81_left := by decide +kernel

private def box12266_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram81_run0 0 0 3 6 (72029283308753) true).map Grid.toRows)
private def box12266_14_gram81_right : Option (Grid 12) := box12266_14_gram81_rightRows.map Grid.ofRows
private theorem box12266_14_gram81_right_eq : splitChild? row12266Orientation.signs box12266_14_gram81_run0 0 0 3 6 (72029283308753) true = box12266_14_gram81_right := by decide +kernel

private def box12266_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram81_left.bind (run row12266Orientation.signs 8 0x64324231634032402140432042636032))).map Grid.toRows)
private def box12266_14_gram82_run0 : Option (Grid 12) := box12266_14_gram82_run0Rows.map Grid.ofRows
private theorem box12266_14_gram82_run0_eq : (box12266_14_gram81_left.bind (run row12266Orientation.signs 8 0x64324231634032402140432042636032)) = box12266_14_gram82_run0 := by decide +kernel

private theorem box12266_14_gram82_run : box12266_14_gram81_left.bind (run row12266Orientation.signs 8 0x64324231634032402140432042636032) = box12266_14_gram82_run0 :=
  box12266_14_gram82_run0_eq

def box12266_14_gram82 : Tree 12 := .close 8 0x64324231634032402140432042636032
private theorem box12266_14_gram82_checked : box12266_14_gram82.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram81_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram82_run (by decide +kernel)

private def box12266_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram81_right.bind (run row12266Orientation.signs 19 0x72414231742121303210217472634263423142a0324074a6a04242a0a076a794743070636043))).map Grid.toRows)
private def box12266_14_gram83_run0 : Option (Grid 12) := box12266_14_gram83_run0Rows.map Grid.ofRows
private theorem box12266_14_gram83_run0_eq : (box12266_14_gram81_right.bind (run row12266Orientation.signs 19 0x72414231742121303210217472634263423142a0324074a6a04242a0a076a794743070636043)) = box12266_14_gram83_run0 := by decide +kernel

private theorem box12266_14_gram83_run : box12266_14_gram81_right.bind (run row12266Orientation.signs 19 0x72414231742121303210217472634263423142a0324074a6a04242a0a076a794743070636043) = box12266_14_gram83_run0 :=
  box12266_14_gram83_run0_eq

def box12266_14_gram83 : Tree 12 := .close 19 0x72414231742121303210217472634263423142a0324074a6a04242a0a076a794743070636043
private theorem box12266_14_gram83_checked : box12266_14_gram83.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram81_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram83_run (by decide +kernel)

def box12266_14_gram81 : Tree 12 := .split 6 0x213032404210213032404210 3 6 (72029283308753) box12266_14_gram82 box12266_14_gram83
private theorem box12266_14_gram81_checked : box12266_14_gram81.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram80_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram81_run box12266_14_gram81_left_eq box12266_14_gram81_right_eq box12266_14_gram82_checked box12266_14_gram83_checked

private def box12266_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram80_right.bind (run row12266Orientation.signs 7 0x7430432042a67496706360436340))).map Grid.toRows)
private def box12266_14_gram84_run0 : Option (Grid 12) := box12266_14_gram84_run0Rows.map Grid.ofRows
private theorem box12266_14_gram84_run0_eq : (box12266_14_gram80_right.bind (run row12266Orientation.signs 7 0x7430432042a67496706360436340)) = box12266_14_gram84_run0 := by decide +kernel

private theorem box12266_14_gram84_run : box12266_14_gram80_right.bind (run row12266Orientation.signs 7 0x7430432042a67496706360436340) = box12266_14_gram84_run0 :=
  box12266_14_gram84_run0_eq

def box12266_14_gram84 : Tree 12 := .close 7 0x7430432042a67496706360436340
private theorem box12266_14_gram84_checked : box12266_14_gram84.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram84_run (by decide +kernel)

def box12266_14_gram80 : Tree 12 := .split 2 0x60434031 4 6 (-73916127129659) box12266_14_gram81 box12266_14_gram84
private theorem box12266_14_gram80_checked : box12266_14_gram80.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram76_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram80_run box12266_14_gram80_left_eq box12266_14_gram80_right_eq box12266_14_gram81_checked box12266_14_gram84_checked

def box12266_14_gram76 : Tree 12 := .split 1 0x6173 3 4 (73916127129659) box12266_14_gram77 box12266_14_gram80
private theorem box12266_14_gram76_checked : box12266_14_gram76.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram75_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram76_run box12266_14_gram76_left_eq box12266_14_gram76_right_eq box12266_14_gram77_checked box12266_14_gram80_checked

private def box12266_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram75_right.bind (run row12266Orientation.signs 1 0x9376))).map Grid.toRows)
private def box12266_14_gram85_run0 : Option (Grid 12) := box12266_14_gram85_run0Rows.map Grid.ofRows
private theorem box12266_14_gram85_run0_eq : (box12266_14_gram75_right.bind (run row12266Orientation.signs 1 0x9376)) = box12266_14_gram85_run0 := by decide +kernel

private theorem box12266_14_gram85_run : box12266_14_gram75_right.bind (run row12266Orientation.signs 1 0x9376) = box12266_14_gram85_run0 :=
  box12266_14_gram85_run0_eq

private def box12266_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram85_run0 0 0 3 4 (73916127129659) false).map Grid.toRows)
private def box12266_14_gram85_left : Option (Grid 12) := box12266_14_gram85_leftRows.map Grid.ofRows
private theorem box12266_14_gram85_left_eq : splitChild? row12266Orientation.signs box12266_14_gram85_run0 0 0 3 4 (73916127129659) false = box12266_14_gram85_left := by decide +kernel

private def box12266_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram85_run0 0 0 3 4 (73916127129659) true).map Grid.toRows)
private def box12266_14_gram85_right : Option (Grid 12) := box12266_14_gram85_rightRows.map Grid.ofRows
private theorem box12266_14_gram85_right_eq : splitChild? row12266Orientation.signs box12266_14_gram85_run0 0 0 3 4 (73916127129659) true = box12266_14_gram85_right := by decide +kernel

private def box12266_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram85_left.bind (run row12266Orientation.signs 30 0xa37663a4a3946394936464a36493a34193a6a3766394a1946493a9439143639793a491a4a376639493a4a194a943a376639793a4a376a794a3947431))).map Grid.toRows)
private def box12266_14_gram86_run0 : Option (Grid 12) := box12266_14_gram86_run0Rows.map Grid.ofRows
private theorem box12266_14_gram86_run0_eq : (box12266_14_gram85_left.bind (run row12266Orientation.signs 30 0xa37663a4a3946394936464a36493a34193a6a3766394a1946493a9439143639793a491a4a376639493a4a194a943a376639793a4a376a794a3947431)) = box12266_14_gram86_run0 := by decide +kernel

private theorem box12266_14_gram86_run : box12266_14_gram85_left.bind (run row12266Orientation.signs 30 0xa37663a4a3946394936464a36493a34193a6a3766394a1946493a9439143639793a491a4a376639493a4a194a943a376639793a4a376a794a3947431) = box12266_14_gram86_run0 :=
  box12266_14_gram86_run0_eq

def box12266_14_gram86 : Tree 12 := .close 30 0xa37663a4a3946394936464a36493a34193a6a3766394a1946493a9439143639793a491a4a376639493a4a194a943a376639793a4a376a794a3947431
private theorem box12266_14_gram86_checked : box12266_14_gram86.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram85_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram86_run (by decide +kernel)

private def box12266_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram85_right.bind (run row12266Orientation.signs 4 0x32404210a3944031))).map Grid.toRows)
private def box12266_14_gram87_run0 : Option (Grid 12) := box12266_14_gram87_run0Rows.map Grid.ofRows
private theorem box12266_14_gram87_run0_eq : (box12266_14_gram85_right.bind (run row12266Orientation.signs 4 0x32404210a3944031)) = box12266_14_gram87_run0 := by decide +kernel

private theorem box12266_14_gram87_run : box12266_14_gram85_right.bind (run row12266Orientation.signs 4 0x32404210a3944031) = box12266_14_gram87_run0 :=
  box12266_14_gram87_run0_eq

private def box12266_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram87_run0 0 0 4 6 (-73916127129659) false).map Grid.toRows)
private def box12266_14_gram87_left : Option (Grid 12) := box12266_14_gram87_leftRows.map Grid.ofRows
private theorem box12266_14_gram87_left_eq : splitChild? row12266Orientation.signs box12266_14_gram87_run0 0 0 4 6 (-73916127129659) false = box12266_14_gram87_left := by decide +kernel

private def box12266_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram87_run0 0 0 4 6 (-73916127129659) true).map Grid.toRows)
private def box12266_14_gram87_right : Option (Grid 12) := box12266_14_gram87_rightRows.map Grid.ofRows
private theorem box12266_14_gram87_right_eq : splitChild? row12266Orientation.signs box12266_14_gram87_run0 0 0 4 6 (-73916127129659) true = box12266_14_gram87_right := by decide +kernel

private def box12266_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram87_left.bind (run row12266Orientation.signs 9 0x3240421021303240421091a4a194a9642130))).map Grid.toRows)
private def box12266_14_gram88_run0 : Option (Grid 12) := box12266_14_gram88_run0Rows.map Grid.ofRows
private theorem box12266_14_gram88_run0_eq : (box12266_14_gram87_left.bind (run row12266Orientation.signs 9 0x3240421021303240421091a4a194a9642130)) = box12266_14_gram88_run0 := by decide +kernel

private theorem box12266_14_gram88_run : box12266_14_gram87_left.bind (run row12266Orientation.signs 9 0x3240421021303240421091a4a194a9642130) = box12266_14_gram88_run0 :=
  box12266_14_gram88_run0_eq

private def box12266_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram88_run0 0 0 3 6 (158531125408841) false).map Grid.toRows)
private def box12266_14_gram88_left : Option (Grid 12) := box12266_14_gram88_leftRows.map Grid.ofRows
private theorem box12266_14_gram88_left_eq : splitChild? row12266Orientation.signs box12266_14_gram88_run0 0 0 3 6 (158531125408841) false = box12266_14_gram88_left := by decide +kernel

private def box12266_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_14_gram88_run0 0 0 3 6 (158531125408841) true).map Grid.toRows)
private def box12266_14_gram88_right : Option (Grid 12) := box12266_14_gram88_rightRows.map Grid.ofRows
private theorem box12266_14_gram88_right_eq : splitChild? row12266Orientation.signs box12266_14_gram88_run0 0 0 3 6 (158531125408841) true = box12266_14_gram88_right := by decide +kernel

private def box12266_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram88_left.bind (run row12266Orientation.signs 32 0x6042403143a042a04296a076a794a0947094609490749062a042927191746074217074207043742074a6429692767263a732324042104296a3769276a3947263a73232402130421093a64296a3769276a3947263a7323240213093a64296a3769276a3947263a732324093a64296a376927672637063))).map Grid.toRows)
private def box12266_14_gram89_run0 : Option (Grid 12) := box12266_14_gram89_run0Rows.map Grid.ofRows
private theorem box12266_14_gram89_run0_eq : (box12266_14_gram88_left.bind (run row12266Orientation.signs 32 0x6042403143a042a04296a076a794a0947094609490749062a042927191746074217074207043742074a6429692767263a732324042104296a3769276a3947263a73232402130421093a64296a3769276a3947263a7323240213093a64296a3769276a3947263a732324093a64296a376927672637063)) = box12266_14_gram89_run0 := by decide +kernel

private def box12266_14_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram89_run0.bind (run row12266Orientation.signs 27 0x6042403143a042a04296a076a794a0947094609490749062a042927191746074217074207043742074a6429692767263a73232404210))).map Grid.toRows)
private def box12266_14_gram89_run32 : Option (Grid 12) := box12266_14_gram89_run32Rows.map Grid.ofRows
private theorem box12266_14_gram89_run32_eq : (box12266_14_gram89_run0.bind (run row12266Orientation.signs 27 0x6042403143a042a04296a076a794a0947094609490749062a042927191746074217074207043742074a6429692767263a73232404210)) = box12266_14_gram89_run32 := by decide +kernel

private theorem box12266_14_gram89_run : box12266_14_gram88_left.bind (run row12266Orientation.signs 59 0x6042403143a042a04296a076a794a0947094609490749062a042927191746074217074207043742074a6429692767263a732324042104296a3769276a3947263a73232402130421093a64296a3769276a3947263a7323240213093a64296a3769276a3947263a732324093a64296a376927672637063) = box12266_14_gram89_run32 :=
  run_from_eq row12266Orientation.signs 32 27 0x6042403143a042a04296a076a794a0947094609490749062a042927191746074217074207043742074a6429692767263a732324042104296a3769276a3947263a73232402130421093a64296a3769276a3947263a7323240213093a64296a3769276a3947263a732324093a64296a376927672637063 box12266_14_gram89_run0_eq (box12266_14_gram89_run32_eq)

def box12266_14_gram89 : Tree 12 := .close 59 0x6042403143a042a04296a076a794a0947094609490749062a042927191746074217074207043742074a6429692767263a732324042104296a3769276a3947263a73232402130421093a64296a3769276a3947263a7323240213093a64296a3769276a3947263a732324093a64296a376927672637063
private theorem box12266_14_gram89_checked : box12266_14_gram89.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram88_left = true :=
  Tree.checkToFrom_close_eq box12266_14_gram89_run (by decide +kernel)

private def box12266_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram88_right.bind (run row12266Orientation.signs 26 0x409774a670a6a076a794a0947094706474939062a042743292717261324140316130213074204320937632766083726370636032))).map Grid.toRows)
private def box12266_14_gram90_run0 : Option (Grid 12) := box12266_14_gram90_run0Rows.map Grid.ofRows
private theorem box12266_14_gram90_run0_eq : (box12266_14_gram88_right.bind (run row12266Orientation.signs 26 0x409774a670a6a076a794a0947094706474939062a042743292717261324140316130213074204320937632766083726370636032)) = box12266_14_gram90_run0 := by decide +kernel

private theorem box12266_14_gram90_run : box12266_14_gram88_right.bind (run row12266Orientation.signs 26 0x409774a670a6a076a794a0947094706474939062a042743292717261324140316130213074204320937632766083726370636032) = box12266_14_gram90_run0 :=
  box12266_14_gram90_run0_eq

def box12266_14_gram90 : Tree 12 := .close 26 0x409774a670a6a076a794a0947094706474939062a042743292717261324140316130213074204320937632766083726370636032
private theorem box12266_14_gram90_checked : box12266_14_gram90.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram88_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram90_run (by decide +kernel)

def box12266_14_gram88 : Tree 12 := .split 9 0x3240421021303240421091a4a194a9642130 3 6 (158531125408841) box12266_14_gram89 box12266_14_gram90
private theorem box12266_14_gram88_checked : box12266_14_gram88.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram87_left = true :=
  Tree.checkToFrom_split_eq box12266_14_gram88_run box12266_14_gram88_left_eq box12266_14_gram88_right_eq box12266_14_gram89_checked box12266_14_gram90_checked

private def box12266_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_14_gram87_right.bind (run row12266Orientation.signs 8 0x60426032423132402140421042a62130))).map Grid.toRows)
private def box12266_14_gram91_run0 : Option (Grid 12) := box12266_14_gram91_run0Rows.map Grid.ofRows
private theorem box12266_14_gram91_run0_eq : (box12266_14_gram87_right.bind (run row12266Orientation.signs 8 0x60426032423132402140421042a62130)) = box12266_14_gram91_run0 := by decide +kernel

private theorem box12266_14_gram91_run : box12266_14_gram87_right.bind (run row12266Orientation.signs 8 0x60426032423132402140421042a62130) = box12266_14_gram91_run0 :=
  box12266_14_gram91_run0_eq

def box12266_14_gram91 : Tree 12 := .close 8 0x60426032423132402140421042a62130
private theorem box12266_14_gram91_checked : box12266_14_gram91.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram87_right = true :=
  Tree.checkToFrom_close_eq box12266_14_gram91_run (by decide +kernel)

def box12266_14_gram87 : Tree 12 := .split 4 0x32404210a3944031 4 6 (-73916127129659) box12266_14_gram88 box12266_14_gram91
private theorem box12266_14_gram87_checked : box12266_14_gram87.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram87_run box12266_14_gram87_left_eq box12266_14_gram87_right_eq box12266_14_gram88_checked box12266_14_gram91_checked

def box12266_14_gram85 : Tree 12 := .split 1 0x9376 3 4 (73916127129659) box12266_14_gram86 box12266_14_gram87
private theorem box12266_14_gram85_checked : box12266_14_gram85.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram75_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram85_run box12266_14_gram85_left_eq box12266_14_gram85_right_eq box12266_14_gram86_checked box12266_14_gram87_checked

def box12266_14_gram75 : Tree 12 := .split 3 0x42a67496a964 3 6 (115280204358797) box12266_14_gram76 box12266_14_gram85
theorem box12266_14_gram75_checked : box12266_14_gram75.checkToFrom row12266Orientation.signs (fun _ => false) box12266_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box12266_14_gram75_run box12266_14_gram75_left_eq box12266_14_gram75_right_eq box12266_14_gram76_checked box12266_14_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
