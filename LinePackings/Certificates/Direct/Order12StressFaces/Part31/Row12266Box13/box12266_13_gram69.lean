module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Box13.Bounds

/-! # Gram checks for row 12266 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12266_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram1_right.bind (run row12266Orientation.signs 1 0x7496))).map Grid.toRows)
private def box12266_13_gram69_run0 : Option (Grid 12) := box12266_13_gram69_run0Rows.map Grid.ofRows
private theorem box12266_13_gram69_run0_eq : (box12266_13_gram1_right.bind (run row12266Orientation.signs 1 0x7496)) = box12266_13_gram69_run0 := by decide +kernel

private theorem box12266_13_gram69_run : box12266_13_gram1_right.bind (run row12266Orientation.signs 1 0x7496) = box12266_13_gram69_run0 :=
  box12266_13_gram69_run0_eq

private def box12266_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram69_run0 0 0 3 6 (115210183657349) false).map Grid.toRows)
private def box12266_13_gram69_left : Option (Grid 12) := box12266_13_gram69_leftRows.map Grid.ofRows
private theorem box12266_13_gram69_left_eq : splitChild? row12266Orientation.signs box12266_13_gram69_run0 0 0 3 6 (115210183657349) false = box12266_13_gram69_left := by decide +kernel

private def box12266_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram69_run0 0 0 3 6 (115210183657349) true).map Grid.toRows)
private def box12266_13_gram69_right : Option (Grid 12) := box12266_13_gram69_rightRows.map Grid.ofRows
private theorem box12266_13_gram69_right_eq : splitChild? row12266Orientation.signs box12266_13_gram69_run0 0 0 3 6 (115210183657349) true = box12266_13_gram69_right := by decide +kernel

private theorem box12266_13_gram70_run : box12266_13_gram69_left.bind (run row12266Orientation.signs 0 0x0) = box12266_13_gram69_left :=
  run_from_zero row12266Orientation.signs 0 box12266_13_gram69_left

private def box12266_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram69_left 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box12266_13_gram70_left : Option (Grid 12) := box12266_13_gram70_leftRows.map Grid.ofRows
private theorem box12266_13_gram70_left_eq : splitChild? row12266Orientation.signs box12266_13_gram69_left 0 0 4 6 (-73001715535640) false = box12266_13_gram70_left := by decide +kernel

private def box12266_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram69_left 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box12266_13_gram70_right : Option (Grid 12) := box12266_13_gram70_rightRows.map Grid.ofRows
private theorem box12266_13_gram70_right_eq : splitChild? row12266Orientation.signs box12266_13_gram69_left 0 0 4 6 (-73001715535640) true = box12266_13_gram70_right := by decide +kernel

private def box12266_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram70_left.bind (run row12266Orientation.signs 3 0x42a691a4a964))).map Grid.toRows)
private def box12266_13_gram71_run0 : Option (Grid 12) := box12266_13_gram71_run0Rows.map Grid.ofRows
private theorem box12266_13_gram71_run0_eq : (box12266_13_gram70_left.bind (run row12266Orientation.signs 3 0x42a691a4a964)) = box12266_13_gram71_run0 := by decide +kernel

private theorem box12266_13_gram71_run : box12266_13_gram70_left.bind (run row12266Orientation.signs 3 0x42a691a4a964) = box12266_13_gram71_run0 :=
  box12266_13_gram71_run0_eq

private def box12266_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram71_run0 0 0 3 4 (73001715535639) false).map Grid.toRows)
private def box12266_13_gram71_left : Option (Grid 12) := box12266_13_gram71_leftRows.map Grid.ofRows
private theorem box12266_13_gram71_left_eq : splitChild? row12266Orientation.signs box12266_13_gram71_run0 0 0 3 4 (73001715535639) false = box12266_13_gram71_left := by decide +kernel

private def box12266_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram71_run0 0 0 3 4 (73001715535639) true).map Grid.toRows)
private def box12266_13_gram71_right : Option (Grid 12) := box12266_13_gram71_rightRows.map Grid.ofRows
private theorem box12266_13_gram71_right_eq : splitChild? row12266Orientation.signs box12266_13_gram71_run0 0 0 3 4 (73001715535639) true = box12266_13_gram71_right := by decide +kernel

private def box12266_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram71_left.bind (run row12266Orientation.signs 17 0x9431439793a6a376a394639497434391934174a6a794917474a6a794914393417431))).map Grid.toRows)
private def box12266_13_gram72_run0 : Option (Grid 12) := box12266_13_gram72_run0Rows.map Grid.ofRows
private theorem box12266_13_gram72_run0_eq : (box12266_13_gram71_left.bind (run row12266Orientation.signs 17 0x9431439793a6a376a394639497434391934174a6a794917474a6a794914393417431)) = box12266_13_gram72_run0 := by decide +kernel

private theorem box12266_13_gram72_run : box12266_13_gram71_left.bind (run row12266Orientation.signs 17 0x9431439793a6a376a394639497434391934174a6a794917474a6a794914393417431) = box12266_13_gram72_run0 :=
  box12266_13_gram72_run0_eq

def box12266_13_gram72 : Tree 12 := .close 17 0x9431439793a6a376a394639497434391934174a6a794917474a6a794914393417431
private theorem box12266_13_gram72_checked : box12266_13_gram72.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram72_run (by decide +kernel)

private def box12266_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram71_right.bind (run row12266Orientation.signs 12 0x324042102130324042102130324042102130324042104031))).map Grid.toRows)
private def box12266_13_gram73_run0 : Option (Grid 12) := box12266_13_gram73_run0Rows.map Grid.ofRows
private theorem box12266_13_gram73_run0_eq : (box12266_13_gram71_right.bind (run row12266Orientation.signs 12 0x324042102130324042102130324042102130324042104031)) = box12266_13_gram73_run0 := by decide +kernel

private theorem box12266_13_gram73_run : box12266_13_gram71_right.bind (run row12266Orientation.signs 12 0x324042102130324042102130324042102130324042104031) = box12266_13_gram73_run0 :=
  box12266_13_gram73_run0_eq

private def box12266_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram73_run0 0 0 3 6 (71446237879838) false).map Grid.toRows)
private def box12266_13_gram73_left : Option (Grid 12) := box12266_13_gram73_leftRows.map Grid.ofRows
private theorem box12266_13_gram73_left_eq : splitChild? row12266Orientation.signs box12266_13_gram73_run0 0 0 3 6 (71446237879838) false = box12266_13_gram73_left := by decide +kernel

private def box12266_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram73_run0 0 0 3 6 (71446237879838) true).map Grid.toRows)
private def box12266_13_gram73_right : Option (Grid 12) := box12266_13_gram73_rightRows.map Grid.ofRows
private theorem box12266_13_gram73_right_eq : splitChild? row12266Orientation.signs box12266_13_gram73_run0 0 0 3 6 (71446237879838) true = box12266_13_gram73_right := by decide +kernel

private def box12266_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram73_left.bind (run row12266Orientation.signs 2 0x43204263))).map Grid.toRows)
private def box12266_13_gram74_run0 : Option (Grid 12) := box12266_13_gram74_run0Rows.map Grid.ofRows
private theorem box12266_13_gram74_run0_eq : (box12266_13_gram73_left.bind (run row12266Orientation.signs 2 0x43204263)) = box12266_13_gram74_run0 := by decide +kernel

private theorem box12266_13_gram74_run : box12266_13_gram73_left.bind (run row12266Orientation.signs 2 0x43204263) = box12266_13_gram74_run0 :=
  box12266_13_gram74_run0_eq

def box12266_13_gram74 : Tree 12 := .close 2 0x43204263
private theorem box12266_13_gram74_checked : box12266_13_gram74.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram74_run (by decide +kernel)

private def box12266_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram73_right.bind (run row12266Orientation.signs 18 0x604260324271423140314360634032402140432074a6a794426374306430726370636043))).map Grid.toRows)
private def box12266_13_gram75_run0 : Option (Grid 12) := box12266_13_gram75_run0Rows.map Grid.ofRows
private theorem box12266_13_gram75_run0_eq : (box12266_13_gram73_right.bind (run row12266Orientation.signs 18 0x604260324271423140314360634032402140432074a6a794426374306430726370636043)) = box12266_13_gram75_run0 := by decide +kernel

private theorem box12266_13_gram75_run : box12266_13_gram73_right.bind (run row12266Orientation.signs 18 0x604260324271423140314360634032402140432074a6a794426374306430726370636043) = box12266_13_gram75_run0 :=
  box12266_13_gram75_run0_eq

def box12266_13_gram75 : Tree 12 := .close 18 0x604260324271423140314360634032402140432074a6a794426374306430726370636043
private theorem box12266_13_gram75_checked : box12266_13_gram75.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram75_run (by decide +kernel)

def box12266_13_gram73 : Tree 12 := .split 12 0x324042102130324042102130324042102130324042104031 3 6 (71446237879838) box12266_13_gram74 box12266_13_gram75
private theorem box12266_13_gram73_checked : box12266_13_gram73.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram71_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram73_run box12266_13_gram73_left_eq box12266_13_gram73_right_eq box12266_13_gram74_checked box12266_13_gram75_checked

def box12266_13_gram71 : Tree 12 := .split 3 0x42a691a4a964 3 4 (73001715535639) box12266_13_gram72 box12266_13_gram73
private theorem box12266_13_gram71_checked : box12266_13_gram71.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram71_run box12266_13_gram71_left_eq box12266_13_gram71_right_eq box12266_13_gram72_checked box12266_13_gram73_checked

private def box12266_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram70_right.bind (run row12266Orientation.signs 11 0xa96464a9a96464a9a96464a9a96464a9a96464a9a964))).map Grid.toRows)
private def box12266_13_gram76_run0 : Option (Grid 12) := box12266_13_gram76_run0Rows.map Grid.ofRows
private theorem box12266_13_gram76_run0_eq : (box12266_13_gram70_right.bind (run row12266Orientation.signs 11 0xa96464a9a96464a9a96464a9a96464a9a96464a9a964)) = box12266_13_gram76_run0 := by decide +kernel

private theorem box12266_13_gram76_run : box12266_13_gram70_right.bind (run row12266Orientation.signs 11 0xa96464a9a96464a9a96464a9a96464a9a96464a9a964) = box12266_13_gram76_run0 :=
  box12266_13_gram76_run0_eq

def box12266_13_gram76 : Tree 12 := .close 11 0xa96464a9a96464a9a96464a9a96464a9a96464a9a964
private theorem box12266_13_gram76_checked : box12266_13_gram76.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram70_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram76_run (by decide +kernel)

def box12266_13_gram70 : Tree 12 := .split 0 0x0 4 6 (-73001715535640) box12266_13_gram71 box12266_13_gram76
private theorem box12266_13_gram70_checked : box12266_13_gram70.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram69_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram70_run box12266_13_gram70_left_eq box12266_13_gram70_right_eq box12266_13_gram71_checked box12266_13_gram76_checked

private def box12266_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram69_right.bind (run row12266Orientation.signs 1 0x9376))).map Grid.toRows)
private def box12266_13_gram77_run0 : Option (Grid 12) := box12266_13_gram77_run0Rows.map Grid.ofRows
private theorem box12266_13_gram77_run0_eq : (box12266_13_gram69_right.bind (run row12266Orientation.signs 1 0x9376)) = box12266_13_gram77_run0 := by decide +kernel

private theorem box12266_13_gram77_run : box12266_13_gram69_right.bind (run row12266Orientation.signs 1 0x9376) = box12266_13_gram77_run0 :=
  box12266_13_gram77_run0_eq

private def box12266_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram77_run0 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box12266_13_gram77_left : Option (Grid 12) := box12266_13_gram77_leftRows.map Grid.ofRows
private theorem box12266_13_gram77_left_eq : splitChild? row12266Orientation.signs box12266_13_gram77_run0 0 0 4 6 (-73001715535640) false = box12266_13_gram77_left := by decide +kernel

private def box12266_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram77_run0 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box12266_13_gram77_right : Option (Grid 12) := box12266_13_gram77_rightRows.map Grid.ofRows
private theorem box12266_13_gram77_right_eq : splitChild? row12266Orientation.signs box12266_13_gram77_run0 0 0 4 6 (-73001715535640) true = box12266_13_gram77_right := by decide +kernel

private def box12266_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram77_left.bind (run row12266Orientation.signs 4 0x42a691a4a194a964))).map Grid.toRows)
private def box12266_13_gram78_run0 : Option (Grid 12) := box12266_13_gram78_run0Rows.map Grid.ofRows
private theorem box12266_13_gram78_run0_eq : (box12266_13_gram77_left.bind (run row12266Orientation.signs 4 0x42a691a4a194a964)) = box12266_13_gram78_run0 := by decide +kernel

private theorem box12266_13_gram78_run : box12266_13_gram77_left.bind (run row12266Orientation.signs 4 0x42a691a4a194a964) = box12266_13_gram78_run0 :=
  box12266_13_gram78_run0_eq

private def box12266_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram78_run0 0 0 3 4 (73001715535639) false).map Grid.toRows)
private def box12266_13_gram78_left : Option (Grid 12) := box12266_13_gram78_leftRows.map Grid.ofRows
private theorem box12266_13_gram78_left_eq : splitChild? row12266Orientation.signs box12266_13_gram78_run0 0 0 3 4 (73001715535639) false = box12266_13_gram78_left := by decide +kernel

private def box12266_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram78_run0 0 0 3 4 (73001715535639) true).map Grid.toRows)
private def box12266_13_gram78_right : Option (Grid 12) := box12266_13_gram78_rightRows.map Grid.ofRows
private theorem box12266_13_gram78_right_eq : splitChild? row12266Orientation.signs box12266_13_gram78_run0 0 0 3 4 (73001715535639) true = box12266_13_gram78_right := by decide +kernel

private def box12266_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram78_left.bind (run row12266Orientation.signs 10 0x917474939143934193a4917474a6a376a7947431))).map Grid.toRows)
private def box12266_13_gram79_run0 : Option (Grid 12) := box12266_13_gram79_run0Rows.map Grid.ofRows
private theorem box12266_13_gram79_run0_eq : (box12266_13_gram78_left.bind (run row12266Orientation.signs 10 0x917474939143934193a4917474a6a376a7947431)) = box12266_13_gram79_run0 := by decide +kernel

private theorem box12266_13_gram79_run : box12266_13_gram78_left.bind (run row12266Orientation.signs 10 0x917474939143934193a4917474a6a376a7947431) = box12266_13_gram79_run0 :=
  box12266_13_gram79_run0_eq

def box12266_13_gram79 : Tree 12 := .close 10 0x917474939143934193a4917474a6a376a7947431
private theorem box12266_13_gram79_checked : box12266_13_gram79.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram79_run (by decide +kernel)

private def box12266_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram78_right.bind (run row12266Orientation.signs 11 0x32404210213032404210213032404210a39490414031))).map Grid.toRows)
private def box12266_13_gram80_run0 : Option (Grid 12) := box12266_13_gram80_run0Rows.map Grid.ofRows
private theorem box12266_13_gram80_run0_eq : (box12266_13_gram78_right.bind (run row12266Orientation.signs 11 0x32404210213032404210213032404210a39490414031)) = box12266_13_gram80_run0 := by decide +kernel

private theorem box12266_13_gram80_run : box12266_13_gram78_right.bind (run row12266Orientation.signs 11 0x32404210213032404210213032404210a39490414031) = box12266_13_gram80_run0 :=
  box12266_13_gram80_run0_eq

private def box12266_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram80_run0 0 0 3 6 (158974129434860) false).map Grid.toRows)
private def box12266_13_gram80_left : Option (Grid 12) := box12266_13_gram80_leftRows.map Grid.ofRows
private theorem box12266_13_gram80_left_eq : splitChild? row12266Orientation.signs box12266_13_gram80_run0 0 0 3 6 (158974129434860) false = box12266_13_gram80_left := by decide +kernel

private def box12266_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_13_gram80_run0 0 0 3 6 (158974129434860) true).map Grid.toRows)
private def box12266_13_gram80_right : Option (Grid 12) := box12266_13_gram80_rightRows.map Grid.ofRows
private theorem box12266_13_gram80_right_eq : splitChild? row12266Orientation.signs box12266_13_gram80_run0 0 0 3 6 (158974129434860) true = box12266_13_gram80_right := by decide +kernel

private def box12266_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram80_left.bind (run row12266Orientation.signs 32 0x40a3a04343a24062a342a0424270324042104296a096a07690746074726370439062704260329271217032407420421074a64296a376927691a472637043a732a132324021307420421074a64296a37692767263a732324021304296a3769276a3947263a7323240421093a64296a3769276726370632130))).map Grid.toRows)
private def box12266_13_gram81_run0 : Option (Grid 12) := box12266_13_gram81_run0Rows.map Grid.ofRows
private theorem box12266_13_gram81_run0_eq : (box12266_13_gram80_left.bind (run row12266Orientation.signs 32 0x40a3a04343a24062a342a0424270324042104296a096a07690746074726370439062704260329271217032407420421074a64296a376927691a472637043a732a132324021307420421074a64296a37692767263a732324021304296a3769276a3947263a7323240421093a64296a3769276726370632130)) = box12266_13_gram81_run0 := by decide +kernel

private def box12266_13_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram81_run0.bind (run row12266Orientation.signs 28 0x40a3a04343a24062a342a0424270324042104296a096a07690746074726370439062704260329271217032407420421074a64296a3769276))).map Grid.toRows)
private def box12266_13_gram81_run32 : Option (Grid 12) := box12266_13_gram81_run32Rows.map Grid.ofRows
private theorem box12266_13_gram81_run32_eq : (box12266_13_gram81_run0.bind (run row12266Orientation.signs 28 0x40a3a04343a24062a342a0424270324042104296a096a07690746074726370439062704260329271217032407420421074a64296a3769276)) = box12266_13_gram81_run32 := by decide +kernel

private theorem box12266_13_gram81_run : box12266_13_gram80_left.bind (run row12266Orientation.signs 60 0x40a3a04343a24062a342a0424270324042104296a096a07690746074726370439062704260329271217032407420421074a64296a376927691a472637043a732a132324021307420421074a64296a37692767263a732324021304296a3769276a3947263a7323240421093a64296a3769276726370632130) = box12266_13_gram81_run32 :=
  run_from_eq row12266Orientation.signs 32 28 0x40a3a04343a24062a342a0424270324042104296a096a07690746074726370439062704260329271217032407420421074a64296a376927691a472637043a732a132324021307420421074a64296a37692767263a732324021304296a3769276a3947263a7323240421093a64296a3769276726370632130 box12266_13_gram81_run0_eq (box12266_13_gram81_run32_eq)

def box12266_13_gram81 : Tree 12 := .close 60 0x40a3a04343a24062a342a0424270324042104296a096a07690746074726370439062704260329271217032407420421074a64296a376927691a472637043a732a132324021307420421074a64296a37692767263a732324021304296a3769276a3947263a7323240421093a64296a3769276726370632130
private theorem box12266_13_gram81_checked : box12266_13_gram81.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram80_left = true :=
  Tree.checkToFrom_close_eq box12266_13_gram81_run (by decide +kernel)

private def box12266_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram80_right.bind (run row12266Orientation.signs 13 0x4062423140313240213043204210429632766083926393622130))).map Grid.toRows)
private def box12266_13_gram82_run0 : Option (Grid 12) := box12266_13_gram82_run0Rows.map Grid.ofRows
private theorem box12266_13_gram82_run0_eq : (box12266_13_gram80_right.bind (run row12266Orientation.signs 13 0x4062423140313240213043204210429632766083926393622130)) = box12266_13_gram82_run0 := by decide +kernel

private theorem box12266_13_gram82_run : box12266_13_gram80_right.bind (run row12266Orientation.signs 13 0x4062423140313240213043204210429632766083926393622130) = box12266_13_gram82_run0 :=
  box12266_13_gram82_run0_eq

def box12266_13_gram82 : Tree 12 := .close 13 0x4062423140313240213043204210429632766083926393622130
private theorem box12266_13_gram82_checked : box12266_13_gram82.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram80_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram82_run (by decide +kernel)

def box12266_13_gram80 : Tree 12 := .split 11 0x32404210213032404210213032404210a39490414031 3 6 (158974129434860) box12266_13_gram81 box12266_13_gram82
private theorem box12266_13_gram80_checked : box12266_13_gram80.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram78_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram80_run box12266_13_gram80_left_eq box12266_13_gram80_right_eq box12266_13_gram81_checked box12266_13_gram82_checked

def box12266_13_gram78 : Tree 12 := .split 4 0x42a691a4a194a964 3 4 (73001715535639) box12266_13_gram79 box12266_13_gram80
private theorem box12266_13_gram78_checked : box12266_13_gram78.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box12266_13_gram78_run box12266_13_gram78_left_eq box12266_13_gram78_right_eq box12266_13_gram79_checked box12266_13_gram80_checked

private def box12266_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_13_gram77_right.bind (run row12266Orientation.signs 11 0xa96464a9a96464a9a96464a9a96464a9a96464a9a964))).map Grid.toRows)
private def box12266_13_gram83_run0 : Option (Grid 12) := box12266_13_gram83_run0Rows.map Grid.ofRows
private theorem box12266_13_gram83_run0_eq : (box12266_13_gram77_right.bind (run row12266Orientation.signs 11 0xa96464a9a96464a9a96464a9a96464a9a96464a9a964)) = box12266_13_gram83_run0 := by decide +kernel

private theorem box12266_13_gram83_run : box12266_13_gram77_right.bind (run row12266Orientation.signs 11 0xa96464a9a96464a9a96464a9a96464a9a96464a9a964) = box12266_13_gram83_run0 :=
  box12266_13_gram83_run0_eq

def box12266_13_gram83 : Tree 12 := .close 11 0xa96464a9a96464a9a96464a9a96464a9a96464a9a964
private theorem box12266_13_gram83_checked : box12266_13_gram83.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram77_right = true :=
  Tree.checkToFrom_close_eq box12266_13_gram83_run (by decide +kernel)

def box12266_13_gram77 : Tree 12 := .split 1 0x9376 4 6 (-73001715535640) box12266_13_gram78 box12266_13_gram83
private theorem box12266_13_gram77_checked : box12266_13_gram77.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram77_run box12266_13_gram77_left_eq box12266_13_gram77_right_eq box12266_13_gram78_checked box12266_13_gram83_checked

def box12266_13_gram69 : Tree 12 := .split 1 0x7496 3 6 (115210183657349) box12266_13_gram70 box12266_13_gram77
theorem box12266_13_gram69_checked : box12266_13_gram69.checkToFrom row12266Orientation.signs (fun _ => false) box12266_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box12266_13_gram69_run box12266_13_gram69_left_eq box12266_13_gram69_right_eq box12266_13_gram70_checked box12266_13_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
