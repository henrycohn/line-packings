module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box07.Bounds

/-! # Gram checks for row 27719 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_7_gram34_run : box27719_7_gram8_right.bind (run row27719Orientation.signs 0 0x0) = box27719_7_gram8_right :=
  run_from_zero row27719Orientation.signs 0 box27719_7_gram8_right

private def box27719_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram8_right 0 0 0 6 (160344178163677) false).map Grid.toRows)
private def box27719_7_gram34_left : Option (Grid 12) := box27719_7_gram34_leftRows.map Grid.ofRows
private theorem box27719_7_gram34_left_eq : splitChild? row27719Orientation.signs box27719_7_gram8_right 0 0 0 6 (160344178163677) false = box27719_7_gram34_left := by decide +kernel

private def box27719_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram8_right 0 0 0 6 (160344178163677) true).map Grid.toRows)
private def box27719_7_gram34_right : Option (Grid 12) := box27719_7_gram34_rightRows.map Grid.ofRows
private theorem box27719_7_gram34_right_eq : splitChild? row27719Orientation.signs box27719_7_gram8_right 0 0 0 6 (160344178163677) true = box27719_7_gram34_right := by decide +kernel

private theorem box27719_7_gram35_run : box27719_7_gram34_left.bind (run row27719Orientation.signs 0 0x0) = box27719_7_gram34_left :=
  run_from_zero row27719Orientation.signs 0 box27719_7_gram34_left

private def box27719_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram34_left 0 0 1 6 (161441581636485) false).map Grid.toRows)
private def box27719_7_gram35_left : Option (Grid 12) := box27719_7_gram35_leftRows.map Grid.ofRows
private theorem box27719_7_gram35_left_eq : splitChild? row27719Orientation.signs box27719_7_gram34_left 0 0 1 6 (161441581636485) false = box27719_7_gram35_left := by decide +kernel

private def box27719_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram34_left 0 0 1 6 (161441581636485) true).map Grid.toRows)
private def box27719_7_gram35_right : Option (Grid 12) := box27719_7_gram35_rightRows.map Grid.ofRows
private theorem box27719_7_gram35_right_eq : splitChild? row27719Orientation.signs box27719_7_gram34_left 0 0 1 6 (161441581636485) true = box27719_7_gram35_right := by decide +kernel

private def box27719_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram35_left.bind (run row27719Orientation.signs 8 0x645184b954b1b4905490b165b0655061))).map Grid.toRows)
private def box27719_7_gram36_run0 : Option (Grid 12) := box27719_7_gram36_run0Rows.map Grid.ofRows
private theorem box27719_7_gram36_run0_eq : (box27719_7_gram35_left.bind (run row27719Orientation.signs 8 0x645184b954b1b4905490b165b0655061)) = box27719_7_gram36_run0 := by decide +kernel

private theorem box27719_7_gram36_run : box27719_7_gram35_left.bind (run row27719Orientation.signs 8 0x645184b954b1b4905490b165b0655061) = box27719_7_gram36_run0 :=
  box27719_7_gram36_run0_eq

private def box27719_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram36_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27719_7_gram36_left : Option (Grid 12) := box27719_7_gram36_leftRows.map Grid.ofRows
private theorem box27719_7_gram36_left_eq : splitChild? row27719Orientation.signs box27719_7_gram36_run0 0 0 0 6 (137144582048527) false = box27719_7_gram36_left := by decide +kernel

private def box27719_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram36_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27719_7_gram36_right : Option (Grid 12) := box27719_7_gram36_rightRows.map Grid.ofRows
private theorem box27719_7_gram36_right_eq : splitChild? row27719Orientation.signs box27719_7_gram36_run0 0 0 0 6 (137144582048527) true = box27719_7_gram36_right := by decide +kernel

private def box27719_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram36_left.bind (run row27719Orientation.signs 17 0x2130321042a7a263a486a386a65384b164b1b49021306410321040b1b06121606310))).map Grid.toRows)
private def box27719_7_gram37_run0 : Option (Grid 12) := box27719_7_gram37_run0Rows.map Grid.ofRows
private theorem box27719_7_gram37_run0_eq : (box27719_7_gram36_left.bind (run row27719Orientation.signs 17 0x2130321042a7a263a486a386a65384b164b1b49021306410321040b1b06121606310)) = box27719_7_gram37_run0 := by decide +kernel

private theorem box27719_7_gram37_run : box27719_7_gram36_left.bind (run row27719Orientation.signs 17 0x2130321042a7a263a486a386a65384b164b1b49021306410321040b1b06121606310) = box27719_7_gram37_run0 :=
  box27719_7_gram37_run0_eq

private def box27719_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram37_run0 0 0 1 6 (138790687257739) false).map Grid.toRows)
private def box27719_7_gram37_left : Option (Grid 12) := box27719_7_gram37_leftRows.map Grid.ofRows
private theorem box27719_7_gram37_left_eq : splitChild? row27719Orientation.signs box27719_7_gram37_run0 0 0 1 6 (138790687257739) false = box27719_7_gram37_left := by decide +kernel

private def box27719_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram37_run0 0 0 1 6 (138790687257739) true).map Grid.toRows)
private def box27719_7_gram37_right : Option (Grid 12) := box27719_7_gram37_rightRows.map Grid.ofRows
private theorem box27719_7_gram37_right_eq : splitChild? row27719Orientation.signs box27719_7_gram37_run0 0 0 1 6 (138790687257739) true = box27719_7_gram37_right := by decide +kernel

private def box27719_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram37_left.bind (run row27719Orientation.signs 24 0xa764a472764264b142b1b461a461b2616420641042a7a486a186b165a165a263a163a653406286b164b1216064106310))).map Grid.toRows)
private def box27719_7_gram38_run0 : Option (Grid 12) := box27719_7_gram38_run0Rows.map Grid.ofRows
private theorem box27719_7_gram38_run0_eq : (box27719_7_gram37_left.bind (run row27719Orientation.signs 24 0xa764a472764264b142b1b461a461b2616420641042a7a486a186b165a165a263a163a653406286b164b1216064106310)) = box27719_7_gram38_run0 := by decide +kernel

private theorem box27719_7_gram38_run : box27719_7_gram37_left.bind (run row27719Orientation.signs 24 0xa764a472764264b142b1b461a461b2616420641042a7a486a186b165a165a263a163a653406286b164b1216064106310) = box27719_7_gram38_run0 :=
  box27719_7_gram38_run0_eq

def box27719_7_gram38 : Tree 12 := .close 24 0xa764a472764264b142b1b461a461b2616420641042a7a486a186b165a165a263a163a653406286b164b1216064106310
private theorem box27719_7_gram38_checked : box27719_7_gram38.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram38_run (by decide +kernel)

private def box27719_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram37_right.bind (run row27719Orientation.signs 15 0x6421426021306420321042a7a463a26340b14361b0612160642064106310))).map Grid.toRows)
private def box27719_7_gram39_run0 : Option (Grid 12) := box27719_7_gram39_run0Rows.map Grid.ofRows
private theorem box27719_7_gram39_run0_eq : (box27719_7_gram37_right.bind (run row27719Orientation.signs 15 0x6421426021306420321042a7a463a26340b14361b0612160642064106310)) = box27719_7_gram39_run0 := by decide +kernel

private theorem box27719_7_gram39_run : box27719_7_gram37_right.bind (run row27719Orientation.signs 15 0x6421426021306420321042a7a463a26340b14361b0612160642064106310) = box27719_7_gram39_run0 :=
  box27719_7_gram39_run0_eq

def box27719_7_gram39 : Tree 12 := .close 15 0x6421426021306420321042a7a463a26340b14361b0612160642064106310
private theorem box27719_7_gram39_checked : box27719_7_gram39.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box27719_7_gram39_run (by decide +kernel)

def box27719_7_gram37 : Tree 12 := .split 17 0x2130321042a7a263a486a386a65384b164b1b49021306410321040b1b06121606310 1 6 (138790687257739) box27719_7_gram38 box27719_7_gram39
private theorem box27719_7_gram37_checked : box27719_7_gram37.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box27719_7_gram37_run box27719_7_gram37_left_eq box27719_7_gram37_right_eq box27719_7_gram38_checked box27719_7_gram39_checked

private theorem box27719_7_gram40_run : box27719_7_gram36_right.bind (run row27719Orientation.signs 0 0x0) = box27719_7_gram36_right :=
  run_from_zero row27719Orientation.signs 0 box27719_7_gram36_right

private def box27719_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram36_right 0 0 1 6 (138790687257739) false).map Grid.toRows)
private def box27719_7_gram40_left : Option (Grid 12) := box27719_7_gram40_leftRows.map Grid.ofRows
private theorem box27719_7_gram40_left_eq : splitChild? row27719Orientation.signs box27719_7_gram36_right 0 0 1 6 (138790687257739) false = box27719_7_gram40_left := by decide +kernel

private def box27719_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram36_right 0 0 1 6 (138790687257739) true).map Grid.toRows)
private def box27719_7_gram40_right : Option (Grid 12) := box27719_7_gram40_rightRows.map Grid.ofRows
private theorem box27719_7_gram40_right_eq : splitChild? row27719Orientation.signs box27719_7_gram36_right 0 0 1 6 (138790687257739) true = box27719_7_gram40_right := by decide +kernel

private def box27719_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram40_left.bind (run row27719Orientation.signs 16 0x42a7a486a26384b164b142b1b4903250a386b165b2615261b061506121606310))).map Grid.toRows)
private def box27719_7_gram41_run0 : Option (Grid 12) := box27719_7_gram41_run0Rows.map Grid.ofRows
private theorem box27719_7_gram41_run0_eq : (box27719_7_gram40_left.bind (run row27719Orientation.signs 16 0x42a7a486a26384b164b142b1b4903250a386b165b2615261b061506121606310)) = box27719_7_gram41_run0 := by decide +kernel

private theorem box27719_7_gram41_run : box27719_7_gram40_left.bind (run row27719Orientation.signs 16 0x42a7a486a26384b164b142b1b4903250a386b165b2615261b061506121606310) = box27719_7_gram41_run0 :=
  box27719_7_gram41_run0_eq

def box27719_7_gram41 : Tree 12 := .close 16 0x42a7a486a26384b164b142b1b4903250a386b165b2615261b061506121606310
private theorem box27719_7_gram41_checked : box27719_7_gram41.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram41_run (by decide +kernel)

private def box27719_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram40_right.bind (run row27719Orientation.signs 11 0x642042a7a486a26384b164b13210a386b16521606310))).map Grid.toRows)
private def box27719_7_gram42_run0 : Option (Grid 12) := box27719_7_gram42_run0Rows.map Grid.ofRows
private theorem box27719_7_gram42_run0_eq : (box27719_7_gram40_right.bind (run row27719Orientation.signs 11 0x642042a7a486a26384b164b13210a386b16521606310)) = box27719_7_gram42_run0 := by decide +kernel

private theorem box27719_7_gram42_run : box27719_7_gram40_right.bind (run row27719Orientation.signs 11 0x642042a7a486a26384b164b13210a386b16521606310) = box27719_7_gram42_run0 :=
  box27719_7_gram42_run0_eq

def box27719_7_gram42 : Tree 12 := .close 11 0x642042a7a486a26384b164b13210a386b16521606310
private theorem box27719_7_gram42_checked : box27719_7_gram42.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box27719_7_gram42_run (by decide +kernel)

def box27719_7_gram40 : Tree 12 := .split 0 0x0 1 6 (138790687257739) box27719_7_gram41 box27719_7_gram42
private theorem box27719_7_gram40_checked : box27719_7_gram40.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box27719_7_gram40_run box27719_7_gram40_left_eq box27719_7_gram40_right_eq box27719_7_gram41_checked box27719_7_gram42_checked

def box27719_7_gram36 : Tree 12 := .split 8 0x645184b954b1b4905490b165b0655061 0 6 (137144582048527) box27719_7_gram37 box27719_7_gram40
private theorem box27719_7_gram36_checked : box27719_7_gram36.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box27719_7_gram36_run box27719_7_gram36_left_eq box27719_7_gram36_right_eq box27719_7_gram37_checked box27719_7_gram40_checked

private def box27719_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram35_right.bind (run row27719Orientation.signs 19 0x3250526384b1325084b952636451b490321054b1b041549021303210b165b065506121606310))).map Grid.toRows)
private def box27719_7_gram43_run0 : Option (Grid 12) := box27719_7_gram43_run0Rows.map Grid.ofRows
private theorem box27719_7_gram43_run0_eq : (box27719_7_gram35_right.bind (run row27719Orientation.signs 19 0x3250526384b1325084b952636451b490321054b1b041549021303210b165b065506121606310)) = box27719_7_gram43_run0 := by decide +kernel

private theorem box27719_7_gram43_run : box27719_7_gram35_right.bind (run row27719Orientation.signs 19 0x3250526384b1325084b952636451b490321054b1b041549021303210b165b065506121606310) = box27719_7_gram43_run0 :=
  box27719_7_gram43_run0_eq

private def box27719_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram43_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27719_7_gram43_left : Option (Grid 12) := box27719_7_gram43_leftRows.map Grid.ofRows
private theorem box27719_7_gram43_left_eq : splitChild? row27719Orientation.signs box27719_7_gram43_run0 0 0 0 6 (137144582048527) false = box27719_7_gram43_left := by decide +kernel

private def box27719_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram43_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27719_7_gram43_right : Option (Grid 12) := box27719_7_gram43_rightRows.map Grid.ofRows
private theorem box27719_7_gram43_right_eq : splitChild? row27719Orientation.signs box27719_7_gram43_run0 0 0 0 6 (137144582048527) true = box27719_7_gram43_right := by decide +kernel

private def box27719_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram43_left.bind (run row27719Orientation.signs 24 0x432121304310321042a743a6a386a463a26340b164515460213063206120641063103210a386b0655061216021306320))).map Grid.toRows)
private def box27719_7_gram44_run0 : Option (Grid 12) := box27719_7_gram44_run0Rows.map Grid.ofRows
private theorem box27719_7_gram44_run0_eq : (box27719_7_gram43_left.bind (run row27719Orientation.signs 24 0x432121304310321042a743a6a386a463a26340b164515460213063206120641063103210a386b0655061216021306320)) = box27719_7_gram44_run0 := by decide +kernel

private theorem box27719_7_gram44_run : box27719_7_gram43_left.bind (run row27719Orientation.signs 24 0x432121304310321042a743a6a386a463a26340b164515460213063206120641063103210a386b0655061216021306320) = box27719_7_gram44_run0 :=
  box27719_7_gram44_run0_eq

def box27719_7_gram44 : Tree 12 := .close 24 0x432121304310321042a743a6a386a463a26340b164515460213063206120641063103210a386b0655061216021306320
private theorem box27719_7_gram44_checked : box27719_7_gram44.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram44_run (by decide +kernel)

private def box27719_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram43_right.bind (run row27719Orientation.signs 32 0x32515341524132415421432154603250213064204310321042a752b65096a486b26596b421b4846352639653406264515341b4905460b240642042a7a4868463a2634352b042645142515460b2406420321042a7a4866451546021306420321042a7a486b265a263526321306420321042a7a26321303210a486a3862160213064106310))).map Grid.toRows)
private def box27719_7_gram45_run0 : Option (Grid 12) := box27719_7_gram45_run0Rows.map Grid.ofRows
private theorem box27719_7_gram45_run0_eq : (box27719_7_gram43_right.bind (run row27719Orientation.signs 32 0x32515341524132415421432154603250213064204310321042a752b65096a486b26596b421b4846352639653406264515341b4905460b240642042a7a4868463a2634352b042645142515460b2406420321042a7a4866451546021306420321042a7a486b265a263526321306420321042a7a26321303210a486a3862160213064106310)) = box27719_7_gram45_run0 := by decide +kernel

private def box27719_7_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram45_run0.bind (run row27719Orientation.signs 32 0x32515341524132415421432154603250213064204310321042a752b65096a486b26596b421b4846352639653406264515341b4905460b240642042a7a4868463a2634352))).map Grid.toRows)
private def box27719_7_gram45_run32 : Option (Grid 12) := box27719_7_gram45_run32Rows.map Grid.ofRows
private theorem box27719_7_gram45_run32_eq : (box27719_7_gram45_run0.bind (run row27719Orientation.signs 32 0x32515341524132415421432154603250213064204310321042a752b65096a486b26596b421b4846352639653406264515341b4905460b240642042a7a4868463a2634352)) = box27719_7_gram45_run32 := by decide +kernel

private def box27719_7_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram45_run32.bind (run row27719Orientation.signs 2 0x32515341))).map Grid.toRows)
private def box27719_7_gram45_run64 : Option (Grid 12) := box27719_7_gram45_run64Rows.map Grid.ofRows
private theorem box27719_7_gram45_run64_eq : (box27719_7_gram45_run32.bind (run row27719Orientation.signs 2 0x32515341)) = box27719_7_gram45_run64 := by decide +kernel

private theorem box27719_7_gram45_run : box27719_7_gram43_right.bind (run row27719Orientation.signs 66 0x32515341524132415421432154603250213064204310321042a752b65096a486b26596b421b4846352639653406264515341b4905460b240642042a7a4868463a2634352b042645142515460b2406420321042a7a4866451546021306420321042a7a486b265a263526321306420321042a7a26321303210a486a3862160213064106310) = box27719_7_gram45_run64 :=
  run_from_eq row27719Orientation.signs 32 34 0x32515341524132415421432154603250213064204310321042a752b65096a486b26596b421b4846352639653406264515341b4905460b240642042a7a4868463a2634352b042645142515460b2406420321042a7a4866451546021306420321042a7a486b265a263526321306420321042a7a26321303210a486a3862160213064106310 box27719_7_gram45_run0_eq (run_from_eq row27719Orientation.signs 32 2 0x32515341524132415421432154603250213064204310321042a752b65096a486b26596b421b4846352639653406264515341b4905460b240642042a7a4868463a2634352 box27719_7_gram45_run32_eq (box27719_7_gram45_run64_eq))

def box27719_7_gram45 : Tree 12 := .close 66 0x32515341524132415421432154603250213064204310321042a752b65096a486b26596b421b4846352639653406264515341b4905460b240642042a7a4868463a2634352b042645142515460b2406420321042a7a4866451546021306420321042a7a486b265a263526321306420321042a7a26321303210a486a3862160213064106310
private theorem box27719_7_gram45_checked : box27719_7_gram45.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box27719_7_gram45_run (by decide +kernel)

def box27719_7_gram43 : Tree 12 := .split 19 0x3250526384b1325084b952636451b490321054b1b041549021303210b165b065506121606310 0 6 (137144582048527) box27719_7_gram44 box27719_7_gram45
private theorem box27719_7_gram43_checked : box27719_7_gram43.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram35_right = true :=
  Tree.checkToFrom_split_eq box27719_7_gram43_run box27719_7_gram43_left_eq box27719_7_gram43_right_eq box27719_7_gram44_checked box27719_7_gram45_checked

def box27719_7_gram35 : Tree 12 := .split 0 0x0 1 6 (161441581636485) box27719_7_gram36 box27719_7_gram43
private theorem box27719_7_gram35_checked : box27719_7_gram35.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box27719_7_gram35_run box27719_7_gram35_left_eq box27719_7_gram35_right_eq box27719_7_gram36_checked box27719_7_gram43_checked

private theorem box27719_7_gram46_run : box27719_7_gram34_right.bind (run row27719Orientation.signs 0 0x0) = box27719_7_gram34_right :=
  run_from_zero row27719Orientation.signs 0 box27719_7_gram34_right

private def box27719_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram34_right 0 0 1 6 (161441581636485) false).map Grid.toRows)
private def box27719_7_gram46_left : Option (Grid 12) := box27719_7_gram46_leftRows.map Grid.ofRows
private theorem box27719_7_gram46_left_eq : splitChild? row27719Orientation.signs box27719_7_gram34_right 0 0 1 6 (161441581636485) false = box27719_7_gram46_left := by decide +kernel

private def box27719_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram34_right 0 0 1 6 (161441581636485) true).map Grid.toRows)
private def box27719_7_gram46_right : Option (Grid 12) := box27719_7_gram46_rightRows.map Grid.ofRows
private theorem box27719_7_gram46_right_eq : splitChild? row27719Orientation.signs box27719_7_gram34_right 0 0 1 6 (161441581636485) true = box27719_7_gram46_right := by decide +kernel

private def box27719_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram46_left.bind (run row27719Orientation.signs 1 0xb165))).map Grid.toRows)
private def box27719_7_gram47_run0 : Option (Grid 12) := box27719_7_gram47_run0Rows.map Grid.ofRows
private theorem box27719_7_gram47_run0_eq : (box27719_7_gram46_left.bind (run row27719Orientation.signs 1 0xb165)) = box27719_7_gram47_run0 := by decide +kernel

private theorem box27719_7_gram47_run : box27719_7_gram46_left.bind (run row27719Orientation.signs 1 0xb165) = box27719_7_gram47_run0 :=
  box27719_7_gram47_run0_eq

private def box27719_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram47_run0 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box27719_7_gram47_left : Option (Grid 12) := box27719_7_gram47_leftRows.map Grid.ofRows
private theorem box27719_7_gram47_left_eq : splitChild? row27719Orientation.signs box27719_7_gram47_run0 0 0 0 6 (183543774278826) false = box27719_7_gram47_left := by decide +kernel

private def box27719_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram47_run0 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box27719_7_gram47_right : Option (Grid 12) := box27719_7_gram47_rightRows.map Grid.ofRows
private theorem box27719_7_gram47_right_eq : splitChild? row27719Orientation.signs box27719_7_gram47_run0 0 0 0 6 (183543774278826) true = box27719_7_gram47_right := by decide +kernel

private def box27719_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram47_left.bind (run row27719Orientation.signs 8 0x84b9b490b061b4515490b06550612160))).map Grid.toRows)
private def box27719_7_gram48_run0 : Option (Grid 12) := box27719_7_gram48_run0Rows.map Grid.ofRows
private theorem box27719_7_gram48_run0_eq : (box27719_7_gram47_left.bind (run row27719Orientation.signs 8 0x84b9b490b061b4515490b06550612160)) = box27719_7_gram48_run0 := by decide +kernel

private theorem box27719_7_gram48_run : box27719_7_gram47_left.bind (run row27719Orientation.signs 8 0x84b9b490b061b4515490b06550612160) = box27719_7_gram48_run0 :=
  box27719_7_gram48_run0_eq

private def box27719_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram48_run0 0 0 1 6 (138790687257739) false).map Grid.toRows)
private def box27719_7_gram48_left : Option (Grid 12) := box27719_7_gram48_leftRows.map Grid.ofRows
private theorem box27719_7_gram48_left_eq : splitChild? row27719Orientation.signs box27719_7_gram48_run0 0 0 1 6 (138790687257739) false = box27719_7_gram48_left := by decide +kernel

private def box27719_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram48_run0 0 0 1 6 (138790687257739) true).map Grid.toRows)
private def box27719_7_gram48_right : Option (Grid 12) := box27719_7_gram48_rightRows.map Grid.ofRows
private theorem box27719_7_gram48_right_eq : splitChild? row27719Orientation.signs box27719_7_gram48_run0 0 0 1 6 (138790687257739) true = box27719_7_gram48_right := by decide +kernel

private def box27719_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram48_left.bind (run row27719Orientation.signs 16 0x42a7a486a26384b164b142b1b261b4903250a386b1655261b061506164516310))).map Grid.toRows)
private def box27719_7_gram49_run0 : Option (Grid 12) := box27719_7_gram49_run0Rows.map Grid.ofRows
private theorem box27719_7_gram49_run0_eq : (box27719_7_gram48_left.bind (run row27719Orientation.signs 16 0x42a7a486a26384b164b142b1b261b4903250a386b1655261b061506164516310)) = box27719_7_gram49_run0 := by decide +kernel

private theorem box27719_7_gram49_run : box27719_7_gram48_left.bind (run row27719Orientation.signs 16 0x42a7a486a26384b164b142b1b261b4903250a386b1655261b061506164516310) = box27719_7_gram49_run0 :=
  box27719_7_gram49_run0_eq

def box27719_7_gram49 : Tree 12 := .close 16 0x42a7a486a26384b164b142b1b261b4903250a386b1655261b061506164516310
private theorem box27719_7_gram49_checked : box27719_7_gram49.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram49_run (by decide +kernel)

private def box27719_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram48_right.bind (run row27719Orientation.signs 16 0x42a7a486a26384b164b142b1b2616451b4903250a386b1655261b06150616310))).map Grid.toRows)
private def box27719_7_gram50_run0 : Option (Grid 12) := box27719_7_gram50_run0Rows.map Grid.ofRows
private theorem box27719_7_gram50_run0_eq : (box27719_7_gram48_right.bind (run row27719Orientation.signs 16 0x42a7a486a26384b164b142b1b2616451b4903250a386b1655261b06150616310)) = box27719_7_gram50_run0 := by decide +kernel

private theorem box27719_7_gram50_run : box27719_7_gram48_right.bind (run row27719Orientation.signs 16 0x42a7a486a26384b164b142b1b2616451b4903250a386b1655261b06150616310) = box27719_7_gram50_run0 :=
  box27719_7_gram50_run0_eq

def box27719_7_gram50 : Tree 12 := .close 16 0x42a7a486a26384b164b142b1b2616451b4903250a386b1655261b06150616310
private theorem box27719_7_gram50_checked : box27719_7_gram50.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram48_right = true :=
  Tree.checkToFrom_close_eq box27719_7_gram50_run (by decide +kernel)

def box27719_7_gram48 : Tree 12 := .split 8 0x84b9b490b061b4515490b06550612160 1 6 (138790687257739) box27719_7_gram49 box27719_7_gram50
private theorem box27719_7_gram48_checked : box27719_7_gram48.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box27719_7_gram48_run box27719_7_gram48_left_eq box27719_7_gram48_right_eq box27719_7_gram49_checked box27719_7_gram50_checked

private def box27719_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram47_right.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_7_gram51_run0 : Option (Grid 12) := box27719_7_gram51_run0Rows.map Grid.ofRows
private theorem box27719_7_gram51_run0_eq : (box27719_7_gram47_right.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_7_gram51_run0 := by decide +kernel

private theorem box27719_7_gram51_run : box27719_7_gram47_right.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_7_gram51_run0 :=
  box27719_7_gram51_run0_eq

private def box27719_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram51_run0 0 0 1 6 (138790687257739) false).map Grid.toRows)
private def box27719_7_gram51_left : Option (Grid 12) := box27719_7_gram51_leftRows.map Grid.ofRows
private theorem box27719_7_gram51_left_eq : splitChild? row27719Orientation.signs box27719_7_gram51_run0 0 0 1 6 (138790687257739) false = box27719_7_gram51_left := by decide +kernel

private def box27719_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram51_run0 0 0 1 6 (138790687257739) true).map Grid.toRows)
private def box27719_7_gram51_right : Option (Grid 12) := box27719_7_gram51_rightRows.map Grid.ofRows
private theorem box27719_7_gram51_right_eq : splitChild? row27719Orientation.signs box27719_7_gram51_run0 0 0 1 6 (138790687257739) true = box27719_7_gram51_right := by decide +kernel

private def box27719_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram51_left.bind (run row27719Orientation.signs 20 0xb42042a7a486a26384b164b1b49084b9b261b0616451b49054903210a386b165b061506121606310))).map Grid.toRows)
private def box27719_7_gram52_run0 : Option (Grid 12) := box27719_7_gram52_run0Rows.map Grid.ofRows
private theorem box27719_7_gram52_run0_eq : (box27719_7_gram51_left.bind (run row27719Orientation.signs 20 0xb42042a7a486a26384b164b1b49084b9b261b0616451b49054903210a386b165b061506121606310)) = box27719_7_gram52_run0 := by decide +kernel

private theorem box27719_7_gram52_run : box27719_7_gram51_left.bind (run row27719Orientation.signs 20 0xb42042a7a486a26384b164b1b49084b9b261b0616451b49054903210a386b165b061506121606310) = box27719_7_gram52_run0 :=
  box27719_7_gram52_run0_eq

def box27719_7_gram52 : Tree 12 := .close 20 0xb42042a7a486a26384b164b1b49084b9b261b0616451b49054903210a386b165b061506121606310
private theorem box27719_7_gram52_checked : box27719_7_gram52.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram52_run (by decide +kernel)

private def box27719_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram51_right.bind (run row27719Orientation.signs 22 0x642042a7a486a26384b164b142b1b49084b9b261b0616451b4905490b4103210a386b165b061506121606310))).map Grid.toRows)
private def box27719_7_gram53_run0 : Option (Grid 12) := box27719_7_gram53_run0Rows.map Grid.ofRows
private theorem box27719_7_gram53_run0_eq : (box27719_7_gram51_right.bind (run row27719Orientation.signs 22 0x642042a7a486a26384b164b142b1b49084b9b261b0616451b4905490b4103210a386b165b061506121606310)) = box27719_7_gram53_run0 := by decide +kernel

private theorem box27719_7_gram53_run : box27719_7_gram51_right.bind (run row27719Orientation.signs 22 0x642042a7a486a26384b164b142b1b49084b9b261b0616451b4905490b4103210a386b165b061506121606310) = box27719_7_gram53_run0 :=
  box27719_7_gram53_run0_eq

def box27719_7_gram53 : Tree 12 := .close 22 0x642042a7a486a26384b164b142b1b49084b9b261b0616451b4905490b4103210a386b165b061506121606310
private theorem box27719_7_gram53_checked : box27719_7_gram53.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box27719_7_gram53_run (by decide +kernel)

def box27719_7_gram51 : Tree 12 := .split 2 0xb0655061 1 6 (138790687257739) box27719_7_gram52 box27719_7_gram53
private theorem box27719_7_gram51_checked : box27719_7_gram51.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram47_right = true :=
  Tree.checkToFrom_split_eq box27719_7_gram51_run box27719_7_gram51_left_eq box27719_7_gram51_right_eq box27719_7_gram52_checked box27719_7_gram53_checked

def box27719_7_gram47 : Tree 12 := .split 1 0xb165 0 6 (183543774278826) box27719_7_gram48 box27719_7_gram51
private theorem box27719_7_gram47_checked : box27719_7_gram47.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box27719_7_gram47_run box27719_7_gram47_left_eq box27719_7_gram47_right_eq box27719_7_gram48_checked box27719_7_gram51_checked

private def box27719_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram46_right.bind (run row27719Orientation.signs 6 0x54b1a3b8b365b16550616310))).map Grid.toRows)
private def box27719_7_gram54_run0 : Option (Grid 12) := box27719_7_gram54_run0Rows.map Grid.ofRows
private theorem box27719_7_gram54_run0_eq : (box27719_7_gram46_right.bind (run row27719Orientation.signs 6 0x54b1a3b8b365b16550616310)) = box27719_7_gram54_run0 := by decide +kernel

private theorem box27719_7_gram54_run : box27719_7_gram46_right.bind (run row27719Orientation.signs 6 0x54b1a3b8b365b16550616310) = box27719_7_gram54_run0 :=
  box27719_7_gram54_run0_eq

private def box27719_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram54_run0 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box27719_7_gram54_left : Option (Grid 12) := box27719_7_gram54_leftRows.map Grid.ofRows
private theorem box27719_7_gram54_left_eq : splitChild? row27719Orientation.signs box27719_7_gram54_run0 0 0 0 6 (183543774278826) false = box27719_7_gram54_left := by decide +kernel

private def box27719_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram54_run0 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box27719_7_gram54_right : Option (Grid 12) := box27719_7_gram54_rightRows.map Grid.ofRows
private theorem box27719_7_gram54_right_eq : splitChild? row27719Orientation.signs box27719_7_gram54_run0 0 0 0 6 (183543774278826) true = box27719_7_gram54_right := by decide +kernel

private def box27719_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram54_left.bind (run row27719Orientation.signs 8 0x32505263325052633210506121606310))).map Grid.toRows)
private def box27719_7_gram55_run0 : Option (Grid 12) := box27719_7_gram55_run0Rows.map Grid.ofRows
private theorem box27719_7_gram55_run0_eq : (box27719_7_gram54_left.bind (run row27719Orientation.signs 8 0x32505263325052633210506121606310)) = box27719_7_gram55_run0 := by decide +kernel

private theorem box27719_7_gram55_run : box27719_7_gram54_left.bind (run row27719Orientation.signs 8 0x32505263325052633210506121606310) = box27719_7_gram55_run0 :=
  box27719_7_gram55_run0_eq

private def box27719_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram55_run0 0 0 1 6 (184092476015230) false).map Grid.toRows)
private def box27719_7_gram55_left : Option (Grid 12) := box27719_7_gram55_leftRows.map Grid.ofRows
private theorem box27719_7_gram55_left_eq : splitChild? row27719Orientation.signs box27719_7_gram55_run0 0 0 1 6 (184092476015230) false = box27719_7_gram55_left := by decide +kernel

private def box27719_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram55_run0 0 0 1 6 (184092476015230) true).map Grid.toRows)
private def box27719_7_gram55_right : Option (Grid 12) := box27719_7_gram55_rightRows.map Grid.ofRows
private theorem box27719_7_gram55_right_eq : splitChild? row27719Orientation.signs box27719_7_gram55_run0 0 0 1 6 (184092476015230) true = box27719_7_gram55_right := by decide +kernel

private def box27719_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram55_left.bind (run row27719Orientation.signs 16 0x64516420542042a7a463a263526354b1645154903250a386b165526350616310))).map Grid.toRows)
private def box27719_7_gram56_run0 : Option (Grid 12) := box27719_7_gram56_run0Rows.map Grid.ofRows
private theorem box27719_7_gram56_run0_eq : (box27719_7_gram55_left.bind (run row27719Orientation.signs 16 0x64516420542042a7a463a263526354b1645154903250a386b165526350616310)) = box27719_7_gram56_run0 := by decide +kernel

private theorem box27719_7_gram56_run : box27719_7_gram55_left.bind (run row27719Orientation.signs 16 0x64516420542042a7a463a263526354b1645154903250a386b165526350616310) = box27719_7_gram56_run0 :=
  box27719_7_gram56_run0_eq

def box27719_7_gram56 : Tree 12 := .close 16 0x64516420542042a7a463a263526354b1645154903250a386b165526350616310
private theorem box27719_7_gram56_checked : box27719_7_gram56.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram55_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram56_run (by decide +kernel)

private def box27719_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram55_right.bind (run row27719Orientation.signs 17 0x60426451542042a7a463a263526354b16451549043503250a386b165526350616310))).map Grid.toRows)
private def box27719_7_gram57_run0 : Option (Grid 12) := box27719_7_gram57_run0Rows.map Grid.ofRows
private theorem box27719_7_gram57_run0_eq : (box27719_7_gram55_right.bind (run row27719Orientation.signs 17 0x60426451542042a7a463a263526354b16451549043503250a386b165526350616310)) = box27719_7_gram57_run0 := by decide +kernel

private theorem box27719_7_gram57_run : box27719_7_gram55_right.bind (run row27719Orientation.signs 17 0x60426451542042a7a463a263526354b16451549043503250a386b165526350616310) = box27719_7_gram57_run0 :=
  box27719_7_gram57_run0_eq

def box27719_7_gram57 : Tree 12 := .close 17 0x60426451542042a7a463a263526354b16451549043503250a386b165526350616310
private theorem box27719_7_gram57_checked : box27719_7_gram57.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram55_right = true :=
  Tree.checkToFrom_close_eq box27719_7_gram57_run (by decide +kernel)

def box27719_7_gram55 : Tree 12 := .split 8 0x32505263325052633210506121606310 1 6 (184092476015230) box27719_7_gram56 box27719_7_gram57
private theorem box27719_7_gram55_checked : box27719_7_gram55.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram54_left = true :=
  Tree.checkToFrom_split_eq box27719_7_gram55_run box27719_7_gram55_left_eq box27719_7_gram55_right_eq box27719_7_gram56_checked box27719_7_gram57_checked

private def box27719_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram54_right.bind (run row27719Orientation.signs 9 0x5062b4515263549032105260506221606310))).map Grid.toRows)
private def box27719_7_gram58_run0 : Option (Grid 12) := box27719_7_gram58_run0Rows.map Grid.ofRows
private theorem box27719_7_gram58_run0_eq : (box27719_7_gram54_right.bind (run row27719Orientation.signs 9 0x5062b4515263549032105260506221606310)) = box27719_7_gram58_run0 := by decide +kernel

private theorem box27719_7_gram58_run : box27719_7_gram54_right.bind (run row27719Orientation.signs 9 0x5062b4515263549032105260506221606310) = box27719_7_gram58_run0 :=
  box27719_7_gram58_run0_eq

private def box27719_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram58_run0 0 0 1 6 (184092476015230) false).map Grid.toRows)
private def box27719_7_gram58_left : Option (Grid 12) := box27719_7_gram58_leftRows.map Grid.ofRows
private theorem box27719_7_gram58_left_eq : splitChild? row27719Orientation.signs box27719_7_gram58_run0 0 0 1 6 (184092476015230) false = box27719_7_gram58_left := by decide +kernel

private def box27719_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram58_run0 0 0 1 6 (184092476015230) true).map Grid.toRows)
private def box27719_7_gram58_right : Option (Grid 12) := box27719_7_gram58_rightRows.map Grid.ofRows
private theorem box27719_7_gram58_right_eq : splitChild? row27719Orientation.signs box27719_7_gram58_run0 0 0 1 6 (184092476015230) true = box27719_7_gram58_right := by decide +kernel

private def box27719_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram58_left.bind (run row27719Orientation.signs 31 0x64516420542042a7a486506284b164b16451b49084b9a2635263905350625321b490549032502165526354b1b0613250a386b165b0655263506121606310))).map Grid.toRows)
private def box27719_7_gram59_run0 : Option (Grid 12) := box27719_7_gram59_run0Rows.map Grid.ofRows
private theorem box27719_7_gram59_run0_eq : (box27719_7_gram58_left.bind (run row27719Orientation.signs 31 0x64516420542042a7a486506284b164b16451b49084b9a2635263905350625321b490549032502165526354b1b0613250a386b165b0655263506121606310)) = box27719_7_gram59_run0 := by decide +kernel

private theorem box27719_7_gram59_run : box27719_7_gram58_left.bind (run row27719Orientation.signs 31 0x64516420542042a7a486506284b164b16451b49084b9a2635263905350625321b490549032502165526354b1b0613250a386b165b0655263506121606310) = box27719_7_gram59_run0 :=
  box27719_7_gram59_run0_eq

def box27719_7_gram59 : Tree 12 := .close 31 0x64516420542042a7a486506284b164b16451b49084b9a2635263905350625321b490549032502165526354b1b0613250a386b165b0655263506121606310
private theorem box27719_7_gram59_checked : box27719_7_gram59.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram58_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram59_run (by decide +kernel)

private def box27719_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram58_right.bind (run row27719Orientation.signs 24 0x506264515490321021655263532132102165b0655263506232102165526354b1b4103210a386b1652165b06550616310))).map Grid.toRows)
private def box27719_7_gram60_run0 : Option (Grid 12) := box27719_7_gram60_run0Rows.map Grid.ofRows
private theorem box27719_7_gram60_run0_eq : (box27719_7_gram58_right.bind (run row27719Orientation.signs 24 0x506264515490321021655263532132102165b0655263506232102165526354b1b4103210a386b1652165b06550616310)) = box27719_7_gram60_run0 := by decide +kernel

private theorem box27719_7_gram60_run : box27719_7_gram58_right.bind (run row27719Orientation.signs 24 0x506264515490321021655263532132102165b0655263506232102165526354b1b4103210a386b1652165b06550616310) = box27719_7_gram60_run0 :=
  box27719_7_gram60_run0_eq

private def box27719_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram60_run0 0 0 0 6 (195143572336401) false).map Grid.toRows)
private def box27719_7_gram60_left : Option (Grid 12) := box27719_7_gram60_leftRows.map Grid.ofRows
private theorem box27719_7_gram60_left_eq : splitChild? row27719Orientation.signs box27719_7_gram60_run0 0 0 0 6 (195143572336401) false = box27719_7_gram60_left := by decide +kernel

private def box27719_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_7_gram60_run0 0 0 0 6 (195143572336401) true).map Grid.toRows)
private def box27719_7_gram60_right : Option (Grid 12) := box27719_7_gram60_rightRows.map Grid.ofRows
private theorem box27719_7_gram60_right_eq : splitChild? row27719Orientation.signs box27719_7_gram60_run0 0 0 0 6 (195143572336401) true = box27719_7_gram60_right := by decide +kernel

private def box27719_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram60_left.bind (run row27719Orientation.signs 31 0x42a7a486a274a463a653a253a47284b16451532142b0b4905490321084b942a7a386b2652165b065a463a263526390535061b251b0515321b49021606310))).map Grid.toRows)
private def box27719_7_gram61_run0 : Option (Grid 12) := box27719_7_gram61_run0Rows.map Grid.ofRows
private theorem box27719_7_gram61_run0_eq : (box27719_7_gram60_left.bind (run row27719Orientation.signs 31 0x42a7a486a274a463a653a253a47284b16451532142b0b4905490321084b942a7a386b2652165b065a463a263526390535061b251b0515321b49021606310)) = box27719_7_gram61_run0 := by decide +kernel

private theorem box27719_7_gram61_run : box27719_7_gram60_left.bind (run row27719Orientation.signs 31 0x42a7a486a274a463a653a253a47284b16451532142b0b4905490321084b942a7a386b2652165b065a463a263526390535061b251b0515321b49021606310) = box27719_7_gram61_run0 :=
  box27719_7_gram61_run0_eq

def box27719_7_gram61 : Tree 12 := .close 31 0x42a7a486a274a463a653a253a47284b16451532142b0b4905490321084b942a7a386b2652165b065a463a263526390535061b251b0515321b49021606310
private theorem box27719_7_gram61_checked : box27719_7_gram61.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram60_left = true :=
  Tree.checkToFrom_close_eq box27719_7_gram61_run (by decide +kernel)

private def box27719_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_7_gram60_right.bind (run row27719Orientation.signs 21 0x42a7a486a25384b1645142b0b4905490321084b9a386b265b065526390535062b2515321b49021606310))).map Grid.toRows)
private def box27719_7_gram62_run0 : Option (Grid 12) := box27719_7_gram62_run0Rows.map Grid.ofRows
private theorem box27719_7_gram62_run0_eq : (box27719_7_gram60_right.bind (run row27719Orientation.signs 21 0x42a7a486a25384b1645142b0b4905490321084b9a386b265b065526390535062b2515321b49021606310)) = box27719_7_gram62_run0 := by decide +kernel

private theorem box27719_7_gram62_run : box27719_7_gram60_right.bind (run row27719Orientation.signs 21 0x42a7a486a25384b1645142b0b4905490321084b9a386b265b065526390535062b2515321b49021606310) = box27719_7_gram62_run0 :=
  box27719_7_gram62_run0_eq

def box27719_7_gram62 : Tree 12 := .close 21 0x42a7a486a25384b1645142b0b4905490321084b9a386b265b065526390535062b2515321b49021606310
private theorem box27719_7_gram62_checked : box27719_7_gram62.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram60_right = true :=
  Tree.checkToFrom_close_eq box27719_7_gram62_run (by decide +kernel)

def box27719_7_gram60 : Tree 12 := .split 24 0x506264515490321021655263532132102165b0655263506232102165526354b1b4103210a386b1652165b06550616310 0 6 (195143572336401) box27719_7_gram61 box27719_7_gram62
private theorem box27719_7_gram60_checked : box27719_7_gram60.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram58_right = true :=
  Tree.checkToFrom_split_eq box27719_7_gram60_run box27719_7_gram60_left_eq box27719_7_gram60_right_eq box27719_7_gram61_checked box27719_7_gram62_checked

def box27719_7_gram58 : Tree 12 := .split 9 0x5062b4515263549032105260506221606310 1 6 (184092476015230) box27719_7_gram59 box27719_7_gram60
private theorem box27719_7_gram58_checked : box27719_7_gram58.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram54_right = true :=
  Tree.checkToFrom_split_eq box27719_7_gram58_run box27719_7_gram58_left_eq box27719_7_gram58_right_eq box27719_7_gram59_checked box27719_7_gram60_checked

def box27719_7_gram54 : Tree 12 := .split 6 0x54b1a3b8b365b16550616310 0 6 (183543774278826) box27719_7_gram55 box27719_7_gram58
private theorem box27719_7_gram54_checked : box27719_7_gram54.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram46_right = true :=
  Tree.checkToFrom_split_eq box27719_7_gram54_run box27719_7_gram54_left_eq box27719_7_gram54_right_eq box27719_7_gram55_checked box27719_7_gram58_checked

def box27719_7_gram46 : Tree 12 := .split 0 0x0 1 6 (161441581636485) box27719_7_gram47 box27719_7_gram54
private theorem box27719_7_gram46_checked : box27719_7_gram46.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box27719_7_gram46_run box27719_7_gram46_left_eq box27719_7_gram46_right_eq box27719_7_gram47_checked box27719_7_gram54_checked

def box27719_7_gram34 : Tree 12 := .split 0 0x0 0 6 (160344178163677) box27719_7_gram35 box27719_7_gram46
theorem box27719_7_gram34_checked : box27719_7_gram34.checkToFrom row27719Orientation.signs (fun _ => false) box27719_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_7_gram34_run box27719_7_gram34_left_eq box27719_7_gram34_right_eq box27719_7_gram35_checked box27719_7_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
