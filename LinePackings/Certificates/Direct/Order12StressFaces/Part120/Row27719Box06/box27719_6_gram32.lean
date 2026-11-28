module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box06.Bounds

/-! # Gram checks for row 27719 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_6_gram32_run : box27719_6_gram8_right.bind (run row27719Orientation.signs 0 0x0) = box27719_6_gram8_right :=
  run_from_zero row27719Orientation.signs 0 box27719_6_gram8_right

private def box27719_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram8_right 0 0 0 6 (159796477886776) false).map Grid.toRows)
private def box27719_6_gram32_left : Option (Grid 12) := box27719_6_gram32_leftRows.map Grid.ofRows
private theorem box27719_6_gram32_left_eq : splitChild? row27719Orientation.signs box27719_6_gram8_right 0 0 0 6 (159796477886776) false = box27719_6_gram32_left := by decide +kernel

private def box27719_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram8_right 0 0 0 6 (159796477886776) true).map Grid.toRows)
private def box27719_6_gram32_right : Option (Grid 12) := box27719_6_gram32_rightRows.map Grid.ofRows
private theorem box27719_6_gram32_right_eq : splitChild? row27719Orientation.signs box27719_6_gram8_right 0 0 0 6 (159796477886776) true = box27719_6_gram32_right := by decide +kernel

private theorem box27719_6_gram33_run : box27719_6_gram32_left.bind (run row27719Orientation.signs 0 0x0) = box27719_6_gram32_left :=
  run_from_zero row27719Orientation.signs 0 box27719_6_gram32_left

private def box27719_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram32_left 0 0 1 6 (160910657686000) false).map Grid.toRows)
private def box27719_6_gram33_left : Option (Grid 12) := box27719_6_gram33_leftRows.map Grid.ofRows
private theorem box27719_6_gram33_left_eq : splitChild? row27719Orientation.signs box27719_6_gram32_left 0 0 1 6 (160910657686000) false = box27719_6_gram33_left := by decide +kernel

private def box27719_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram32_left 0 0 1 6 (160910657686000) true).map Grid.toRows)
private def box27719_6_gram33_right : Option (Grid 12) := box27719_6_gram33_rightRows.map Grid.ofRows
private theorem box27719_6_gram33_right_eq : splitChild? row27719Orientation.signs box27719_6_gram32_left 0 0 1 6 (160910657686000) true = box27719_6_gram33_right := by decide +kernel

private def box27719_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram33_left.bind (run row27719Orientation.signs 10 0x645184b954b1b061b4905490b165b06580615061))).map Grid.toRows)
private def box27719_6_gram34_run0 : Option (Grid 12) := box27719_6_gram34_run0Rows.map Grid.ofRows
private theorem box27719_6_gram34_run0_eq : (box27719_6_gram33_left.bind (run row27719Orientation.signs 10 0x645184b954b1b061b4905490b165b06580615061)) = box27719_6_gram34_run0 := by decide +kernel

private theorem box27719_6_gram34_run : box27719_6_gram33_left.bind (run row27719Orientation.signs 10 0x645184b954b1b061b4905490b165b06580615061) = box27719_6_gram34_run0 :=
  box27719_6_gram34_run0_eq

private def box27719_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram34_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27719_6_gram34_left : Option (Grid 12) := box27719_6_gram34_leftRows.map Grid.ofRows
private theorem box27719_6_gram34_left_eq : splitChild? row27719Orientation.signs box27719_6_gram34_run0 0 0 0 6 (136507749586643) false = box27719_6_gram34_left := by decide +kernel

private def box27719_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram34_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27719_6_gram34_right : Option (Grid 12) := box27719_6_gram34_rightRows.map Grid.ofRows
private theorem box27719_6_gram34_right_eq : splitChild? row27719Orientation.signs box27719_6_gram34_run0 0 0 0 6 (136507749586643) true = box27719_6_gram34_right := by decide +kernel

private def box27719_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram34_left.bind (run row27719Orientation.signs 32 0x54b1b46154615460642042a7a4866420641042a7a263406242b1b261321042a7a26321303210a48684b164b1b490213064103210a386b26540b1b061526021606310))).map Grid.toRows)
private def box27719_6_gram35_run0 : Option (Grid 12) := box27719_6_gram35_run0Rows.map Grid.ofRows
private theorem box27719_6_gram35_run0_eq : (box27719_6_gram34_left.bind (run row27719Orientation.signs 32 0x54b1b46154615460642042a7a4866420641042a7a263406242b1b261321042a7a26321303210a48684b164b1b490213064103210a386b26540b1b061526021606310)) = box27719_6_gram35_run0 := by decide +kernel

private def box27719_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram35_run0.bind (run row27719Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box27719_6_gram35_run32 : Option (Grid 12) := box27719_6_gram35_run32Rows.map Grid.ofRows
private theorem box27719_6_gram35_run32_eq : (box27719_6_gram35_run0.bind (run row27719Orientation.signs 1 0x54b1)) = box27719_6_gram35_run32 := by decide +kernel

private theorem box27719_6_gram35_run : box27719_6_gram34_left.bind (run row27719Orientation.signs 33 0x54b1b46154615460642042a7a4866420641042a7a263406242b1b261321042a7a26321303210a48684b164b1b490213064103210a386b26540b1b061526021606310) = box27719_6_gram35_run32 :=
  run_from_eq row27719Orientation.signs 32 1 0x54b1b46154615460642042a7a4866420641042a7a263406242b1b261321042a7a26321303210a48684b164b1b490213064103210a386b26540b1b061526021606310 box27719_6_gram35_run0_eq (box27719_6_gram35_run32_eq)

def box27719_6_gram35 : Tree 12 := .close 33 0x54b1b46154615460642042a7a4866420641042a7a263406242b1b261321042a7a26321303210a48684b164b1b490213064103210a386b26540b1b061526021606310
private theorem box27719_6_gram35_checked : box27719_6_gram35.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram35_run (by decide +kernel)

private def box27719_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram34_right.bind (run row27719Orientation.signs 9 0x84b1b490b08332503210a386b36552606310))).map Grid.toRows)
private def box27719_6_gram36_run0 : Option (Grid 12) := box27719_6_gram36_run0Rows.map Grid.ofRows
private theorem box27719_6_gram36_run0_eq : (box27719_6_gram34_right.bind (run row27719Orientation.signs 9 0x84b1b490b08332503210a386b36552606310)) = box27719_6_gram36_run0 := by decide +kernel

private theorem box27719_6_gram36_run : box27719_6_gram34_right.bind (run row27719Orientation.signs 9 0x84b1b490b08332503210a386b36552606310) = box27719_6_gram36_run0 :=
  box27719_6_gram36_run0_eq

private def box27719_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram36_run0 0 0 1 6 (138179019285479) false).map Grid.toRows)
private def box27719_6_gram36_left : Option (Grid 12) := box27719_6_gram36_leftRows.map Grid.ofRows
private theorem box27719_6_gram36_left_eq : splitChild? row27719Orientation.signs box27719_6_gram36_run0 0 0 1 6 (138179019285479) false = box27719_6_gram36_left := by decide +kernel

private def box27719_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram36_run0 0 0 1 6 (138179019285479) true).map Grid.toRows)
private def box27719_6_gram36_right : Option (Grid 12) := box27719_6_gram36_rightRows.map Grid.ofRows
private theorem box27719_6_gram36_right_eq : splitChild? row27719Orientation.signs box27719_6_gram36_run0 0 0 1 6 (138179019285479) true = box27719_6_gram36_right := by decide +kernel

private def box27719_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram36_left.bind (run row27719Orientation.signs 14 0x42a7a486a26384b164b142b1b261b49032505261b061506121606310))).map Grid.toRows)
private def box27719_6_gram37_run0 : Option (Grid 12) := box27719_6_gram37_run0Rows.map Grid.ofRows
private theorem box27719_6_gram37_run0_eq : (box27719_6_gram36_left.bind (run row27719Orientation.signs 14 0x42a7a486a26384b164b142b1b261b49032505261b061506121606310)) = box27719_6_gram37_run0 := by decide +kernel

private theorem box27719_6_gram37_run : box27719_6_gram36_left.bind (run row27719Orientation.signs 14 0x42a7a486a26384b164b142b1b261b49032505261b061506121606310) = box27719_6_gram37_run0 :=
  box27719_6_gram37_run0_eq

def box27719_6_gram37 : Tree 12 := .close 14 0x42a7a486a26384b164b142b1b261b49032505261b061506121606310
private theorem box27719_6_gram37_checked : box27719_6_gram37.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram37_run (by decide +kernel)

private def box27719_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram36_right.bind (run row27719Orientation.signs 13 0x604264b142b1b461b261642042a7a486b165a26364b121606310))).map Grid.toRows)
private def box27719_6_gram38_run0 : Option (Grid 12) := box27719_6_gram38_run0Rows.map Grid.ofRows
private theorem box27719_6_gram38_run0_eq : (box27719_6_gram36_right.bind (run row27719Orientation.signs 13 0x604264b142b1b461b261642042a7a486b165a26364b121606310)) = box27719_6_gram38_run0 := by decide +kernel

private theorem box27719_6_gram38_run : box27719_6_gram36_right.bind (run row27719Orientation.signs 13 0x604264b142b1b461b261642042a7a486b165a26364b121606310) = box27719_6_gram38_run0 :=
  box27719_6_gram38_run0_eq

def box27719_6_gram38 : Tree 12 := .close 13 0x604264b142b1b461b261642042a7a486b165a26364b121606310
private theorem box27719_6_gram38_checked : box27719_6_gram38.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box27719_6_gram38_run (by decide +kernel)

def box27719_6_gram36 : Tree 12 := .split 9 0x84b1b490b08332503210a386b36552606310 1 6 (138179019285479) box27719_6_gram37 box27719_6_gram38
private theorem box27719_6_gram36_checked : box27719_6_gram36.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box27719_6_gram36_run box27719_6_gram36_left_eq box27719_6_gram36_right_eq box27719_6_gram37_checked box27719_6_gram38_checked

def box27719_6_gram34 : Tree 12 := .split 10 0x645184b954b1b061b4905490b165b06580615061 0 6 (136507749586643) box27719_6_gram35 box27719_6_gram36
private theorem box27719_6_gram34_checked : box27719_6_gram34.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box27719_6_gram34_run box27719_6_gram34_left_eq box27719_6_gram34_right_eq box27719_6_gram35_checked box27719_6_gram36_checked

private def box27719_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram33_right.bind (run row27719Orientation.signs 27 0x42a7a2635263325021305263325052633250a486526384b16451b4903250321084b954b1b041b49054905260a386b165b06550616310))).map Grid.toRows)
private def box27719_6_gram39_run0 : Option (Grid 12) := box27719_6_gram39_run0Rows.map Grid.ofRows
private theorem box27719_6_gram39_run0_eq : (box27719_6_gram33_right.bind (run row27719Orientation.signs 27 0x42a7a2635263325021305263325052633250a486526384b16451b4903250321084b954b1b041b49054905260a386b165b06550616310)) = box27719_6_gram39_run0 := by decide +kernel

private theorem box27719_6_gram39_run : box27719_6_gram33_right.bind (run row27719Orientation.signs 27 0x42a7a2635263325021305263325052633250a486526384b16451b4903250321084b954b1b041b49054905260a386b165b06550616310) = box27719_6_gram39_run0 :=
  box27719_6_gram39_run0_eq

private def box27719_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram39_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box27719_6_gram39_left : Option (Grid 12) := box27719_6_gram39_leftRows.map Grid.ofRows
private theorem box27719_6_gram39_left_eq : splitChild? row27719Orientation.signs box27719_6_gram39_run0 0 0 0 6 (136507749586643) false = box27719_6_gram39_left := by decide +kernel

private def box27719_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram39_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box27719_6_gram39_right : Option (Grid 12) := box27719_6_gram39_rightRows.map Grid.ofRows
private theorem box27719_6_gram39_right_eq : splitChild? row27719Orientation.signs box27719_6_gram39_run0 0 0 0 6 (136507749586643) true = box27719_6_gram39_right := by decide +kernel

private def box27719_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram39_left.bind (run row27719Orientation.signs 24 0x42a7a486a2748463a263a472645142515460213064206320321042a7a486a386a2636451546021606320612064106310))).map Grid.toRows)
private def box27719_6_gram40_run0 : Option (Grid 12) := box27719_6_gram40_run0Rows.map Grid.ofRows
private theorem box27719_6_gram40_run0_eq : (box27719_6_gram39_left.bind (run row27719Orientation.signs 24 0x42a7a486a2748463a263a472645142515460213064206320321042a7a486a386a2636451546021606320612064106310)) = box27719_6_gram40_run0 := by decide +kernel

private theorem box27719_6_gram40_run : box27719_6_gram39_left.bind (run row27719Orientation.signs 24 0x42a7a486a2748463a263a472645142515460213064206320321042a7a486a386a2636451546021606320612064106310) = box27719_6_gram40_run0 :=
  box27719_6_gram40_run0_eq

def box27719_6_gram40 : Tree 12 := .close 24 0x42a7a486a2748463a263a472645142515460213064206320321042a7a486a386a2636451546021606320612064106310
private theorem box27719_6_gram40_checked : box27719_6_gram40.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram40_run (by decide +kernel)

private def box27719_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram39_right.bind (run row27719Orientation.signs 30 0x642042a7a4868463a263a472406243526451425164205420321042a7a486a26352636451546021306420321042a7a486a386a2632160325064206310))).map Grid.toRows)
private def box27719_6_gram41_run0 : Option (Grid 12) := box27719_6_gram41_run0Rows.map Grid.ofRows
private theorem box27719_6_gram41_run0_eq : (box27719_6_gram39_right.bind (run row27719Orientation.signs 30 0x642042a7a4868463a263a472406243526451425164205420321042a7a486a26352636451546021306420321042a7a486a386a2632160325064206310)) = box27719_6_gram41_run0 := by decide +kernel

private theorem box27719_6_gram41_run : box27719_6_gram39_right.bind (run row27719Orientation.signs 30 0x642042a7a4868463a263a472406243526451425164205420321042a7a486a26352636451546021306420321042a7a486a386a2632160325064206310) = box27719_6_gram41_run0 :=
  box27719_6_gram41_run0_eq

def box27719_6_gram41 : Tree 12 := .close 30 0x642042a7a4868463a263a472406243526451425164205420321042a7a486a26352636451546021306420321042a7a486a386a2632160325064206310
private theorem box27719_6_gram41_checked : box27719_6_gram41.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box27719_6_gram41_run (by decide +kernel)

def box27719_6_gram39 : Tree 12 := .split 27 0x42a7a2635263325021305263325052633250a486526384b16451b4903250321084b954b1b041b49054905260a386b165b06550616310 0 6 (136507749586643) box27719_6_gram40 box27719_6_gram41
private theorem box27719_6_gram39_checked : box27719_6_gram39.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box27719_6_gram39_run box27719_6_gram39_left_eq box27719_6_gram39_right_eq box27719_6_gram40_checked box27719_6_gram41_checked

def box27719_6_gram33 : Tree 12 := .split 0 0x0 1 6 (160910657686000) box27719_6_gram34 box27719_6_gram39
private theorem box27719_6_gram33_checked : box27719_6_gram33.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box27719_6_gram33_run box27719_6_gram33_left_eq box27719_6_gram33_right_eq box27719_6_gram34_checked box27719_6_gram39_checked

private def box27719_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram32_right.bind (run row27719Orientation.signs 3 0xa3b8b3656310))).map Grid.toRows)
private def box27719_6_gram42_run0 : Option (Grid 12) := box27719_6_gram42_run0Rows.map Grid.ofRows
private theorem box27719_6_gram42_run0_eq : (box27719_6_gram32_right.bind (run row27719Orientation.signs 3 0xa3b8b3656310)) = box27719_6_gram42_run0 := by decide +kernel

private theorem box27719_6_gram42_run : box27719_6_gram32_right.bind (run row27719Orientation.signs 3 0xa3b8b3656310) = box27719_6_gram42_run0 :=
  box27719_6_gram42_run0_eq

private def box27719_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram42_run0 0 0 1 6 (160910657686000) false).map Grid.toRows)
private def box27719_6_gram42_left : Option (Grid 12) := box27719_6_gram42_leftRows.map Grid.ofRows
private theorem box27719_6_gram42_left_eq : splitChild? row27719Orientation.signs box27719_6_gram42_run0 0 0 1 6 (160910657686000) false = box27719_6_gram42_left := by decide +kernel

private def box27719_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram42_run0 0 0 1 6 (160910657686000) true).map Grid.toRows)
private def box27719_6_gram42_right : Option (Grid 12) := box27719_6_gram42_rightRows.map Grid.ofRows
private theorem box27719_6_gram42_right_eq : splitChild? row27719Orientation.signs box27719_6_gram42_run0 0 0 1 6 (160910657686000) true = box27719_6_gram42_right := by decide +kernel

private def box27719_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram42_left.bind (run row27719Orientation.signs 1 0xb165))).map Grid.toRows)
private def box27719_6_gram43_run0 : Option (Grid 12) := box27719_6_gram43_run0Rows.map Grid.ofRows
private theorem box27719_6_gram43_run0_eq : (box27719_6_gram42_left.bind (run row27719Orientation.signs 1 0xb165)) = box27719_6_gram43_run0 := by decide +kernel

private theorem box27719_6_gram43_run : box27719_6_gram42_left.bind (run row27719Orientation.signs 1 0xb165) = box27719_6_gram43_run0 :=
  box27719_6_gram43_run0_eq

private def box27719_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram43_run0 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box27719_6_gram43_left : Option (Grid 12) := box27719_6_gram43_leftRows.map Grid.ofRows
private theorem box27719_6_gram43_left_eq : splitChild? row27719Orientation.signs box27719_6_gram43_run0 0 0 0 6 (183085206186909) false = box27719_6_gram43_left := by decide +kernel

private def box27719_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram43_run0 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box27719_6_gram43_right : Option (Grid 12) := box27719_6_gram43_rightRows.map Grid.ofRows
private theorem box27719_6_gram43_right_eq : splitChild? row27719Orientation.signs box27719_6_gram43_run0 0 0 0 6 (183085206186909) true = box27719_6_gram43_right := by decide +kernel

private def box27719_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram43_left.bind (run row27719Orientation.signs 4 0x5490b06550612160))).map Grid.toRows)
private def box27719_6_gram44_run0 : Option (Grid 12) := box27719_6_gram44_run0Rows.map Grid.ofRows
private theorem box27719_6_gram44_run0_eq : (box27719_6_gram43_left.bind (run row27719Orientation.signs 4 0x5490b06550612160)) = box27719_6_gram44_run0 := by decide +kernel

private theorem box27719_6_gram44_run : box27719_6_gram43_left.bind (run row27719Orientation.signs 4 0x5490b06550612160) = box27719_6_gram44_run0 :=
  box27719_6_gram44_run0_eq

private def box27719_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram44_run0 0 0 1 6 (138179019285479) false).map Grid.toRows)
private def box27719_6_gram44_left : Option (Grid 12) := box27719_6_gram44_leftRows.map Grid.ofRows
private theorem box27719_6_gram44_left_eq : splitChild? row27719Orientation.signs box27719_6_gram44_run0 0 0 1 6 (138179019285479) false = box27719_6_gram44_left := by decide +kernel

private def box27719_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram44_run0 0 0 1 6 (138179019285479) true).map Grid.toRows)
private def box27719_6_gram44_right : Option (Grid 12) := box27719_6_gram44_rightRows.map Grid.ofRows
private theorem box27719_6_gram44_right_eq : splitChild? row27719Orientation.signs box27719_6_gram44_run0 0 0 1 6 (138179019285479) true = box27719_6_gram44_right := by decide +kernel

private def box27719_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram44_left.bind (run row27719Orientation.signs 16 0x42a7a463a26364b142b1b4903250a386b165b2615261b0615061645121606310))).map Grid.toRows)
private def box27719_6_gram45_run0 : Option (Grid 12) := box27719_6_gram45_run0Rows.map Grid.ofRows
private theorem box27719_6_gram45_run0_eq : (box27719_6_gram44_left.bind (run row27719Orientation.signs 16 0x42a7a463a26364b142b1b4903250a386b165b2615261b0615061645121606310)) = box27719_6_gram45_run0 := by decide +kernel

private theorem box27719_6_gram45_run : box27719_6_gram44_left.bind (run row27719Orientation.signs 16 0x42a7a463a26364b142b1b4903250a386b165b2615261b0615061645121606310) = box27719_6_gram45_run0 :=
  box27719_6_gram45_run0_eq

def box27719_6_gram45 : Tree 12 := .close 16 0x42a7a463a26364b142b1b4903250a386b165b2615261b0615061645121606310
private theorem box27719_6_gram45_checked : box27719_6_gram45.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram45_run (by decide +kernel)

private def box27719_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram44_right.bind (run row27719Orientation.signs 18 0x42a7a463a26364b142b1b2616451b490325043b9a386b365b165b0655261b06150616310))).map Grid.toRows)
private def box27719_6_gram46_run0 : Option (Grid 12) := box27719_6_gram46_run0Rows.map Grid.ofRows
private theorem box27719_6_gram46_run0_eq : (box27719_6_gram44_right.bind (run row27719Orientation.signs 18 0x42a7a463a26364b142b1b2616451b490325043b9a386b365b165b0655261b06150616310)) = box27719_6_gram46_run0 := by decide +kernel

private theorem box27719_6_gram46_run : box27719_6_gram44_right.bind (run row27719Orientation.signs 18 0x42a7a463a26364b142b1b2616451b490325043b9a386b365b165b0655261b06150616310) = box27719_6_gram46_run0 :=
  box27719_6_gram46_run0_eq

def box27719_6_gram46 : Tree 12 := .close 18 0x42a7a463a26364b142b1b2616451b490325043b9a386b365b165b0655261b06150616310
private theorem box27719_6_gram46_checked : box27719_6_gram46.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box27719_6_gram46_run (by decide +kernel)

def box27719_6_gram44 : Tree 12 := .split 4 0x5490b06550612160 1 6 (138179019285479) box27719_6_gram45 box27719_6_gram46
private theorem box27719_6_gram44_checked : box27719_6_gram44.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram43_left = true :=
  Tree.checkToFrom_split_eq box27719_6_gram44_run box27719_6_gram44_left_eq box27719_6_gram44_right_eq box27719_6_gram45_checked box27719_6_gram46_checked

private def box27719_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram43_right.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_6_gram47_run0 : Option (Grid 12) := box27719_6_gram47_run0Rows.map Grid.ofRows
private theorem box27719_6_gram47_run0_eq : (box27719_6_gram43_right.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_6_gram47_run0 := by decide +kernel

private theorem box27719_6_gram47_run : box27719_6_gram43_right.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_6_gram47_run0 :=
  box27719_6_gram47_run0_eq

private def box27719_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram47_run0 0 0 1 6 (138179019285479) false).map Grid.toRows)
private def box27719_6_gram47_left : Option (Grid 12) := box27719_6_gram47_leftRows.map Grid.ofRows
private theorem box27719_6_gram47_left_eq : splitChild? row27719Orientation.signs box27719_6_gram47_run0 0 0 1 6 (138179019285479) false = box27719_6_gram47_left := by decide +kernel

private def box27719_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram47_run0 0 0 1 6 (138179019285479) true).map Grid.toRows)
private def box27719_6_gram47_right : Option (Grid 12) := box27719_6_gram47_rightRows.map Grid.ofRows
private theorem box27719_6_gram47_right_eq : splitChild? row27719Orientation.signs box27719_6_gram47_run0 0 0 1 6 (138179019285479) true = box27719_6_gram47_right := by decide +kernel

private def box27719_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram47_left.bind (run row27719Orientation.signs 19 0x42a7a486a26384b164b142b1b49084b9b261b0616451b49054903210a386b165b06121606310))).map Grid.toRows)
private def box27719_6_gram48_run0 : Option (Grid 12) := box27719_6_gram48_run0Rows.map Grid.ofRows
private theorem box27719_6_gram48_run0_eq : (box27719_6_gram47_left.bind (run row27719Orientation.signs 19 0x42a7a486a26384b164b142b1b49084b9b261b0616451b49054903210a386b165b06121606310)) = box27719_6_gram48_run0 := by decide +kernel

private theorem box27719_6_gram48_run : box27719_6_gram47_left.bind (run row27719Orientation.signs 19 0x42a7a486a26384b164b142b1b49084b9b261b0616451b49054903210a386b165b06121606310) = box27719_6_gram48_run0 :=
  box27719_6_gram48_run0_eq

def box27719_6_gram48 : Tree 12 := .close 19 0x42a7a486a26384b164b142b1b49084b9b261b0616451b49054903210a386b165b06121606310
private theorem box27719_6_gram48_checked : box27719_6_gram48.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram48_run (by decide +kernel)

private def box27719_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram47_right.bind (run row27719Orientation.signs 21 0x42a7a486a26384b164b142b1b49084b9b0616451b49054903250a386b165b2615261b061506121606310))).map Grid.toRows)
private def box27719_6_gram49_run0 : Option (Grid 12) := box27719_6_gram49_run0Rows.map Grid.ofRows
private theorem box27719_6_gram49_run0_eq : (box27719_6_gram47_right.bind (run row27719Orientation.signs 21 0x42a7a486a26384b164b142b1b49084b9b0616451b49054903250a386b165b2615261b061506121606310)) = box27719_6_gram49_run0 := by decide +kernel

private theorem box27719_6_gram49_run : box27719_6_gram47_right.bind (run row27719Orientation.signs 21 0x42a7a486a26384b164b142b1b49084b9b0616451b49054903250a386b165b2615261b061506121606310) = box27719_6_gram49_run0 :=
  box27719_6_gram49_run0_eq

def box27719_6_gram49 : Tree 12 := .close 21 0x42a7a486a26384b164b142b1b49084b9b0616451b49054903250a386b165b2615261b061506121606310
private theorem box27719_6_gram49_checked : box27719_6_gram49.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box27719_6_gram49_run (by decide +kernel)

def box27719_6_gram47 : Tree 12 := .split 2 0xb0655061 1 6 (138179019285479) box27719_6_gram48 box27719_6_gram49
private theorem box27719_6_gram47_checked : box27719_6_gram47.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box27719_6_gram47_run box27719_6_gram47_left_eq box27719_6_gram47_right_eq box27719_6_gram48_checked box27719_6_gram49_checked

def box27719_6_gram43 : Tree 12 := .split 1 0xb165 0 6 (183085206186909) box27719_6_gram44 box27719_6_gram47
private theorem box27719_6_gram43_checked : box27719_6_gram43.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box27719_6_gram43_run box27719_6_gram43_left_eq box27719_6_gram43_right_eq box27719_6_gram44_checked box27719_6_gram47_checked

private def box27719_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram42_right.bind (run row27719Orientation.signs 2 0xb1655061))).map Grid.toRows)
private def box27719_6_gram50_run0 : Option (Grid 12) := box27719_6_gram50_run0Rows.map Grid.ofRows
private theorem box27719_6_gram50_run0_eq : (box27719_6_gram42_right.bind (run row27719Orientation.signs 2 0xb1655061)) = box27719_6_gram50_run0 := by decide +kernel

private theorem box27719_6_gram50_run : box27719_6_gram42_right.bind (run row27719Orientation.signs 2 0xb1655061) = box27719_6_gram50_run0 :=
  box27719_6_gram50_run0_eq

private def box27719_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram50_run0 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box27719_6_gram50_left : Option (Grid 12) := box27719_6_gram50_leftRows.map Grid.ofRows
private theorem box27719_6_gram50_left_eq : splitChild? row27719Orientation.signs box27719_6_gram50_run0 0 0 0 6 (183085206186909) false = box27719_6_gram50_left := by decide +kernel

private def box27719_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram50_run0 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box27719_6_gram50_right : Option (Grid 12) := box27719_6_gram50_rightRows.map Grid.ofRows
private theorem box27719_6_gram50_right_eq : splitChild? row27719Orientation.signs box27719_6_gram50_run0 0 0 0 6 (183085206186909) true = box27719_6_gram50_right := by decide +kernel

private def box27719_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram50_left.bind (run row27719Orientation.signs 11 0x325052633250526354903210a386b065506121606310))).map Grid.toRows)
private def box27719_6_gram51_run0 : Option (Grid 12) := box27719_6_gram51_run0Rows.map Grid.ofRows
private theorem box27719_6_gram51_run0_eq : (box27719_6_gram50_left.bind (run row27719Orientation.signs 11 0x325052633250526354903210a386b065506121606310)) = box27719_6_gram51_run0 := by decide +kernel

private theorem box27719_6_gram51_run : box27719_6_gram50_left.bind (run row27719Orientation.signs 11 0x325052633250526354903210a386b065506121606310) = box27719_6_gram51_run0 :=
  box27719_6_gram51_run0_eq

private def box27719_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram51_run0 0 0 1 6 (183642296086521) false).map Grid.toRows)
private def box27719_6_gram51_left : Option (Grid 12) := box27719_6_gram51_leftRows.map Grid.ofRows
private theorem box27719_6_gram51_left_eq : splitChild? row27719Orientation.signs box27719_6_gram51_run0 0 0 1 6 (183642296086521) false = box27719_6_gram51_left := by decide +kernel

private def box27719_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram51_run0 0 0 1 6 (183642296086521) true).map Grid.toRows)
private def box27719_6_gram51_right : Option (Grid 12) := box27719_6_gram51_rightRows.map Grid.ofRows
private theorem box27719_6_gram51_right_eq : splitChild? row27719Orientation.signs box27719_6_gram51_run0 0 0 1 6 (183642296086521) true = box27719_6_gram51_right := by decide +kernel

private def box27719_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram51_left.bind (run row27719Orientation.signs 14 0x642042a7a463a26364b1b4903250a386b1655263b061506164516310))).map Grid.toRows)
private def box27719_6_gram52_run0 : Option (Grid 12) := box27719_6_gram52_run0Rows.map Grid.ofRows
private theorem box27719_6_gram52_run0_eq : (box27719_6_gram51_left.bind (run row27719Orientation.signs 14 0x642042a7a463a26364b1b4903250a386b1655263b061506164516310)) = box27719_6_gram52_run0 := by decide +kernel

private theorem box27719_6_gram52_run : box27719_6_gram51_left.bind (run row27719Orientation.signs 14 0x642042a7a463a26364b1b4903250a386b1655263b061506164516310) = box27719_6_gram52_run0 :=
  box27719_6_gram52_run0_eq

def box27719_6_gram52 : Tree 12 := .close 14 0x642042a7a463a26364b1b4903250a386b1655263b061506164516310
private theorem box27719_6_gram52_checked : box27719_6_gram52.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram52_run (by decide +kernel)

private def box27719_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram51_right.bind (run row27719Orientation.signs 23 0x54212130542042a72165a463a2635263435254b1645154903250642042a7a386b165a463a2635263506164516310))).map Grid.toRows)
private def box27719_6_gram53_run0 : Option (Grid 12) := box27719_6_gram53_run0Rows.map Grid.ofRows
private theorem box27719_6_gram53_run0_eq : (box27719_6_gram51_right.bind (run row27719Orientation.signs 23 0x54212130542042a72165a463a2635263435254b1645154903250642042a7a386b165a463a2635263506164516310)) = box27719_6_gram53_run0 := by decide +kernel

private theorem box27719_6_gram53_run : box27719_6_gram51_right.bind (run row27719Orientation.signs 23 0x54212130542042a72165a463a2635263435254b1645154903250642042a7a386b165a463a2635263506164516310) = box27719_6_gram53_run0 :=
  box27719_6_gram53_run0_eq

def box27719_6_gram53 : Tree 12 := .close 23 0x54212130542042a72165a463a2635263435254b1645154903250642042a7a386b165a463a2635263506164516310
private theorem box27719_6_gram53_checked : box27719_6_gram53.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box27719_6_gram53_run (by decide +kernel)

def box27719_6_gram51 : Tree 12 := .split 11 0x325052633250526354903210a386b065506121606310 1 6 (183642296086521) box27719_6_gram52 box27719_6_gram53
private theorem box27719_6_gram51_checked : box27719_6_gram51.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram50_left = true :=
  Tree.checkToFrom_split_eq box27719_6_gram51_run box27719_6_gram51_left_eq box27719_6_gram51_right_eq box27719_6_gram52_checked box27719_6_gram53_checked

private def box27719_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram50_right.bind (run row27719Orientation.signs 7 0xb065506252635260321021606310))).map Grid.toRows)
private def box27719_6_gram54_run0 : Option (Grid 12) := box27719_6_gram54_run0Rows.map Grid.ofRows
private theorem box27719_6_gram54_run0_eq : (box27719_6_gram50_right.bind (run row27719Orientation.signs 7 0xb065506252635260321021606310)) = box27719_6_gram54_run0 := by decide +kernel

private theorem box27719_6_gram54_run : box27719_6_gram50_right.bind (run row27719Orientation.signs 7 0xb065506252635260321021606310) = box27719_6_gram54_run0 :=
  box27719_6_gram54_run0_eq

private def box27719_6_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram54_run0 0 0 1 6 (183642296086521) false).map Grid.toRows)
private def box27719_6_gram54_left : Option (Grid 12) := box27719_6_gram54_leftRows.map Grid.ofRows
private theorem box27719_6_gram54_left_eq : splitChild? row27719Orientation.signs box27719_6_gram54_run0 0 0 1 6 (183642296086521) false = box27719_6_gram54_left := by decide +kernel

private def box27719_6_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram54_run0 0 0 1 6 (183642296086521) true).map Grid.toRows)
private def box27719_6_gram54_right : Option (Grid 12) := box27719_6_gram54_rightRows.map Grid.ofRows
private theorem box27719_6_gram54_right_eq : splitChild? row27719Orientation.signs box27719_6_gram54_run0 0 0 1 6 (183642296086521) true = box27719_6_gram54_right := by decide +kernel

private def box27719_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram54_left.bind (run row27719Orientation.signs 19 0x642042a7a486a26384b164b1b490325084b9b0616451b4905490b410a386b165b06150616310))).map Grid.toRows)
private def box27719_6_gram55_run0 : Option (Grid 12) := box27719_6_gram55_run0Rows.map Grid.ofRows
private theorem box27719_6_gram55_run0_eq : (box27719_6_gram54_left.bind (run row27719Orientation.signs 19 0x642042a7a486a26384b164b1b490325084b9b0616451b4905490b410a386b165b06150616310)) = box27719_6_gram55_run0 := by decide +kernel

private theorem box27719_6_gram55_run : box27719_6_gram54_left.bind (run row27719Orientation.signs 19 0x642042a7a486a26384b164b1b490325084b9b0616451b4905490b410a386b165b06150616310) = box27719_6_gram55_run0 :=
  box27719_6_gram55_run0_eq

def box27719_6_gram55 : Tree 12 := .close 19 0x642042a7a486a26384b164b1b490325084b9b0616451b4905490b410a386b165b06150616310
private theorem box27719_6_gram55_checked : box27719_6_gram55.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram54_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram55_run (by decide +kernel)

private def box27719_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram54_right.bind (run row27719Orientation.signs 16 0x321021655263506254b164515490b4103210a386b1652165b065526350616310))).map Grid.toRows)
private def box27719_6_gram56_run0 : Option (Grid 12) := box27719_6_gram56_run0Rows.map Grid.ofRows
private theorem box27719_6_gram56_run0_eq : (box27719_6_gram54_right.bind (run row27719Orientation.signs 16 0x321021655263506254b164515490b4103210a386b1652165b065526350616310)) = box27719_6_gram56_run0 := by decide +kernel

private theorem box27719_6_gram56_run : box27719_6_gram54_right.bind (run row27719Orientation.signs 16 0x321021655263506254b164515490b4103210a386b1652165b065526350616310) = box27719_6_gram56_run0 :=
  box27719_6_gram56_run0_eq

private def box27719_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram56_run0 0 0 0 6 (194729570336976) false).map Grid.toRows)
private def box27719_6_gram56_left : Option (Grid 12) := box27719_6_gram56_leftRows.map Grid.ofRows
private theorem box27719_6_gram56_left_eq : splitChild? row27719Orientation.signs box27719_6_gram56_run0 0 0 0 6 (194729570336976) false = box27719_6_gram56_left := by decide +kernel

private def box27719_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_6_gram56_run0 0 0 0 6 (194729570336976) true).map Grid.toRows)
private def box27719_6_gram56_right : Option (Grid 12) := box27719_6_gram56_rightRows.map Grid.ofRows
private theorem box27719_6_gram56_right_eq : splitChild? row27719Orientation.signs box27719_6_gram56_run0 0 0 0 6 (194729570336976) true = box27719_6_gram56_right := by decide +kernel

private def box27719_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram56_left.bind (run row27719Orientation.signs 24 0xa274a463a653a253a472435264514251532164205420321043b942a7a386b3652165a463a26352635061532121606310))).map Grid.toRows)
private def box27719_6_gram57_run0 : Option (Grid 12) := box27719_6_gram57_run0Rows.map Grid.ofRows
private theorem box27719_6_gram57_run0_eq : (box27719_6_gram56_left.bind (run row27719Orientation.signs 24 0xa274a463a653a253a472435264514251532164205420321043b942a7a386b3652165a463a26352635061532121606310)) = box27719_6_gram57_run0 := by decide +kernel

private theorem box27719_6_gram57_run : box27719_6_gram56_left.bind (run row27719Orientation.signs 24 0xa274a463a653a253a472435264514251532164205420321043b942a7a386b3652165a463a26352635061532121606310) = box27719_6_gram57_run0 :=
  box27719_6_gram57_run0_eq

def box27719_6_gram57 : Tree 12 := .close 24 0xa274a463a653a253a472435264514251532164205420321043b942a7a386b3652165a463a26352635061532121606310
private theorem box27719_6_gram57_checked : box27719_6_gram57.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram56_left = true :=
  Tree.checkToFrom_close_eq box27719_6_gram57_run (by decide +kernel)

private def box27719_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_6_gram56_right.bind (run row27719Orientation.signs 17 0x42a7a486a25384b16451b4904250321084b9b0655263905350625321b49021606310))).map Grid.toRows)
private def box27719_6_gram58_run0 : Option (Grid 12) := box27719_6_gram58_run0Rows.map Grid.ofRows
private theorem box27719_6_gram58_run0_eq : (box27719_6_gram56_right.bind (run row27719Orientation.signs 17 0x42a7a486a25384b16451b4904250321084b9b0655263905350625321b49021606310)) = box27719_6_gram58_run0 := by decide +kernel

private theorem box27719_6_gram58_run : box27719_6_gram56_right.bind (run row27719Orientation.signs 17 0x42a7a486a25384b16451b4904250321084b9b0655263905350625321b49021606310) = box27719_6_gram58_run0 :=
  box27719_6_gram58_run0_eq

def box27719_6_gram58 : Tree 12 := .close 17 0x42a7a486a25384b16451b4904250321084b9b0655263905350625321b49021606310
private theorem box27719_6_gram58_checked : box27719_6_gram58.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box27719_6_gram58_run (by decide +kernel)

def box27719_6_gram56 : Tree 12 := .split 16 0x321021655263506254b164515490b4103210a386b1652165b065526350616310 0 6 (194729570336976) box27719_6_gram57 box27719_6_gram58
private theorem box27719_6_gram56_checked : box27719_6_gram56.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram54_right = true :=
  Tree.checkToFrom_split_eq box27719_6_gram56_run box27719_6_gram56_left_eq box27719_6_gram56_right_eq box27719_6_gram57_checked box27719_6_gram58_checked

def box27719_6_gram54 : Tree 12 := .split 7 0xb065506252635260321021606310 1 6 (183642296086521) box27719_6_gram55 box27719_6_gram56
private theorem box27719_6_gram54_checked : box27719_6_gram54.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram50_right = true :=
  Tree.checkToFrom_split_eq box27719_6_gram54_run box27719_6_gram54_left_eq box27719_6_gram54_right_eq box27719_6_gram55_checked box27719_6_gram56_checked

def box27719_6_gram50 : Tree 12 := .split 2 0xb1655061 0 6 (183085206186909) box27719_6_gram51 box27719_6_gram54
private theorem box27719_6_gram50_checked : box27719_6_gram50.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box27719_6_gram50_run box27719_6_gram50_left_eq box27719_6_gram50_right_eq box27719_6_gram51_checked box27719_6_gram54_checked

def box27719_6_gram42 : Tree 12 := .split 3 0xa3b8b3656310 1 6 (160910657686000) box27719_6_gram43 box27719_6_gram50
private theorem box27719_6_gram42_checked : box27719_6_gram42.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box27719_6_gram42_run box27719_6_gram42_left_eq box27719_6_gram42_right_eq box27719_6_gram43_checked box27719_6_gram50_checked

def box27719_6_gram32 : Tree 12 := .split 0 0x0 0 6 (159796477886776) box27719_6_gram33 box27719_6_gram42
theorem box27719_6_gram32_checked : box27719_6_gram32.checkToFrom row27719Orientation.signs (fun _ => false) box27719_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_6_gram32_run box27719_6_gram32_left_eq box27719_6_gram32_right_eq box27719_6_gram33_checked box27719_6_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
