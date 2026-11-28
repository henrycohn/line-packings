module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box08.Bounds

/-! # Gram checks for row 27719 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27719_8_gram34_run : box27719_8_gram8_right.bind (run row27719Orientation.signs 0 0x0) = box27719_8_gram8_right :=
  run_from_zero row27719Orientation.signs 0 box27719_8_gram8_right

private def box27719_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram8_right 0 0 0 6 (160892363325204) false).map Grid.toRows)
private def box27719_8_gram34_left : Option (Grid 12) := box27719_8_gram34_leftRows.map Grid.ofRows
private theorem box27719_8_gram34_left_eq : splitChild? row27719Orientation.signs box27719_8_gram8_right 0 0 0 6 (160892363325204) false = box27719_8_gram34_left := by decide +kernel

private def box27719_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram8_right 0 0 0 6 (160892363325204) true).map Grid.toRows)
private def box27719_8_gram34_right : Option (Grid 12) := box27719_8_gram34_rightRows.map Grid.ofRows
private theorem box27719_8_gram34_right_eq : splitChild? row27719Orientation.signs box27719_8_gram8_right 0 0 0 6 (160892363325204) true = box27719_8_gram34_right := by decide +kernel

private theorem box27719_8_gram35_run : box27719_8_gram34_left.bind (run row27719Orientation.signs 0 0x0) = box27719_8_gram34_left :=
  run_from_zero row27719Orientation.signs 0 box27719_8_gram34_left

private def box27719_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram34_left 0 0 1 6 (161973164625161) false).map Grid.toRows)
private def box27719_8_gram35_left : Option (Grid 12) := box27719_8_gram35_leftRows.map Grid.ofRows
private theorem box27719_8_gram35_left_eq : splitChild? row27719Orientation.signs box27719_8_gram34_left 0 0 1 6 (161973164625161) false = box27719_8_gram35_left := by decide +kernel

private def box27719_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram34_left 0 0 1 6 (161973164625161) true).map Grid.toRows)
private def box27719_8_gram35_right : Option (Grid 12) := box27719_8_gram35_rightRows.map Grid.ofRows
private theorem box27719_8_gram35_right_eq : splitChild? row27719Orientation.signs box27719_8_gram34_left 0 0 1 6 (161973164625161) true = box27719_8_gram35_right := by decide +kernel

private def box27719_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram35_left.bind (run row27719Orientation.signs 8 0x645184b954b1b4905490b165b0655061))).map Grid.toRows)
private def box27719_8_gram36_run0 : Option (Grid 12) := box27719_8_gram36_run0Rows.map Grid.ofRows
private theorem box27719_8_gram36_run0_eq : (box27719_8_gram35_left.bind (run row27719Orientation.signs 8 0x645184b954b1b4905490b165b0655061)) = box27719_8_gram36_run0 := by decide +kernel

private theorem box27719_8_gram36_run : box27719_8_gram35_left.bind (run row27719Orientation.signs 8 0x645184b954b1b4905490b165b0655061) = box27719_8_gram36_run0 :=
  box27719_8_gram36_run0_eq

private def box27719_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram36_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27719_8_gram36_left : Option (Grid 12) := box27719_8_gram36_leftRows.map Grid.ofRows
private theorem box27719_8_gram36_left_eq : splitChild? row27719Orientation.signs box27719_8_gram36_run0 0 0 0 6 (137782141837352) false = box27719_8_gram36_left := by decide +kernel

private def box27719_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram36_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27719_8_gram36_right : Option (Grid 12) := box27719_8_gram36_rightRows.map Grid.ofRows
private theorem box27719_8_gram36_right_eq : splitChild? row27719Orientation.signs box27719_8_gram36_run0 0 0 0 6 (137782141837352) true = box27719_8_gram36_right := by decide +kernel

private def box27719_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram36_left.bind (run row27719Orientation.signs 5 0x3210a38664b121606310))).map Grid.toRows)
private def box27719_8_gram37_run0 : Option (Grid 12) := box27719_8_gram37_run0Rows.map Grid.ofRows
private theorem box27719_8_gram37_run0_eq : (box27719_8_gram36_left.bind (run row27719Orientation.signs 5 0x3210a38664b121606310)) = box27719_8_gram37_run0 := by decide +kernel

private theorem box27719_8_gram37_run : box27719_8_gram36_left.bind (run row27719Orientation.signs 5 0x3210a38664b121606310) = box27719_8_gram37_run0 :=
  box27719_8_gram37_run0_eq

private def box27719_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram37_run0 0 0 1 6 (139403343787288) false).map Grid.toRows)
private def box27719_8_gram37_left : Option (Grid 12) := box27719_8_gram37_leftRows.map Grid.ofRows
private theorem box27719_8_gram37_left_eq : splitChild? row27719Orientation.signs box27719_8_gram37_run0 0 0 1 6 (139403343787288) false = box27719_8_gram37_left := by decide +kernel

private def box27719_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram37_run0 0 0 1 6 (139403343787288) true).map Grid.toRows)
private def box27719_8_gram37_right : Option (Grid 12) := box27719_8_gram37_rightRows.map Grid.ofRows
private theorem box27719_8_gram37_right_eq : splitChild? row27719Orientation.signs box27719_8_gram37_run0 0 0 1 6 (139403343787288) true = box27719_8_gram37_right := by decide +kernel

private def box27719_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram37_left.bind (run row27719Orientation.signs 14 0x642042a7a486a26386b184b164b1b4903210a386b165b06121606310))).map Grid.toRows)
private def box27719_8_gram38_run0 : Option (Grid 12) := box27719_8_gram38_run0Rows.map Grid.ofRows
private theorem box27719_8_gram38_run0_eq : (box27719_8_gram37_left.bind (run row27719Orientation.signs 14 0x642042a7a486a26386b184b164b1b4903210a386b165b06121606310)) = box27719_8_gram38_run0 := by decide +kernel

private theorem box27719_8_gram38_run : box27719_8_gram37_left.bind (run row27719Orientation.signs 14 0x642042a7a486a26386b184b164b1b4903210a386b165b06121606310) = box27719_8_gram38_run0 :=
  box27719_8_gram38_run0_eq

def box27719_8_gram38 : Tree 12 := .close 14 0x642042a7a486a26386b184b164b1b4903210a386b165b06121606310
private theorem box27719_8_gram38_checked : box27719_8_gram38.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram38_run (by decide +kernel)

private def box27719_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram37_right.bind (run row27719Orientation.signs 8 0xb461642042a7b165a463a26364106310))).map Grid.toRows)
private def box27719_8_gram39_run0 : Option (Grid 12) := box27719_8_gram39_run0Rows.map Grid.ofRows
private theorem box27719_8_gram39_run0_eq : (box27719_8_gram37_right.bind (run row27719Orientation.signs 8 0xb461642042a7b165a463a26364106310)) = box27719_8_gram39_run0 := by decide +kernel

private theorem box27719_8_gram39_run : box27719_8_gram37_right.bind (run row27719Orientation.signs 8 0xb461642042a7b165a463a26364106310) = box27719_8_gram39_run0 :=
  box27719_8_gram39_run0_eq

def box27719_8_gram39 : Tree 12 := .close 8 0xb461642042a7b165a463a26364106310
private theorem box27719_8_gram39_checked : box27719_8_gram39.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box27719_8_gram39_run (by decide +kernel)

def box27719_8_gram37 : Tree 12 := .split 5 0x3210a38664b121606310 1 6 (139403343787288) box27719_8_gram38 box27719_8_gram39
private theorem box27719_8_gram37_checked : box27719_8_gram37.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box27719_8_gram37_run box27719_8_gram37_left_eq box27719_8_gram37_right_eq box27719_8_gram38_checked box27719_8_gram39_checked

private theorem box27719_8_gram40_run : box27719_8_gram36_right.bind (run row27719Orientation.signs 0 0x0) = box27719_8_gram36_right :=
  run_from_zero row27719Orientation.signs 0 box27719_8_gram36_right

private def box27719_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram36_right 0 0 1 6 (139403343787288) false).map Grid.toRows)
private def box27719_8_gram40_left : Option (Grid 12) := box27719_8_gram40_leftRows.map Grid.ofRows
private theorem box27719_8_gram40_left_eq : splitChild? row27719Orientation.signs box27719_8_gram36_right 0 0 1 6 (139403343787288) false = box27719_8_gram40_left := by decide +kernel

private def box27719_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram36_right 0 0 1 6 (139403343787288) true).map Grid.toRows)
private def box27719_8_gram40_right : Option (Grid 12) := box27719_8_gram40_rightRows.map Grid.ofRows
private theorem box27719_8_gram40_right_eq : splitChild? row27719Orientation.signs box27719_8_gram36_right 0 0 1 6 (139403343787288) true = box27719_8_gram40_right := by decide +kernel

private def box27719_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram40_left.bind (run row27719Orientation.signs 16 0x42a7a486a26384b164b142b1b4903250a386b165b2615261b061506121606310))).map Grid.toRows)
private def box27719_8_gram41_run0 : Option (Grid 12) := box27719_8_gram41_run0Rows.map Grid.ofRows
private theorem box27719_8_gram41_run0_eq : (box27719_8_gram40_left.bind (run row27719Orientation.signs 16 0x42a7a486a26384b164b142b1b4903250a386b165b2615261b061506121606310)) = box27719_8_gram41_run0 := by decide +kernel

private theorem box27719_8_gram41_run : box27719_8_gram40_left.bind (run row27719Orientation.signs 16 0x42a7a486a26384b164b142b1b4903250a386b165b2615261b061506121606310) = box27719_8_gram41_run0 :=
  box27719_8_gram41_run0_eq

def box27719_8_gram41 : Tree 12 := .close 16 0x42a7a486a26384b164b142b1b4903250a386b165b2615261b061506121606310
private theorem box27719_8_gram41_checked : box27719_8_gram41.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram41_run (by decide +kernel)

private def box27719_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram40_right.bind (run row27719Orientation.signs 12 0x642042a7a463a26364b1b4903210a386b165b06121606310))).map Grid.toRows)
private def box27719_8_gram42_run0 : Option (Grid 12) := box27719_8_gram42_run0Rows.map Grid.ofRows
private theorem box27719_8_gram42_run0_eq : (box27719_8_gram40_right.bind (run row27719Orientation.signs 12 0x642042a7a463a26364b1b4903210a386b165b06121606310)) = box27719_8_gram42_run0 := by decide +kernel

private theorem box27719_8_gram42_run : box27719_8_gram40_right.bind (run row27719Orientation.signs 12 0x642042a7a463a26364b1b4903210a386b165b06121606310) = box27719_8_gram42_run0 :=
  box27719_8_gram42_run0_eq

def box27719_8_gram42 : Tree 12 := .close 12 0x642042a7a463a26364b1b4903210a386b165b06121606310
private theorem box27719_8_gram42_checked : box27719_8_gram42.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box27719_8_gram42_run (by decide +kernel)

def box27719_8_gram40 : Tree 12 := .split 0 0x0 1 6 (139403343787288) box27719_8_gram41 box27719_8_gram42
private theorem box27719_8_gram40_checked : box27719_8_gram40.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram40_run box27719_8_gram40_left_eq box27719_8_gram40_right_eq box27719_8_gram41_checked box27719_8_gram42_checked

def box27719_8_gram36 : Tree 12 := .split 8 0x645184b954b1b4905490b165b0655061 0 6 (137782141837352) box27719_8_gram37 box27719_8_gram40
private theorem box27719_8_gram36_checked : box27719_8_gram36.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box27719_8_gram36_run box27719_8_gram36_left_eq box27719_8_gram36_right_eq box27719_8_gram37_checked box27719_8_gram40_checked

private def box27719_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram35_right.bind (run row27719Orientation.signs 16 0x213032505263325052633250526354b1b041549052603210b165506121606310))).map Grid.toRows)
private def box27719_8_gram43_run0 : Option (Grid 12) := box27719_8_gram43_run0Rows.map Grid.ofRows
private theorem box27719_8_gram43_run0_eq : (box27719_8_gram35_right.bind (run row27719Orientation.signs 16 0x213032505263325052633250526354b1b041549052603210b165506121606310)) = box27719_8_gram43_run0 := by decide +kernel

private theorem box27719_8_gram43_run : box27719_8_gram35_right.bind (run row27719Orientation.signs 16 0x213032505263325052633250526354b1b041549052603210b165506121606310) = box27719_8_gram43_run0 :=
  box27719_8_gram43_run0_eq

private def box27719_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram43_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27719_8_gram43_left : Option (Grid 12) := box27719_8_gram43_leftRows.map Grid.ofRows
private theorem box27719_8_gram43_left_eq : splitChild? row27719Orientation.signs box27719_8_gram43_run0 0 0 0 6 (137782141837352) false = box27719_8_gram43_left := by decide +kernel

private def box27719_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram43_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27719_8_gram43_right : Option (Grid 12) := box27719_8_gram43_rightRows.map Grid.ofRows
private theorem box27719_8_gram43_right_eq : splitChild? row27719Orientation.signs box27719_8_gram43_run0 0 0 0 6 (137782141837352) true = box27719_8_gram43_right := by decide +kernel

private def box27719_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram43_left.bind (run row27719Orientation.signs 23 0x432121304310321042a743a6a386a463a26340b164515490213063203210a386b165b06550612160612064106310))).map Grid.toRows)
private def box27719_8_gram44_run0 : Option (Grid 12) := box27719_8_gram44_run0Rows.map Grid.ofRows
private theorem box27719_8_gram44_run0_eq : (box27719_8_gram43_left.bind (run row27719Orientation.signs 23 0x432121304310321042a743a6a386a463a26340b164515490213063203210a386b165b06550612160612064106310)) = box27719_8_gram44_run0 := by decide +kernel

private theorem box27719_8_gram44_run : box27719_8_gram43_left.bind (run row27719Orientation.signs 23 0x432121304310321042a743a6a386a463a26340b164515490213063203210a386b165b06550612160612064106310) = box27719_8_gram44_run0 :=
  box27719_8_gram44_run0_eq

def box27719_8_gram44 : Tree 12 := .close 23 0x432121304310321042a743a6a386a463a26340b164515490213063203210a386b165b06550612160612064106310
private theorem box27719_8_gram44_checked : box27719_8_gram44.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram44_run (by decide +kernel)

private def box27719_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram43_right.bind (run row27719Orientation.signs 6 0x321021303210a38621606310))).map Grid.toRows)
private def box27719_8_gram45_run0 : Option (Grid 12) := box27719_8_gram45_run0Rows.map Grid.ofRows
private theorem box27719_8_gram45_run0_eq : (box27719_8_gram43_right.bind (run row27719Orientation.signs 6 0x321021303210a38621606310)) = box27719_8_gram45_run0 := by decide +kernel

private theorem box27719_8_gram45_run : box27719_8_gram43_right.bind (run row27719Orientation.signs 6 0x321021303210a38621606310) = box27719_8_gram45_run0 :=
  box27719_8_gram45_run0_eq

private def box27719_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram45_run0 0 0 1 6 (184542985463034) false).map Grid.toRows)
private def box27719_8_gram45_left : Option (Grid 12) := box27719_8_gram45_leftRows.map Grid.ofRows
private theorem box27719_8_gram45_left_eq : splitChild? row27719Orientation.signs box27719_8_gram45_run0 0 0 1 6 (184542985463034) false = box27719_8_gram45_left := by decide +kernel

private def box27719_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram45_run0 0 0 1 6 (184542985463034) true).map Grid.toRows)
private def box27719_8_gram45_right : Option (Grid 12) := box27719_8_gram45_rightRows.map Grid.ofRows
private theorem box27719_8_gram45_right_eq : splitChild? row27719Orientation.signs box27719_8_gram45_run0 0 0 1 6 (184542985463034) true = box27719_8_gram45_right := by decide +kernel

private def box27719_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram45_left.bind (run row27719Orientation.signs 16 0x604264b1b4616451b4905460642042a7b165b065a463a2635061645164106310))).map Grid.toRows)
private def box27719_8_gram46_run0 : Option (Grid 12) := box27719_8_gram46_run0Rows.map Grid.ofRows
private theorem box27719_8_gram46_run0_eq : (box27719_8_gram45_left.bind (run row27719Orientation.signs 16 0x604264b1b4616451b4905460642042a7b165b065a463a2635061645164106310)) = box27719_8_gram46_run0 := by decide +kernel

private theorem box27719_8_gram46_run : box27719_8_gram45_left.bind (run row27719Orientation.signs 16 0x604264b1b4616451b4905460642042a7b165b065a463a2635061645164106310) = box27719_8_gram46_run0 :=
  box27719_8_gram46_run0_eq

def box27719_8_gram46 : Tree 12 := .close 16 0x604264b1b4616451b4905460642042a7b165b065a463a2635061645164106310
private theorem box27719_8_gram46_checked : box27719_8_gram46.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram46_run (by decide +kernel)

private def box27719_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram45_right.bind (run row27719Orientation.signs 20 0x42a7a463a263a47264514251213064205420321042a7a386a463a263526350616451216064106310))).map Grid.toRows)
private def box27719_8_gram47_run0 : Option (Grid 12) := box27719_8_gram47_run0Rows.map Grid.ofRows
private theorem box27719_8_gram47_run0_eq : (box27719_8_gram45_right.bind (run row27719Orientation.signs 20 0x42a7a463a263a47264514251213064205420321042a7a386a463a263526350616451216064106310)) = box27719_8_gram47_run0 := by decide +kernel

private theorem box27719_8_gram47_run : box27719_8_gram45_right.bind (run row27719Orientation.signs 20 0x42a7a463a263a47264514251213064205420321042a7a386a463a263526350616451216064106310) = box27719_8_gram47_run0 :=
  box27719_8_gram47_run0_eq

def box27719_8_gram47 : Tree 12 := .close 20 0x42a7a463a263a47264514251213064205420321042a7a386a463a263526350616451216064106310
private theorem box27719_8_gram47_checked : box27719_8_gram47.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box27719_8_gram47_run (by decide +kernel)

def box27719_8_gram45 : Tree 12 := .split 6 0x321021303210a38621606310 1 6 (184542985463034) box27719_8_gram46 box27719_8_gram47
private theorem box27719_8_gram45_checked : box27719_8_gram45.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram43_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram45_run box27719_8_gram45_left_eq box27719_8_gram45_right_eq box27719_8_gram46_checked box27719_8_gram47_checked

def box27719_8_gram43 : Tree 12 := .split 16 0x213032505263325052633250526354b1b041549052603210b165506121606310 0 6 (137782141837352) box27719_8_gram44 box27719_8_gram45
private theorem box27719_8_gram43_checked : box27719_8_gram43.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram43_run box27719_8_gram43_left_eq box27719_8_gram43_right_eq box27719_8_gram44_checked box27719_8_gram45_checked

def box27719_8_gram35 : Tree 12 := .split 0 0x0 1 6 (161973164625161) box27719_8_gram36 box27719_8_gram43
private theorem box27719_8_gram35_checked : box27719_8_gram35.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box27719_8_gram35_run box27719_8_gram35_left_eq box27719_8_gram35_right_eq box27719_8_gram36_checked box27719_8_gram43_checked

private theorem box27719_8_gram48_run : box27719_8_gram34_right.bind (run row27719Orientation.signs 0 0x0) = box27719_8_gram34_right :=
  run_from_zero row27719Orientation.signs 0 box27719_8_gram34_right

private def box27719_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram34_right 0 0 1 6 (161973164625161) false).map Grid.toRows)
private def box27719_8_gram48_left : Option (Grid 12) := box27719_8_gram48_leftRows.map Grid.ofRows
private theorem box27719_8_gram48_left_eq : splitChild? row27719Orientation.signs box27719_8_gram34_right 0 0 1 6 (161973164625161) false = box27719_8_gram48_left := by decide +kernel

private def box27719_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram34_right 0 0 1 6 (161973164625161) true).map Grid.toRows)
private def box27719_8_gram48_right : Option (Grid 12) := box27719_8_gram48_rightRows.map Grid.ofRows
private theorem box27719_8_gram48_right_eq : splitChild? row27719Orientation.signs box27719_8_gram34_right 0 0 1 6 (161973164625161) true = box27719_8_gram48_right := by decide +kernel

private def box27719_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram48_left.bind (run row27719Orientation.signs 1 0xb165))).map Grid.toRows)
private def box27719_8_gram49_run0 : Option (Grid 12) := box27719_8_gram49_run0Rows.map Grid.ofRows
private theorem box27719_8_gram49_run0_eq : (box27719_8_gram48_left.bind (run row27719Orientation.signs 1 0xb165)) = box27719_8_gram49_run0 := by decide +kernel

private theorem box27719_8_gram49_run : box27719_8_gram48_left.bind (run row27719Orientation.signs 1 0xb165) = box27719_8_gram49_run0 :=
  box27719_8_gram49_run0_eq

private def box27719_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram49_run0 0 0 0 6 (184002584813056) false).map Grid.toRows)
private def box27719_8_gram49_left : Option (Grid 12) := box27719_8_gram49_leftRows.map Grid.ofRows
private theorem box27719_8_gram49_left_eq : splitChild? row27719Orientation.signs box27719_8_gram49_run0 0 0 0 6 (184002584813056) false = box27719_8_gram49_left := by decide +kernel

private def box27719_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram49_run0 0 0 0 6 (184002584813056) true).map Grid.toRows)
private def box27719_8_gram49_right : Option (Grid 12) := box27719_8_gram49_rightRows.map Grid.ofRows
private theorem box27719_8_gram49_right_eq : splitChild? row27719Orientation.signs box27719_8_gram49_run0 0 0 0 6 (184002584813056) true = box27719_8_gram49_right := by decide +kernel

private def box27719_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram49_left.bind (run row27719Orientation.signs 8 0x84b9b490b410b06154903210b0655061))).map Grid.toRows)
private def box27719_8_gram50_run0 : Option (Grid 12) := box27719_8_gram50_run0Rows.map Grid.ofRows
private theorem box27719_8_gram50_run0_eq : (box27719_8_gram49_left.bind (run row27719Orientation.signs 8 0x84b9b490b410b06154903210b0655061)) = box27719_8_gram50_run0 := by decide +kernel

private theorem box27719_8_gram50_run : box27719_8_gram49_left.bind (run row27719Orientation.signs 8 0x84b9b490b410b06154903210b0655061) = box27719_8_gram50_run0 :=
  box27719_8_gram50_run0_eq

private def box27719_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram50_run0 0 0 1 6 (139403343787288) false).map Grid.toRows)
private def box27719_8_gram50_left : Option (Grid 12) := box27719_8_gram50_leftRows.map Grid.ofRows
private theorem box27719_8_gram50_left_eq : splitChild? row27719Orientation.signs box27719_8_gram50_run0 0 0 1 6 (139403343787288) false = box27719_8_gram50_left := by decide +kernel

private def box27719_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram50_run0 0 0 1 6 (139403343787288) true).map Grid.toRows)
private def box27719_8_gram50_right : Option (Grid 12) := box27719_8_gram50_rightRows.map Grid.ofRows
private theorem box27719_8_gram50_right_eq : splitChild? row27719Orientation.signs box27719_8_gram50_run0 0 0 1 6 (139403343787288) true = box27719_8_gram50_right := by decide +kernel

private def box27719_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram50_left.bind (run row27719Orientation.signs 17 0x42a7a486a26384b164b142b1b4903250a386b165b2615261b0615061645121606310))).map Grid.toRows)
private def box27719_8_gram51_run0 : Option (Grid 12) := box27719_8_gram51_run0Rows.map Grid.ofRows
private theorem box27719_8_gram51_run0_eq : (box27719_8_gram50_left.bind (run row27719Orientation.signs 17 0x42a7a486a26384b164b142b1b4903250a386b165b2615261b0615061645121606310)) = box27719_8_gram51_run0 := by decide +kernel

private theorem box27719_8_gram51_run : box27719_8_gram50_left.bind (run row27719Orientation.signs 17 0x42a7a486a26384b164b142b1b4903250a386b165b2615261b0615061645121606310) = box27719_8_gram51_run0 :=
  box27719_8_gram51_run0_eq

def box27719_8_gram51 : Tree 12 := .close 17 0x42a7a486a26384b164b142b1b4903250a386b165b2615261b0615061645121606310
private theorem box27719_8_gram51_checked : box27719_8_gram51.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram50_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram51_run (by decide +kernel)

private def box27719_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram50_right.bind (run row27719Orientation.signs 15 0x642042a7a486a26384b164b1b4903250a386b1655261b061506164516310))).map Grid.toRows)
private def box27719_8_gram52_run0 : Option (Grid 12) := box27719_8_gram52_run0Rows.map Grid.ofRows
private theorem box27719_8_gram52_run0_eq : (box27719_8_gram50_right.bind (run row27719Orientation.signs 15 0x642042a7a486a26384b164b1b4903250a386b1655261b061506164516310)) = box27719_8_gram52_run0 := by decide +kernel

private theorem box27719_8_gram52_run : box27719_8_gram50_right.bind (run row27719Orientation.signs 15 0x642042a7a486a26384b164b1b4903250a386b1655261b061506164516310) = box27719_8_gram52_run0 :=
  box27719_8_gram52_run0_eq

def box27719_8_gram52 : Tree 12 := .close 15 0x642042a7a486a26384b164b1b4903250a386b1655261b061506164516310
private theorem box27719_8_gram52_checked : box27719_8_gram52.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram50_right = true :=
  Tree.checkToFrom_close_eq box27719_8_gram52_run (by decide +kernel)

def box27719_8_gram50 : Tree 12 := .split 8 0x84b9b490b410b06154903210b0655061 1 6 (139403343787288) box27719_8_gram51 box27719_8_gram52
private theorem box27719_8_gram50_checked : box27719_8_gram50.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram49_left = true :=
  Tree.checkToFrom_split_eq box27719_8_gram50_run box27719_8_gram50_left_eq box27719_8_gram50_right_eq box27719_8_gram51_checked box27719_8_gram52_checked

private def box27719_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram49_right.bind (run row27719Orientation.signs 2 0xb0655061))).map Grid.toRows)
private def box27719_8_gram53_run0 : Option (Grid 12) := box27719_8_gram53_run0Rows.map Grid.ofRows
private theorem box27719_8_gram53_run0_eq : (box27719_8_gram49_right.bind (run row27719Orientation.signs 2 0xb0655061)) = box27719_8_gram53_run0 := by decide +kernel

private theorem box27719_8_gram53_run : box27719_8_gram49_right.bind (run row27719Orientation.signs 2 0xb0655061) = box27719_8_gram53_run0 :=
  box27719_8_gram53_run0_eq

private def box27719_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram53_run0 0 0 1 6 (139403343787288) false).map Grid.toRows)
private def box27719_8_gram53_left : Option (Grid 12) := box27719_8_gram53_leftRows.map Grid.ofRows
private theorem box27719_8_gram53_left_eq : splitChild? row27719Orientation.signs box27719_8_gram53_run0 0 0 1 6 (139403343787288) false = box27719_8_gram53_left := by decide +kernel

private def box27719_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram53_run0 0 0 1 6 (139403343787288) true).map Grid.toRows)
private def box27719_8_gram53_right : Option (Grid 12) := box27719_8_gram53_rightRows.map Grid.ofRows
private theorem box27719_8_gram53_right_eq : splitChild? row27719Orientation.signs box27719_8_gram53_run0 0 0 1 6 (139403343787288) true = box27719_8_gram53_right := by decide +kernel

private def box27719_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram53_left.bind (run row27719Orientation.signs 23 0xb241b24042a7a486a26384b164b1b49084b9b0616451b4905490b4103210a386b16586b1b261b061506121606310))).map Grid.toRows)
private def box27719_8_gram54_run0 : Option (Grid 12) := box27719_8_gram54_run0Rows.map Grid.ofRows
private theorem box27719_8_gram54_run0_eq : (box27719_8_gram53_left.bind (run row27719Orientation.signs 23 0xb241b24042a7a486a26384b164b1b49084b9b0616451b4905490b4103210a386b16586b1b261b061506121606310)) = box27719_8_gram54_run0 := by decide +kernel

private theorem box27719_8_gram54_run : box27719_8_gram53_left.bind (run row27719Orientation.signs 23 0xb241b24042a7a486a26384b164b1b49084b9b0616451b4905490b4103210a386b16586b1b261b061506121606310) = box27719_8_gram54_run0 :=
  box27719_8_gram54_run0_eq

def box27719_8_gram54 : Tree 12 := .close 23 0xb241b24042a7a486a26384b164b1b49084b9b0616451b4905490b4103210a386b16586b1b261b061506121606310
private theorem box27719_8_gram54_checked : box27719_8_gram54.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram54_run (by decide +kernel)

private def box27719_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram53_right.bind (run row27719Orientation.signs 23 0x642042a7a486a26384b164b142b1b49084b9b0616451b49054903250b410a386b165b2615261b061506121606310))).map Grid.toRows)
private def box27719_8_gram55_run0 : Option (Grid 12) := box27719_8_gram55_run0Rows.map Grid.ofRows
private theorem box27719_8_gram55_run0_eq : (box27719_8_gram53_right.bind (run row27719Orientation.signs 23 0x642042a7a486a26384b164b142b1b49084b9b0616451b49054903250b410a386b165b2615261b061506121606310)) = box27719_8_gram55_run0 := by decide +kernel

private theorem box27719_8_gram55_run : box27719_8_gram53_right.bind (run row27719Orientation.signs 23 0x642042a7a486a26384b164b142b1b49084b9b0616451b49054903250b410a386b165b2615261b061506121606310) = box27719_8_gram55_run0 :=
  box27719_8_gram55_run0_eq

def box27719_8_gram55 : Tree 12 := .close 23 0x642042a7a486a26384b164b142b1b49084b9b0616451b49054903250b410a386b165b2615261b061506121606310
private theorem box27719_8_gram55_checked : box27719_8_gram55.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box27719_8_gram55_run (by decide +kernel)

def box27719_8_gram53 : Tree 12 := .split 2 0xb0655061 1 6 (139403343787288) box27719_8_gram54 box27719_8_gram55
private theorem box27719_8_gram53_checked : box27719_8_gram53.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram49_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram53_run box27719_8_gram53_left_eq box27719_8_gram53_right_eq box27719_8_gram54_checked box27719_8_gram55_checked

def box27719_8_gram49 : Tree 12 := .split 1 0xb165 0 6 (184002584813056) box27719_8_gram50 box27719_8_gram53
private theorem box27719_8_gram49_checked : box27719_8_gram49.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box27719_8_gram49_run box27719_8_gram49_left_eq box27719_8_gram49_right_eq box27719_8_gram50_checked box27719_8_gram53_checked

private def box27719_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram48_right.bind (run row27719Orientation.signs 5 0xa3b8b365b16550616310))).map Grid.toRows)
private def box27719_8_gram56_run0 : Option (Grid 12) := box27719_8_gram56_run0Rows.map Grid.ofRows
private theorem box27719_8_gram56_run0_eq : (box27719_8_gram48_right.bind (run row27719Orientation.signs 5 0xa3b8b365b16550616310)) = box27719_8_gram56_run0 := by decide +kernel

private theorem box27719_8_gram56_run : box27719_8_gram48_right.bind (run row27719Orientation.signs 5 0xa3b8b365b16550616310) = box27719_8_gram56_run0 :=
  box27719_8_gram56_run0_eq

private def box27719_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram56_run0 0 0 0 6 (184002584813056) false).map Grid.toRows)
private def box27719_8_gram56_left : Option (Grid 12) := box27719_8_gram56_leftRows.map Grid.ofRows
private theorem box27719_8_gram56_left_eq : splitChild? row27719Orientation.signs box27719_8_gram56_run0 0 0 0 6 (184002584813056) false = box27719_8_gram56_left := by decide +kernel

private def box27719_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram56_run0 0 0 0 6 (184002584813056) true).map Grid.toRows)
private def box27719_8_gram56_right : Option (Grid 12) := box27719_8_gram56_rightRows.map Grid.ofRows
private theorem box27719_8_gram56_right_eq : splitChild? row27719Orientation.signs box27719_8_gram56_run0 0 0 0 6 (184002584813056) true = box27719_8_gram56_right := by decide +kernel

private def box27719_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram56_left.bind (run row27719Orientation.signs 6 0x325052633210506121606310))).map Grid.toRows)
private def box27719_8_gram57_run0 : Option (Grid 12) := box27719_8_gram57_run0Rows.map Grid.ofRows
private theorem box27719_8_gram57_run0_eq : (box27719_8_gram56_left.bind (run row27719Orientation.signs 6 0x325052633210506121606310)) = box27719_8_gram57_run0 := by decide +kernel

private theorem box27719_8_gram57_run : box27719_8_gram56_left.bind (run row27719Orientation.signs 6 0x325052633210506121606310) = box27719_8_gram57_run0 :=
  box27719_8_gram57_run0_eq

private def box27719_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram57_run0 0 0 1 6 (184542985463034) false).map Grid.toRows)
private def box27719_8_gram57_left : Option (Grid 12) := box27719_8_gram57_leftRows.map Grid.ofRows
private theorem box27719_8_gram57_left_eq : splitChild? row27719Orientation.signs box27719_8_gram57_run0 0 0 1 6 (184542985463034) false = box27719_8_gram57_left := by decide +kernel

private def box27719_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram57_run0 0 0 1 6 (184542985463034) true).map Grid.toRows)
private def box27719_8_gram57_right : Option (Grid 12) := box27719_8_gram57_rightRows.map Grid.ofRows
private theorem box27719_8_gram57_right_eq : splitChild? row27719Orientation.signs box27719_8_gram57_run0 0 0 1 6 (184542985463034) true = box27719_8_gram57_right := by decide +kernel

private def box27719_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram57_left.bind (run row27719Orientation.signs 18 0x60426451542042a7a463a263526354b16451532154903250a386b1655263506121606310))).map Grid.toRows)
private def box27719_8_gram58_run0 : Option (Grid 12) := box27719_8_gram58_run0Rows.map Grid.ofRows
private theorem box27719_8_gram58_run0_eq : (box27719_8_gram57_left.bind (run row27719Orientation.signs 18 0x60426451542042a7a463a263526354b16451532154903250a386b1655263506121606310)) = box27719_8_gram58_run0 := by decide +kernel

private theorem box27719_8_gram58_run : box27719_8_gram57_left.bind (run row27719Orientation.signs 18 0x60426451542042a7a463a263526354b16451532154903250a386b1655263506121606310) = box27719_8_gram58_run0 :=
  box27719_8_gram58_run0_eq

def box27719_8_gram58 : Tree 12 := .close 18 0x60426451542042a7a463a263526354b16451532154903250a386b1655263506121606310
private theorem box27719_8_gram58_checked : box27719_8_gram58.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram58_run (by decide +kernel)

private def box27719_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram57_right.bind (run row27719Orientation.signs 22 0x60426451542042a7a46364516420542042a7a463a263526354b16451549043503250a386b165526350616310))).map Grid.toRows)
private def box27719_8_gram59_run0 : Option (Grid 12) := box27719_8_gram59_run0Rows.map Grid.ofRows
private theorem box27719_8_gram59_run0_eq : (box27719_8_gram57_right.bind (run row27719Orientation.signs 22 0x60426451542042a7a46364516420542042a7a463a263526354b16451549043503250a386b165526350616310)) = box27719_8_gram59_run0 := by decide +kernel

private theorem box27719_8_gram59_run : box27719_8_gram57_right.bind (run row27719Orientation.signs 22 0x60426451542042a7a46364516420542042a7a463a263526354b16451549043503250a386b165526350616310) = box27719_8_gram59_run0 :=
  box27719_8_gram59_run0_eq

def box27719_8_gram59 : Tree 12 := .close 22 0x60426451542042a7a46364516420542042a7a463a263526354b16451549043503250a386b165526350616310
private theorem box27719_8_gram59_checked : box27719_8_gram59.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box27719_8_gram59_run (by decide +kernel)

def box27719_8_gram57 : Tree 12 := .split 6 0x325052633210506121606310 1 6 (184542985463034) box27719_8_gram58 box27719_8_gram59
private theorem box27719_8_gram57_checked : box27719_8_gram57.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box27719_8_gram57_run box27719_8_gram57_left_eq box27719_8_gram57_right_eq box27719_8_gram58_checked box27719_8_gram59_checked

private def box27719_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram56_right.bind (run row27719Orientation.signs 8 0xb0655062526332105260506221606310))).map Grid.toRows)
private def box27719_8_gram60_run0 : Option (Grid 12) := box27719_8_gram60_run0Rows.map Grid.ofRows
private theorem box27719_8_gram60_run0_eq : (box27719_8_gram56_right.bind (run row27719Orientation.signs 8 0xb0655062526332105260506221606310)) = box27719_8_gram60_run0 := by decide +kernel

private theorem box27719_8_gram60_run : box27719_8_gram56_right.bind (run row27719Orientation.signs 8 0xb0655062526332105260506221606310) = box27719_8_gram60_run0 :=
  box27719_8_gram60_run0_eq

private def box27719_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram60_run0 0 0 1 6 (184542985463034) false).map Grid.toRows)
private def box27719_8_gram60_left : Option (Grid 12) := box27719_8_gram60_leftRows.map Grid.ofRows
private theorem box27719_8_gram60_left_eq : splitChild? row27719Orientation.signs box27719_8_gram60_run0 0 0 1 6 (184542985463034) false = box27719_8_gram60_left := by decide +kernel

private def box27719_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram60_run0 0 0 1 6 (184542985463034) true).map Grid.toRows)
private def box27719_8_gram60_right : Option (Grid 12) := box27719_8_gram60_rightRows.map Grid.ofRows
private theorem box27719_8_gram60_right_eq : splitChild? row27719Orientation.signs box27719_8_gram60_run0 0 0 1 6 (184542985463034) true = box27719_8_gram60_right := by decide +kernel

private def box27719_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram60_left.bind (run row27719Orientation.signs 32 0x6042645142516420542042a7a48664514251542042a7a486a2635263506284b1645153215490325084b921655263506264b15321b4903250526354b1b061645154903250b410a386b165b061506121606310))).map Grid.toRows)
private def box27719_8_gram61_run0 : Option (Grid 12) := box27719_8_gram61_run0Rows.map Grid.ofRows
private theorem box27719_8_gram61_run0_eq : (box27719_8_gram60_left.bind (run row27719Orientation.signs 32 0x6042645142516420542042a7a48664514251542042a7a486a2635263506284b1645153215490325084b921655263506264b15321b4903250526354b1b061645154903250b410a386b165b061506121606310)) = box27719_8_gram61_run0 := by decide +kernel

private def box27719_8_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram61_run0.bind (run row27719Orientation.signs 9 0x6042645142516420542042a7a48664514251))).map Grid.toRows)
private def box27719_8_gram61_run32 : Option (Grid 12) := box27719_8_gram61_run32Rows.map Grid.ofRows
private theorem box27719_8_gram61_run32_eq : (box27719_8_gram61_run0.bind (run row27719Orientation.signs 9 0x6042645142516420542042a7a48664514251)) = box27719_8_gram61_run32 := by decide +kernel

private theorem box27719_8_gram61_run : box27719_8_gram60_left.bind (run row27719Orientation.signs 41 0x6042645142516420542042a7a48664514251542042a7a486a2635263506284b1645153215490325084b921655263506264b15321b4903250526354b1b061645154903250b410a386b165b061506121606310) = box27719_8_gram61_run32 :=
  run_from_eq row27719Orientation.signs 32 9 0x6042645142516420542042a7a48664514251542042a7a486a2635263506284b1645153215490325084b921655263506264b15321b4903250526354b1b061645154903250b410a386b165b061506121606310 box27719_8_gram61_run0_eq (box27719_8_gram61_run32_eq)

def box27719_8_gram61 : Tree 12 := .close 41 0x6042645142516420542042a7a48664514251542042a7a486a2635263506284b1645153215490325084b921655263506264b15321b4903250526354b1b061645154903250b410a386b165b061506121606310
private theorem box27719_8_gram61_checked : box27719_8_gram61.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram60_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram61_run (by decide +kernel)

private def box27719_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram60_right.bind (run row27719Orientation.signs 9 0x21655263b061b4103210b1652165b0655061))).map Grid.toRows)
private def box27719_8_gram62_run0 : Option (Grid 12) := box27719_8_gram62_run0Rows.map Grid.ofRows
private theorem box27719_8_gram62_run0_eq : (box27719_8_gram60_right.bind (run row27719Orientation.signs 9 0x21655263b061b4103210b1652165b0655061)) = box27719_8_gram62_run0 := by decide +kernel

private theorem box27719_8_gram62_run : box27719_8_gram60_right.bind (run row27719Orientation.signs 9 0x21655263b061b4103210b1652165b0655061) = box27719_8_gram62_run0 :=
  box27719_8_gram62_run0_eq

private def box27719_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram62_run0 0 0 0 6 (195557695556982) false).map Grid.toRows)
private def box27719_8_gram62_left : Option (Grid 12) := box27719_8_gram62_leftRows.map Grid.ofRows
private theorem box27719_8_gram62_left_eq : splitChild? row27719Orientation.signs box27719_8_gram62_run0 0 0 0 6 (195557695556982) false = box27719_8_gram62_left := by decide +kernel

private def box27719_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_8_gram62_run0 0 0 0 6 (195557695556982) true).map Grid.toRows)
private def box27719_8_gram62_right : Option (Grid 12) := box27719_8_gram62_rightRows.map Grid.ofRows
private theorem box27719_8_gram62_right_eq : splitChild? row27719Orientation.signs box27719_8_gram62_run0 0 0 0 6 (195557695556982) true = box27719_8_gram62_right := by decide +kernel

private def box27719_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram62_left.bind (run row27719Orientation.signs 23 0x5421542042a7a4635263a253506254b1645153215490321043b9a386b36521655263905350615321216063103210))).map Grid.toRows)
private def box27719_8_gram63_run0 : Option (Grid 12) := box27719_8_gram63_run0Rows.map Grid.ofRows
private theorem box27719_8_gram63_run0_eq : (box27719_8_gram62_left.bind (run row27719Orientation.signs 23 0x5421542042a7a4635263a253506254b1645153215490321043b9a386b36521655263905350615321216063103210)) = box27719_8_gram63_run0 := by decide +kernel

private theorem box27719_8_gram63_run : box27719_8_gram62_left.bind (run row27719Orientation.signs 23 0x5421542042a7a4635263a253506254b1645153215490321043b9a386b36521655263905350615321216063103210) = box27719_8_gram63_run0 :=
  box27719_8_gram63_run0_eq

def box27719_8_gram63 : Tree 12 := .close 23 0x5421542042a7a4635263a253506254b1645153215490321043b9a386b36521655263905350615321216063103210
private theorem box27719_8_gram63_checked : box27719_8_gram63.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram62_left = true :=
  Tree.checkToFrom_close_eq box27719_8_gram63_run (by decide +kernel)

private def box27719_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_8_gram62_right.bind (run row27719Orientation.signs 21 0xb42042a7a486b265a25384b16451b051b490549084b9a386b0655263905350625321b490216063103210))).map Grid.toRows)
private def box27719_8_gram64_run0 : Option (Grid 12) := box27719_8_gram64_run0Rows.map Grid.ofRows
private theorem box27719_8_gram64_run0_eq : (box27719_8_gram62_right.bind (run row27719Orientation.signs 21 0xb42042a7a486b265a25384b16451b051b490549084b9a386b0655263905350625321b490216063103210)) = box27719_8_gram64_run0 := by decide +kernel

private theorem box27719_8_gram64_run : box27719_8_gram62_right.bind (run row27719Orientation.signs 21 0xb42042a7a486b265a25384b16451b051b490549084b9a386b0655263905350625321b490216063103210) = box27719_8_gram64_run0 :=
  box27719_8_gram64_run0_eq

def box27719_8_gram64 : Tree 12 := .close 21 0xb42042a7a486b265a25384b16451b051b490549084b9a386b0655263905350625321b490216063103210
private theorem box27719_8_gram64_checked : box27719_8_gram64.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram62_right = true :=
  Tree.checkToFrom_close_eq box27719_8_gram64_run (by decide +kernel)

def box27719_8_gram62 : Tree 12 := .split 9 0x21655263b061b4103210b1652165b0655061 0 6 (195557695556982) box27719_8_gram63 box27719_8_gram64
private theorem box27719_8_gram62_checked : box27719_8_gram62.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram60_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram62_run box27719_8_gram62_left_eq box27719_8_gram62_right_eq box27719_8_gram63_checked box27719_8_gram64_checked

def box27719_8_gram60 : Tree 12 := .split 8 0xb0655062526332105260506221606310 1 6 (184542985463034) box27719_8_gram61 box27719_8_gram62
private theorem box27719_8_gram60_checked : box27719_8_gram60.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram56_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram60_run box27719_8_gram60_left_eq box27719_8_gram60_right_eq box27719_8_gram61_checked box27719_8_gram62_checked

def box27719_8_gram56 : Tree 12 := .split 5 0xa3b8b365b16550616310 0 6 (184002584813056) box27719_8_gram57 box27719_8_gram60
private theorem box27719_8_gram56_checked : box27719_8_gram56.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram56_run box27719_8_gram56_left_eq box27719_8_gram56_right_eq box27719_8_gram57_checked box27719_8_gram60_checked

def box27719_8_gram48 : Tree 12 := .split 0 0x0 1 6 (161973164625161) box27719_8_gram49 box27719_8_gram56
private theorem box27719_8_gram48_checked : box27719_8_gram48.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram48_run box27719_8_gram48_left_eq box27719_8_gram48_right_eq box27719_8_gram49_checked box27719_8_gram56_checked

def box27719_8_gram34 : Tree 12 := .split 0 0x0 0 6 (160892363325204) box27719_8_gram35 box27719_8_gram48
theorem box27719_8_gram34_checked : box27719_8_gram34.checkToFrom row27719Orientation.signs (fun _ => false) box27719_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box27719_8_gram34_run box27719_8_gram34_left_eq box27719_8_gram34_right_eq box27719_8_gram35_checked box27719_8_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
