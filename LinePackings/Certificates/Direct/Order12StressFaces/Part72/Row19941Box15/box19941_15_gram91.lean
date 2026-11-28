module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

/-! # Gram checks for row 19941 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_15_gram91_run0 : Option (Grid 12) := box19941_15_gram91_run0Rows.map Grid.ofRows
private theorem box19941_15_gram91_run0_eq : (box19941_15_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_15_gram91_run0 := by decide +kernel

private theorem box19941_15_gram91_run : box19941_15_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_15_gram91_run0 :=
  box19941_15_gram91_run0_eq

private def box19941_15_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram91_run0 0 0 4 11 (67952274218334) false).map Grid.toRows)
private def box19941_15_gram91_left : Option (Grid 12) := box19941_15_gram91_leftRows.map Grid.ofRows
private theorem box19941_15_gram91_left_eq : splitChild? row19941Orientation.signs box19941_15_gram91_run0 0 0 4 11 (67952274218334) false = box19941_15_gram91_left := by decide +kernel

private def box19941_15_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram91_run0 0 0 4 11 (67952274218334) true).map Grid.toRows)
private def box19941_15_gram91_right : Option (Grid 12) := box19941_15_gram91_rightRows.map Grid.ofRows
private theorem box19941_15_gram91_right_eq : splitChild? row19941Orientation.signs box19941_15_gram91_run0 0 0 4 11 (67952274218334) true = box19941_15_gram91_right := by decide +kernel

private theorem box19941_15_gram92_run : box19941_15_gram91_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram91_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram91_left

private def box19941_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram91_left 0 0 3 11 (-138382159322380) false).map Grid.toRows)
private def box19941_15_gram92_left : Option (Grid 12) := box19941_15_gram92_leftRows.map Grid.ofRows
private theorem box19941_15_gram92_left_eq : splitChild? row19941Orientation.signs box19941_15_gram91_left 0 0 3 11 (-138382159322380) false = box19941_15_gram92_left := by decide +kernel

private def box19941_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram91_left 0 0 3 11 (-138382159322380) true).map Grid.toRows)
private def box19941_15_gram92_right : Option (Grid 12) := box19941_15_gram92_rightRows.map Grid.ofRows
private theorem box19941_15_gram92_right_eq : splitChild? row19941Orientation.signs box19941_15_gram91_left 0 0 3 11 (-138382159322380) true = box19941_15_gram92_right := by decide +kernel

private def box19941_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram92_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram93_run0 : Option (Grid 12) := box19941_15_gram93_run0Rows.map Grid.ofRows
private theorem box19941_15_gram93_run0_eq : (box19941_15_gram92_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram93_run0 := by decide +kernel

private theorem box19941_15_gram93_run : box19941_15_gram92_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram93_run0 :=
  box19941_15_gram93_run0_eq

def box19941_15_gram93 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram93_checked : box19941_15_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram92_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram93_run (by decide +kernel)

private theorem box19941_15_gram94_run : box19941_15_gram92_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram92_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram92_right

private def box19941_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram92_right 0 0 1 11 (91084123580941) false).map Grid.toRows)
private def box19941_15_gram94_left : Option (Grid 12) := box19941_15_gram94_leftRows.map Grid.ofRows
private theorem box19941_15_gram94_left_eq : splitChild? row19941Orientation.signs box19941_15_gram92_right 0 0 1 11 (91084123580941) false = box19941_15_gram94_left := by decide +kernel

private def box19941_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram92_right 0 0 1 11 (91084123580941) true).map Grid.toRows)
private def box19941_15_gram94_right : Option (Grid 12) := box19941_15_gram94_rightRows.map Grid.ofRows
private theorem box19941_15_gram94_right_eq : splitChild? row19941Orientation.signs box19941_15_gram92_right 0 0 1 11 (91084123580941) true = box19941_15_gram94_right := by decide +kernel

private def box19941_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram94_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_15_gram95_run0 : Option (Grid 12) := box19941_15_gram95_run0Rows.map Grid.ofRows
private theorem box19941_15_gram95_run0_eq : (box19941_15_gram94_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_15_gram95_run0 := by decide +kernel

private theorem box19941_15_gram95_run : box19941_15_gram94_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_15_gram95_run0 :=
  box19941_15_gram95_run0_eq

private def box19941_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram95_run0 0 0 4 11 (44820424855727) false).map Grid.toRows)
private def box19941_15_gram95_left : Option (Grid 12) := box19941_15_gram95_leftRows.map Grid.ofRows
private theorem box19941_15_gram95_left_eq : splitChild? row19941Orientation.signs box19941_15_gram95_run0 0 0 4 11 (44820424855727) false = box19941_15_gram95_left := by decide +kernel

private def box19941_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram95_run0 0 0 4 11 (44820424855727) true).map Grid.toRows)
private def box19941_15_gram95_right : Option (Grid 12) := box19941_15_gram95_rightRows.map Grid.ofRows
private theorem box19941_15_gram95_right_eq : splitChild? row19941Orientation.signs box19941_15_gram95_run0 0 0 4 11 (44820424855727) true = box19941_15_gram95_right := by decide +kernel

private theorem box19941_15_gram96_run : box19941_15_gram95_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram95_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram95_left

private def box19941_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram95_left 0 0 3 11 (-126299066132964) false).map Grid.toRows)
private def box19941_15_gram96_left : Option (Grid 12) := box19941_15_gram96_leftRows.map Grid.ofRows
private theorem box19941_15_gram96_left_eq : splitChild? row19941Orientation.signs box19941_15_gram95_left 0 0 3 11 (-126299066132964) false = box19941_15_gram96_left := by decide +kernel

private def box19941_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram95_left 0 0 3 11 (-126299066132964) true).map Grid.toRows)
private def box19941_15_gram96_right : Option (Grid 12) := box19941_15_gram96_rightRows.map Grid.ofRows
private theorem box19941_15_gram96_right_eq : splitChild? row19941Orientation.signs box19941_15_gram95_left 0 0 3 11 (-126299066132964) true = box19941_15_gram96_right := by decide +kernel

private def box19941_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram96_left.bind (run row19941Orientation.signs 7 0x71838173b073708193b887b381b3))).map Grid.toRows)
private def box19941_15_gram97_run0 : Option (Grid 12) := box19941_15_gram97_run0Rows.map Grid.ofRows
private theorem box19941_15_gram97_run0_eq : (box19941_15_gram96_left.bind (run row19941Orientation.signs 7 0x71838173b073708193b887b381b3)) = box19941_15_gram97_run0 := by decide +kernel

private theorem box19941_15_gram97_run : box19941_15_gram96_left.bind (run row19941Orientation.signs 7 0x71838173b073708193b887b381b3) = box19941_15_gram97_run0 :=
  box19941_15_gram97_run0_eq

private def box19941_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram97_run0 0 0 1 11 (79518198899637) false).map Grid.toRows)
private def box19941_15_gram97_left : Option (Grid 12) := box19941_15_gram97_leftRows.map Grid.ofRows
private theorem box19941_15_gram97_left_eq : splitChild? row19941Orientation.signs box19941_15_gram97_run0 0 0 1 11 (79518198899637) false = box19941_15_gram97_left := by decide +kernel

private def box19941_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram97_run0 0 0 1 11 (79518198899637) true).map Grid.toRows)
private def box19941_15_gram97_right : Option (Grid 12) := box19941_15_gram97_rightRows.map Grid.ofRows
private theorem box19941_15_gram97_right_eq : splitChild? row19941Orientation.signs box19941_15_gram97_run0 0 0 1 11 (79518198899637) true = box19941_15_gram97_right := by decide +kernel

private def box19941_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram97_left.bind (run row19941Orientation.signs 32 0xb051506260b4b6a7b671a67164b06120b6a760b4b671a67164b06120b6a760b4b671a67164b06120b6a760b4b671a6716120b6a760b4a67164b061206052653250b140b16320a1b460b4b073b652605250b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_15_gram98_run0 : Option (Grid 12) := box19941_15_gram98_run0Rows.map Grid.ofRows
private theorem box19941_15_gram98_run0_eq : (box19941_15_gram97_left.bind (run row19941Orientation.signs 32 0xb051506260b4b6a7b671a67164b06120b6a760b4b671a67164b06120b6a760b4b671a67164b06120b6a760b4b671a6716120b6a760b4a67164b061206052653250b140b16320a1b460b4b073b652605250b140b1b671b251b051b731)) = box19941_15_gram98_run0 := by decide +kernel

private def box19941_15_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram98_run0.bind (run row19941Orientation.signs 14 0xb051506260b4b6a7b671a67164b06120b6a760b4b671a67164b06120))).map Grid.toRows)
private def box19941_15_gram98_run32 : Option (Grid 12) := box19941_15_gram98_run32Rows.map Grid.ofRows
private theorem box19941_15_gram98_run32_eq : (box19941_15_gram98_run0.bind (run row19941Orientation.signs 14 0xb051506260b4b6a7b671a67164b06120b6a760b4b671a67164b06120)) = box19941_15_gram98_run32 := by decide +kernel

private theorem box19941_15_gram98_run : box19941_15_gram97_left.bind (run row19941Orientation.signs 46 0xb051506260b4b6a7b671a67164b06120b6a760b4b671a67164b06120b6a760b4b671a67164b06120b6a760b4b671a6716120b6a760b4a67164b061206052653250b140b16320a1b460b4b073b652605250b140b1b671b251b051b731) = box19941_15_gram98_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0xb051506260b4b6a7b671a67164b06120b6a760b4b671a67164b06120b6a760b4b671a67164b06120b6a760b4b671a6716120b6a760b4a67164b061206052653250b140b16320a1b460b4b073b652605250b140b1b671b251b051b731 box19941_15_gram98_run0_eq (box19941_15_gram98_run32_eq)

private def box19941_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram98_run32 0 0 4 11 (33254500174423) false).map Grid.toRows)
private def box19941_15_gram98_left : Option (Grid 12) := box19941_15_gram98_leftRows.map Grid.ofRows
private theorem box19941_15_gram98_left_eq : splitChild? row19941Orientation.signs box19941_15_gram98_run32 0 0 4 11 (33254500174423) false = box19941_15_gram98_left := by decide +kernel

private def box19941_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram98_run32 0 0 4 11 (33254500174423) true).map Grid.toRows)
private def box19941_15_gram98_right : Option (Grid 12) := box19941_15_gram98_rightRows.map Grid.ofRows
private theorem box19941_15_gram98_right_eq : splitChild? row19941Orientation.signs box19941_15_gram98_run32 0 0 4 11 (33254500174423) true = box19941_15_gram98_right := by decide +kernel

private def box19941_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram98_left.bind (run row19941Orientation.signs 32 0x9052953250b1956092609250954093b892b890b8b26560b4b654b05482a380a3b073a25390625062a05153419231403164b0b94021306520321043bab6a760b4b054a8b3a0b3b7a321539543a04390625062a67195719541a341534192319031403143bab6a7a2b5a5b4a3b4a1b460b4918454b143b1a67184b064b06120))).map Grid.toRows)
private def box19941_15_gram99_run0 : Option (Grid 12) := box19941_15_gram99_run0Rows.map Grid.ofRows
private theorem box19941_15_gram99_run0_eq : (box19941_15_gram98_left.bind (run row19941Orientation.signs 32 0x9052953250b1956092609250954093b892b890b8b26560b4b654b05482a380a3b073a25390625062a05153419231403164b0b94021306520321043bab6a760b4b054a8b3a0b3b7a321539543a04390625062a67195719541a341534192319031403143bab6a7a2b5a5b4a3b4a1b460b4918454b143b1a67184b064b06120)) = box19941_15_gram99_run0 := by decide +kernel

private def box19941_15_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram99_run0.bind (run row19941Orientation.signs 31 0x9052953250b1956092609250954093b892b890b8b26560b4b654b05482a380a3b073a25390625062a05153419231403164b0b94021306520321043bab6a7))).map Grid.toRows)
private def box19941_15_gram99_run32 : Option (Grid 12) := box19941_15_gram99_run32Rows.map Grid.ofRows
private theorem box19941_15_gram99_run32_eq : (box19941_15_gram99_run0.bind (run row19941Orientation.signs 31 0x9052953250b1956092609250954093b892b890b8b26560b4b654b05482a380a3b073a25390625062a05153419231403164b0b94021306520321043bab6a7)) = box19941_15_gram99_run32 := by decide +kernel

private theorem box19941_15_gram99_run : box19941_15_gram98_left.bind (run row19941Orientation.signs 63 0x9052953250b1956092609250954093b892b890b8b26560b4b654b05482a380a3b073a25390625062a05153419231403164b0b94021306520321043bab6a760b4b054a8b3a0b3b7a321539543a04390625062a67195719541a341534192319031403143bab6a7a2b5a5b4a3b4a1b460b4918454b143b1a67184b064b06120) = box19941_15_gram99_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0x9052953250b1956092609250954093b892b890b8b26560b4b654b05482a380a3b073a25390625062a05153419231403164b0b94021306520321043bab6a760b4b054a8b3a0b3b7a321539543a04390625062a67195719541a341534192319031403143bab6a7a2b5a5b4a3b4a1b460b4918454b143b1a67184b064b06120 box19941_15_gram99_run0_eq (box19941_15_gram99_run32_eq)

def box19941_15_gram99 : Tree 12 := .close 63 0x9052953250b1956092609250954093b892b890b8b26560b4b654b05482a380a3b073a25390625062a05153419231403164b0b94021306520321043bab6a760b4b054a8b3a0b3b7a321539543a04390625062a67195719541a341534192319031403143bab6a7a2b5a5b4a3b4a1b460b4918454b143b1a67184b064b06120
private theorem box19941_15_gram99_checked : box19941_15_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram98_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram99_run (by decide +kernel)

private def box19941_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram98_right.bind (run row19941Orientation.signs 11 0x80949062923193b8b940906292319031918440b184b0))).map Grid.toRows)
private def box19941_15_gram100_run0 : Option (Grid 12) := box19941_15_gram100_run0Rows.map Grid.ofRows
private theorem box19941_15_gram100_run0_eq : (box19941_15_gram98_right.bind (run row19941Orientation.signs 11 0x80949062923193b8b940906292319031918440b184b0)) = box19941_15_gram100_run0 := by decide +kernel

private theorem box19941_15_gram100_run : box19941_15_gram98_right.bind (run row19941Orientation.signs 11 0x80949062923193b8b940906292319031918440b184b0) = box19941_15_gram100_run0 :=
  box19941_15_gram100_run0_eq

def box19941_15_gram100 : Tree 12 := .close 11 0x80949062923193b8b940906292319031918440b184b0
private theorem box19941_15_gram100_checked : box19941_15_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram100_run (by decide +kernel)

def box19941_15_gram98 : Tree 12 := .split 46 0xb051506260b4b6a7b671a67164b06120b6a760b4b671a67164b06120b6a760b4b671a67164b06120b6a760b4b671a6716120b6a760b4a67164b061206052653250b140b16320a1b460b4b073b652605250b140b1b671b251b051b731 4 11 (33254500174423) box19941_15_gram99 box19941_15_gram100
private theorem box19941_15_gram98_checked : box19941_15_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram97_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram98_run box19941_15_gram98_left_eq box19941_15_gram98_right_eq box19941_15_gram99_checked box19941_15_gram100_checked

private def box19941_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram97_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram101_run0 : Option (Grid 12) := box19941_15_gram101_run0Rows.map Grid.ofRows
private theorem box19941_15_gram101_run0_eq : (box19941_15_gram97_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram101_run0 := by decide +kernel

private theorem box19941_15_gram101_run : box19941_15_gram97_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram101_run0 :=
  box19941_15_gram101_run0_eq

def box19941_15_gram101 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram101_checked : box19941_15_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram97_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram101_run (by decide +kernel)

def box19941_15_gram97 : Tree 12 := .split 7 0x71838173b073708193b887b381b3 1 11 (79518198899637) box19941_15_gram98 box19941_15_gram101
private theorem box19941_15_gram97_checked : box19941_15_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram96_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram97_run box19941_15_gram97_left_eq box19941_15_gram97_right_eq box19941_15_gram98_checked box19941_15_gram101_checked

private def box19941_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram96_right.bind (run row19941Orientation.signs 12 0x65326320b073605250b170818173b073708143ba87b381b3))).map Grid.toRows)
private def box19941_15_gram102_run0 : Option (Grid 12) := box19941_15_gram102_run0Rows.map Grid.ofRows
private theorem box19941_15_gram102_run0_eq : (box19941_15_gram96_right.bind (run row19941Orientation.signs 12 0x65326320b073605250b170818173b073708143ba87b381b3)) = box19941_15_gram102_run0 := by decide +kernel

private theorem box19941_15_gram102_run : box19941_15_gram96_right.bind (run row19941Orientation.signs 12 0x65326320b073605250b170818173b073708143ba87b381b3) = box19941_15_gram102_run0 :=
  box19941_15_gram102_run0_eq

private def box19941_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram102_run0 0 0 1 11 (79518198899637) false).map Grid.toRows)
private def box19941_15_gram102_left : Option (Grid 12) := box19941_15_gram102_leftRows.map Grid.ofRows
private theorem box19941_15_gram102_left_eq : splitChild? row19941Orientation.signs box19941_15_gram102_run0 0 0 1 11 (79518198899637) false = box19941_15_gram102_left := by decide +kernel

private def box19941_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram102_run0 0 0 1 11 (79518198899637) true).map Grid.toRows)
private def box19941_15_gram102_right : Option (Grid 12) := box19941_15_gram102_rightRows.map Grid.ofRows
private theorem box19941_15_gram102_right_eq : splitChild? row19941Orientation.signs box19941_15_gram102_run0 0 0 1 11 (79518198899637) true = box19941_15_gram102_right := by decide +kernel

private def box19941_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram102_left.bind (run row19941Orientation.signs 18 0x63206052653250b14351b7306320b073b652605254b170b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_15_gram103_run0 : Option (Grid 12) := box19941_15_gram103_run0Rows.map Grid.ofRows
private theorem box19941_15_gram103_run0_eq : (box19941_15_gram102_left.bind (run row19941Orientation.signs 18 0x63206052653250b14351b7306320b073b652605254b170b150b140b1b671b251b051b731)) = box19941_15_gram103_run0 := by decide +kernel

private theorem box19941_15_gram103_run : box19941_15_gram102_left.bind (run row19941Orientation.signs 18 0x63206052653250b14351b7306320b073b652605254b170b150b140b1b671b251b051b731) = box19941_15_gram103_run0 :=
  box19941_15_gram103_run0_eq

private def box19941_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram103_run0 0 0 4 11 (33254500174423) false).map Grid.toRows)
private def box19941_15_gram103_left : Option (Grid 12) := box19941_15_gram103_leftRows.map Grid.ofRows
private theorem box19941_15_gram103_left_eq : splitChild? row19941Orientation.signs box19941_15_gram103_run0 0 0 4 11 (33254500174423) false = box19941_15_gram103_left := by decide +kernel

private def box19941_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram103_run0 0 0 4 11 (33254500174423) true).map Grid.toRows)
private def box19941_15_gram103_right : Option (Grid 12) := box19941_15_gram103_rightRows.map Grid.ofRows
private theorem box19941_15_gram103_right_eq : splitChild? row19941Orientation.signs box19941_15_gram103_run0 0 0 4 11 (33254500174423) true = box19941_15_gram103_right := by decide +kernel

private def box19941_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram103_left.bind (run row19941Orientation.signs 32 0x84b08490b05480a3906250626052653250b190319286a0b460b4869493849184a8b3a0b382a3b073b671a341403184b064b061203210b6a760b4a8b3b7a3a2532153a0b1b671a6714351a051a34153414031612043baa2b5a5b4a1b460b454b1b67164b06120))).map Grid.toRows)
private def box19941_15_gram104_run0 : Option (Grid 12) := box19941_15_gram104_run0Rows.map Grid.ofRows
private theorem box19941_15_gram104_run0_eq : (box19941_15_gram103_left.bind (run row19941Orientation.signs 32 0x84b08490b05480a3906250626052653250b190319286a0b460b4869493849184a8b3a0b382a3b073b671a341403184b064b061203210b6a760b4a8b3b7a3a2532153a0b1b671a6714351a051a34153414031612043baa2b5a5b4a1b460b454b1b67164b06120)) = box19941_15_gram104_run0 := by decide +kernel

private def box19941_15_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram104_run0.bind (run row19941Orientation.signs 19 0x84b08490b05480a3906250626052653250b190319286a0b460b4869493849184a8b3a0b382a3))).map Grid.toRows)
private def box19941_15_gram104_run32 : Option (Grid 12) := box19941_15_gram104_run32Rows.map Grid.ofRows
private theorem box19941_15_gram104_run32_eq : (box19941_15_gram104_run0.bind (run row19941Orientation.signs 19 0x84b08490b05480a3906250626052653250b190319286a0b460b4869493849184a8b3a0b382a3)) = box19941_15_gram104_run32 := by decide +kernel

private theorem box19941_15_gram104_run : box19941_15_gram103_left.bind (run row19941Orientation.signs 51 0x84b08490b05480a3906250626052653250b190319286a0b460b4869493849184a8b3a0b382a3b073b671a341403184b064b061203210b6a760b4a8b3b7a3a2532153a0b1b671a6714351a051a34153414031612043baa2b5a5b4a1b460b454b1b67164b06120) = box19941_15_gram104_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x84b08490b05480a3906250626052653250b190319286a0b460b4869493849184a8b3a0b382a3b073b671a341403184b064b061203210b6a760b4a8b3b7a3a2532153a0b1b671a6714351a051a34153414031612043baa2b5a5b4a1b460b454b1b67164b06120 box19941_15_gram104_run0_eq (box19941_15_gram104_run32_eq)

def box19941_15_gram104 : Tree 12 := .close 51 0x84b08490b05480a3906250626052653250b190319286a0b460b4869493849184a8b3a0b382a3b073b671a341403184b064b061203210b6a760b4a8b3b7a3a2532153a0b1b671a6714351a051a34153414031612043baa2b5a5b4a1b460b454b1b67164b06120
private theorem box19941_15_gram104_checked : box19941_15_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram103_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram104_run (by decide +kernel)

private def box19941_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram103_right.bind (run row19941Orientation.signs 32 0x8496869486b3b6a3a6b1a34184b064b063b043b061b0b630b05450626052652061b460b4b65480a3653264b0b680b6a763758694a8b380a36532a34164b0a630b6a7a0b460b4a8b3a653b6714351a051a34184b064b0612075baa5b4a1b460b454b140b1b6716120))).map Grid.toRows)
private def box19941_15_gram105_run0 : Option (Grid 12) := box19941_15_gram105_run0Rows.map Grid.ofRows
private theorem box19941_15_gram105_run0_eq : (box19941_15_gram103_right.bind (run row19941Orientation.signs 32 0x8496869486b3b6a3a6b1a34184b064b063b043b061b0b630b05450626052652061b460b4b65480a3653264b0b680b6a763758694a8b380a36532a34164b0a630b6a7a0b460b4a8b3a653b6714351a051a34184b064b0612075baa5b4a1b460b454b140b1b6716120)) = box19941_15_gram105_run0 := by decide +kernel

private def box19941_15_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram105_run0.bind (run row19941Orientation.signs 20 0x8496869486b3b6a3a6b1a34184b064b063b043b061b0b630b05450626052652061b460b4b65480a3))).map Grid.toRows)
private def box19941_15_gram105_run32 : Option (Grid 12) := box19941_15_gram105_run32Rows.map Grid.ofRows
private theorem box19941_15_gram105_run32_eq : (box19941_15_gram105_run0.bind (run row19941Orientation.signs 20 0x8496869486b3b6a3a6b1a34184b064b063b043b061b0b630b05450626052652061b460b4b65480a3)) = box19941_15_gram105_run32 := by decide +kernel

private theorem box19941_15_gram105_run : box19941_15_gram103_right.bind (run row19941Orientation.signs 52 0x8496869486b3b6a3a6b1a34184b064b063b043b061b0b630b05450626052652061b460b4b65480a3653264b0b680b6a763758694a8b380a36532a34164b0a630b6a7a0b460b4a8b3a653b6714351a051a34184b064b0612075baa5b4a1b460b454b140b1b6716120) = box19941_15_gram105_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x8496869486b3b6a3a6b1a34184b064b063b043b061b0b630b05450626052652061b460b4b65480a3653264b0b680b6a763758694a8b380a36532a34164b0a630b6a7a0b460b4a8b3a653b6714351a051a34184b064b0612075baa5b4a1b460b454b140b1b6716120 box19941_15_gram105_run0_eq (box19941_15_gram105_run32_eq)

def box19941_15_gram105 : Tree 12 := .close 52 0x8496869486b3b6a3a6b1a34184b064b063b043b061b0b630b05450626052652061b460b4b65480a3653264b0b680b6a763758694a8b380a36532a34164b0a630b6a7a0b460b4a8b3a653b6714351a051a34184b064b0612075baa5b4a1b460b454b140b1b6716120
private theorem box19941_15_gram105_checked : box19941_15_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram103_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram105_run (by decide +kernel)

def box19941_15_gram103 : Tree 12 := .split 18 0x63206052653250b14351b7306320b073b652605254b170b150b140b1b671b251b051b731 4 11 (33254500174423) box19941_15_gram104 box19941_15_gram105
private theorem box19941_15_gram103_checked : box19941_15_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram102_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram103_run box19941_15_gram103_left_eq box19941_15_gram103_right_eq box19941_15_gram104_checked box19941_15_gram105_checked

private def box19941_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram102_right.bind (run row19941Orientation.signs 32 0xb46064988496869486b3b6a3a67360526532b05184b064b063b0b630b054506260b4b65480a3653264b06320b6a7a0b4b65460526532403164b0b680a630632043ba60b48694a8b3a0b3a0b1b671a34184b064b0b6a7a0738073a65360526532a5b150b14351a34140316320a1b487b3a1b370b3b073605254b143b170b150b1b051b731))).map Grid.toRows)
private def box19941_15_gram106_run0 : Option (Grid 12) := box19941_15_gram106_run0Rows.map Grid.ofRows
private theorem box19941_15_gram106_run0_eq : (box19941_15_gram102_right.bind (run row19941Orientation.signs 32 0xb46064988496869486b3b6a3a67360526532b05184b064b063b0b630b054506260b4b65480a3653264b06320b6a7a0b4b65460526532403164b0b680a630632043ba60b48694a8b3a0b3a0b1b671a34184b064b0b6a7a0738073a65360526532a5b150b14351a34140316320a1b487b3a1b370b3b073605254b143b170b150b1b051b731)) = box19941_15_gram106_run0 := by decide +kernel

private def box19941_15_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram106_run0.bind (run row19941Orientation.signs 32 0xb46064988496869486b3b6a3a67360526532b05184b064b063b0b630b054506260b4b65480a3653264b06320b6a7a0b4b65460526532403164b0b680a630632043ba60b4))).map Grid.toRows)
private def box19941_15_gram106_run32 : Option (Grid 12) := box19941_15_gram106_run32Rows.map Grid.ofRows
private theorem box19941_15_gram106_run32_eq : (box19941_15_gram106_run0.bind (run row19941Orientation.signs 32 0xb46064988496869486b3b6a3a67360526532b05184b064b063b0b630b054506260b4b65480a3653264b06320b6a7a0b4b65460526532403164b0b680a630632043ba60b4)) = box19941_15_gram106_run32 := by decide +kernel

private def box19941_15_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram106_run32.bind (run row19941Orientation.signs 2 0xb4606498))).map Grid.toRows)
private def box19941_15_gram106_run64 : Option (Grid 12) := box19941_15_gram106_run64Rows.map Grid.ofRows
private theorem box19941_15_gram106_run64_eq : (box19941_15_gram106_run32.bind (run row19941Orientation.signs 2 0xb4606498)) = box19941_15_gram106_run64 := by decide +kernel

private theorem box19941_15_gram106_run : box19941_15_gram102_right.bind (run row19941Orientation.signs 66 0xb46064988496869486b3b6a3a67360526532b05184b064b063b0b630b054506260b4b65480a3653264b06320b6a7a0b4b65460526532403164b0b680a630632043ba60b48694a8b3a0b3a0b1b671a34184b064b0b6a7a0738073a65360526532a5b150b14351a34140316320a1b487b3a1b370b3b073605254b143b170b150b1b051b731) = box19941_15_gram106_run64 :=
  run_from_eq row19941Orientation.signs 32 34 0xb46064988496869486b3b6a3a67360526532b05184b064b063b0b630b054506260b4b65480a3653264b06320b6a7a0b4b65460526532403164b0b680a630632043ba60b48694a8b3a0b3a0b1b671a34184b064b0b6a7a0738073a65360526532a5b150b14351a34140316320a1b487b3a1b370b3b073605254b143b170b150b1b051b731 box19941_15_gram106_run0_eq (run_from_eq row19941Orientation.signs 32 2 0xb46064988496869486b3b6a3a67360526532b05184b064b063b0b630b054506260b4b65480a3653264b06320b6a7a0b4b65460526532403164b0b680a630632043ba60b4 box19941_15_gram106_run32_eq (box19941_15_gram106_run64_eq))

def box19941_15_gram106 : Tree 12 := .close 66 0xb46064988496869486b3b6a3a67360526532b05184b064b063b0b630b054506260b4b65480a3653264b06320b6a7a0b4b65460526532403164b0b680a630632043ba60b48694a8b3a0b3a0b1b671a34184b064b0b6a7a0738073a65360526532a5b150b14351a34140316320a1b487b3a1b370b3b073605254b143b170b150b1b051b731
private theorem box19941_15_gram106_checked : box19941_15_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram102_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram106_run (by decide +kernel)

def box19941_15_gram102 : Tree 12 := .split 12 0x65326320b073605250b170818173b073708143ba87b381b3 1 11 (79518198899637) box19941_15_gram103 box19941_15_gram106
private theorem box19941_15_gram102_checked : box19941_15_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram96_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram102_run box19941_15_gram102_left_eq box19941_15_gram102_right_eq box19941_15_gram103_checked box19941_15_gram106_checked

def box19941_15_gram96 : Tree 12 := .split 0 0x0 3 11 (-126299066132964) box19941_15_gram97 box19941_15_gram102
private theorem box19941_15_gram96_checked : box19941_15_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram95_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram96_run box19941_15_gram96_left_eq box19941_15_gram96_right_eq box19941_15_gram97_checked box19941_15_gram102_checked

private def box19941_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram95_right.bind (run row19941Orientation.signs 6 0x70b4b07370b474baa5b454b1))).map Grid.toRows)
private def box19941_15_gram107_run0 : Option (Grid 12) := box19941_15_gram107_run0Rows.map Grid.ofRows
private theorem box19941_15_gram107_run0_eq : (box19941_15_gram95_right.bind (run row19941Orientation.signs 6 0x70b4b07370b474baa5b454b1)) = box19941_15_gram107_run0 := by decide +kernel

private theorem box19941_15_gram107_run : box19941_15_gram95_right.bind (run row19941Orientation.signs 6 0x70b4b07370b474baa5b454b1) = box19941_15_gram107_run0 :=
  box19941_15_gram107_run0_eq

private def box19941_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram107_run0 0 0 3 11 (-126299066132964) false).map Grid.toRows)
private def box19941_15_gram107_left : Option (Grid 12) := box19941_15_gram107_leftRows.map Grid.ofRows
private theorem box19941_15_gram107_left_eq : splitChild? row19941Orientation.signs box19941_15_gram107_run0 0 0 3 11 (-126299066132964) false = box19941_15_gram107_left := by decide +kernel

private def box19941_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram107_run0 0 0 3 11 (-126299066132964) true).map Grid.toRows)
private def box19941_15_gram107_right : Option (Grid 12) := box19941_15_gram107_rightRows.map Grid.ofRows
private theorem box19941_15_gram107_right_eq : splitChild? row19941Orientation.signs box19941_15_gram107_run0 0 0 3 11 (-126299066132964) true = box19941_15_gram107_right := by decide +kernel

private def box19941_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram107_left.bind (run row19941Orientation.signs 30 0xb6a7a67464b161b464b0b6a7a65361536152653263206052653250b140b1b6716571632061208173b073605250b1708174baa3b787b381b3b073b731))).map Grid.toRows)
private def box19941_15_gram108_run0 : Option (Grid 12) := box19941_15_gram108_run0Rows.map Grid.ofRows
private theorem box19941_15_gram108_run0_eq : (box19941_15_gram107_left.bind (run row19941Orientation.signs 30 0xb6a7a67464b161b464b0b6a7a65361536152653263206052653250b140b1b6716571632061208173b073605250b1708174baa3b787b381b3b073b731)) = box19941_15_gram108_run0 := by decide +kernel

private theorem box19941_15_gram108_run : box19941_15_gram107_left.bind (run row19941Orientation.signs 30 0xb6a7a67464b161b464b0b6a7a65361536152653263206052653250b140b1b6716571632061208173b073605250b1708174baa3b787b381b3b073b731) = box19941_15_gram108_run0 :=
  box19941_15_gram108_run0_eq

private def box19941_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram108_run0 0 0 1 11 (79518198899637) false).map Grid.toRows)
private def box19941_15_gram108_left : Option (Grid 12) := box19941_15_gram108_leftRows.map Grid.ofRows
private theorem box19941_15_gram108_left_eq : splitChild? row19941Orientation.signs box19941_15_gram108_run0 0 0 1 11 (79518198899637) false = box19941_15_gram108_left := by decide +kernel

private def box19941_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram108_run0 0 0 1 11 (79518198899637) true).map Grid.toRows)
private def box19941_15_gram108_right : Option (Grid 12) := box19941_15_gram108_rightRows.map Grid.ofRows
private theorem box19941_15_gram108_right_eq : splitChild? row19941Orientation.signs box19941_15_gram108_run0 0 0 1 11 (79518198899637) true = box19941_15_gram108_right := by decide +kernel

private def box19941_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram108_left.bind (run row19941Orientation.signs 32 0x80949062927197619184976484b064b0b680618061b4869464b17261b051b680618061b48694506284b064b0b6a760b4a67480737253605264b150b140b1b6717031612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_15_gram109_run0 : Option (Grid 12) := box19941_15_gram109_run0Rows.map Grid.ofRows
private theorem box19941_15_gram109_run0_eq : (box19941_15_gram108_left.bind (run row19941Orientation.signs 32 0x80949062927197619184976484b064b0b680618061b4869464b17261b051b680618061b48694506284b064b0b6a760b4a67480737253605264b150b140b1b6717031612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b150b140b1b671b051b731)) = box19941_15_gram109_run0 := by decide +kernel

private def box19941_15_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram109_run0.bind (run row19941Orientation.signs 19 0x80949062927197619184976484b064b0b680618061b4869464b17261b051b680618061b48694))).map Grid.toRows)
private def box19941_15_gram109_run32 : Option (Grid 12) := box19941_15_gram109_run32Rows.map Grid.ofRows
private theorem box19941_15_gram109_run32_eq : (box19941_15_gram109_run0.bind (run row19941Orientation.signs 19 0x80949062927197619184976484b064b0b680618061b4869464b17261b051b680618061b48694)) = box19941_15_gram109_run32 := by decide +kernel

private theorem box19941_15_gram109_run : box19941_15_gram108_left.bind (run row19941Orientation.signs 51 0x80949062927197619184976484b064b0b680618061b4869464b17261b051b680618061b48694506284b064b0b6a760b4a67480737253605264b150b140b1b6717031612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b150b140b1b671b051b731) = box19941_15_gram109_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x80949062927197619184976484b064b0b680618061b4869464b17261b051b680618061b48694506284b064b0b6a760b4a67480737253605264b150b140b1b6717031612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b150b140b1b671b051b731 box19941_15_gram109_run0_eq (box19941_15_gram109_run32_eq)

def box19941_15_gram109 : Tree 12 := .close 51 0x80949062927197619184976484b064b0b680618061b4869464b17261b051b680618061b48694506284b064b0b6a760b4a67480737253605264b150b140b1b6717031612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b150b140b1b671b051b731
private theorem box19941_15_gram109_checked : box19941_15_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram108_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram109_run (by decide +kernel)

private def box19941_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram108_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram110_run0 : Option (Grid 12) := box19941_15_gram110_run0Rows.map Grid.ofRows
private theorem box19941_15_gram110_run0_eq : (box19941_15_gram108_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram110_run0 := by decide +kernel

private theorem box19941_15_gram110_run : box19941_15_gram108_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram110_run0 :=
  box19941_15_gram110_run0_eq

def box19941_15_gram110 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram110_checked : box19941_15_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram108_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram110_run (by decide +kernel)

def box19941_15_gram108 : Tree 12 := .split 30 0xb6a7a67464b161b464b0b6a7a65361536152653263206052653250b140b1b6716571632061208173b073605250b1708174baa3b787b381b3b073b731 1 11 (79518198899637) box19941_15_gram109 box19941_15_gram110
private theorem box19941_15_gram108_checked : box19941_15_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram107_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram108_run box19941_15_gram108_left_eq box19941_15_gram108_right_eq box19941_15_gram109_checked box19941_15_gram110_checked

private def box19941_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram107_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_15_gram111_run0 : Option (Grid 12) := box19941_15_gram111_run0Rows.map Grid.ofRows
private theorem box19941_15_gram111_run0_eq : (box19941_15_gram107_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_15_gram111_run0 := by decide +kernel

private theorem box19941_15_gram111_run : box19941_15_gram107_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_15_gram111_run0 :=
  box19941_15_gram111_run0_eq

private def box19941_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram111_run0 0 0 1 11 (79518198899637) false).map Grid.toRows)
private def box19941_15_gram111_left : Option (Grid 12) := box19941_15_gram111_leftRows.map Grid.ofRows
private theorem box19941_15_gram111_left_eq : splitChild? row19941Orientation.signs box19941_15_gram111_run0 0 0 1 11 (79518198899637) false = box19941_15_gram111_left := by decide +kernel

private def box19941_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram111_run0 0 0 1 11 (79518198899637) true).map Grid.toRows)
private def box19941_15_gram111_right : Option (Grid 12) := box19941_15_gram111_rightRows.map Grid.ofRows
private theorem box19941_15_gram111_right_eq : splitChild? row19941Orientation.signs box19941_15_gram111_run0 0 0 1 11 (79518198899637) true = box19941_15_gram111_right := by decide +kernel

private def box19941_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram111_left.bind (run row19941Orientation.signs 28 0x50b140b1b671b73071bab6a7b073a653615260526532a341b730632060526532a5b150b143516320a1b4b073605254b170b150b1b051b731))).map Grid.toRows)
private def box19941_15_gram112_run0 : Option (Grid 12) := box19941_15_gram112_run0Rows.map Grid.ofRows
private theorem box19941_15_gram112_run0_eq : (box19941_15_gram111_left.bind (run row19941Orientation.signs 28 0x50b140b1b671b73071bab6a7b073a653615260526532a341b730632060526532a5b150b143516320a1b4b073605254b170b150b1b051b731)) = box19941_15_gram112_run0 := by decide +kernel

private theorem box19941_15_gram112_run : box19941_15_gram111_left.bind (run row19941Orientation.signs 28 0x50b140b1b671b73071bab6a7b073a653615260526532a341b730632060526532a5b150b143516320a1b4b073605254b170b150b1b051b731) = box19941_15_gram112_run0 :=
  box19941_15_gram112_run0_eq

private def box19941_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram112_run0 0 0 4 11 (56386349537030) false).map Grid.toRows)
private def box19941_15_gram112_left : Option (Grid 12) := box19941_15_gram112_leftRows.map Grid.ofRows
private theorem box19941_15_gram112_left_eq : splitChild? row19941Orientation.signs box19941_15_gram112_run0 0 0 4 11 (56386349537030) false = box19941_15_gram112_left := by decide +kernel

private def box19941_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram112_run0 0 0 4 11 (56386349537030) true).map Grid.toRows)
private def box19941_15_gram112_right : Option (Grid 12) := box19941_15_gram112_rightRows.map Grid.ofRows
private theorem box19941_15_gram112_right_eq : splitChild? row19941Orientation.signs box19941_15_gram112_run0 0 0 4 11 (56386349537030) true = box19941_15_gram112_right := by decide +kernel

private def box19941_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram112_left.bind (run row19941Orientation.signs 32 0x809480b3b06390626052653292b1b6a1b961b251b05184b063b061b0b6302130321021b5b26561b460b491a4a964b654b054506260526532b6a164b063b061b0b630b6a761b460b4b6546532b6a164b0b680a6306120b6a76375a3b461b460b4869491848173a6534351a051a34184b064b0b680431075ba71baa5b4a1b460b4869454b140b184b064b0))).map Grid.toRows)
private def box19941_15_gram113_run0 : Option (Grid 12) := box19941_15_gram113_run0Rows.map Grid.ofRows
private theorem box19941_15_gram113_run0_eq : (box19941_15_gram112_left.bind (run row19941Orientation.signs 32 0x809480b3b06390626052653292b1b6a1b961b251b05184b063b061b0b6302130321021b5b26561b460b491a4a964b654b054506260526532b6a164b063b061b0b630b6a761b460b4b6546532b6a164b0b680a6306120b6a76375a3b461b460b4869491848173a6534351a051a34184b064b0b680431075ba71baa5b4a1b460b4869454b140b184b064b0)) = box19941_15_gram113_run0 := by decide +kernel

private def box19941_15_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram113_run0.bind (run row19941Orientation.signs 32 0x809480b3b06390626052653292b1b6a1b961b251b05184b063b061b0b6302130321021b5b26561b460b491a4a964b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654))).map Grid.toRows)
private def box19941_15_gram113_run32 : Option (Grid 12) := box19941_15_gram113_run32Rows.map Grid.ofRows
private theorem box19941_15_gram113_run32_eq : (box19941_15_gram113_run0.bind (run row19941Orientation.signs 32 0x809480b3b06390626052653292b1b6a1b961b251b05184b063b061b0b6302130321021b5b26561b460b491a4a964b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654)) = box19941_15_gram113_run32 := by decide +kernel

private def box19941_15_gram113_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram113_run32.bind (run row19941Orientation.signs 5 0x809480b3b06390626052))).map Grid.toRows)
private def box19941_15_gram113_run64 : Option (Grid 12) := box19941_15_gram113_run64Rows.map Grid.ofRows
private theorem box19941_15_gram113_run64_eq : (box19941_15_gram113_run32.bind (run row19941Orientation.signs 5 0x809480b3b06390626052)) = box19941_15_gram113_run64 := by decide +kernel

private theorem box19941_15_gram113_run : box19941_15_gram112_left.bind (run row19941Orientation.signs 69 0x809480b3b06390626052653292b1b6a1b961b251b05184b063b061b0b6302130321021b5b26561b460b491a4a964b654b054506260526532b6a164b063b061b0b630b6a761b460b4b6546532b6a164b0b680a6306120b6a76375a3b461b460b4869491848173a6534351a051a34184b064b0b680431075ba71baa5b4a1b460b4869454b140b184b064b0) = box19941_15_gram113_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0x809480b3b06390626052653292b1b6a1b961b251b05184b063b061b0b6302130321021b5b26561b460b491a4a964b654b054506260526532b6a164b063b061b0b630b6a761b460b4b6546532b6a164b0b680a6306120b6a76375a3b461b460b4869491848173a6534351a051a34184b064b0b680431075ba71baa5b4a1b460b4869454b140b184b064b0 box19941_15_gram113_run0_eq (run_from_eq row19941Orientation.signs 32 5 0x809480b3b06390626052653292b1b6a1b961b251b05184b063b061b0b6302130321021b5b26561b460b491a4a964b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654 box19941_15_gram113_run32_eq (box19941_15_gram113_run64_eq))

def box19941_15_gram113 : Tree 12 := .close 69 0x809480b3b06390626052653292b1b6a1b961b251b05184b063b061b0b6302130321021b5b26561b460b491a4a964b654b054506260526532b6a164b063b061b0b630b6a761b460b4b6546532b6a164b0b680a6306120b6a76375a3b461b460b4869491848173a6534351a051a34184b064b0b680431075ba71baa5b4a1b460b4869454b140b184b064b0
private theorem box19941_15_gram113_checked : box19941_15_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram112_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram113_run (by decide +kernel)

private def box19941_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram112_right.bind (run row19941Orientation.signs 7 0xba71b74174bab7a1b74174baa1b4))).map Grid.toRows)
private def box19941_15_gram114_run0 : Option (Grid 12) := box19941_15_gram114_run0Rows.map Grid.ofRows
private theorem box19941_15_gram114_run0_eq : (box19941_15_gram112_right.bind (run row19941Orientation.signs 7 0xba71b74174bab7a1b74174baa1b4)) = box19941_15_gram114_run0 := by decide +kernel

private theorem box19941_15_gram114_run : box19941_15_gram112_right.bind (run row19941Orientation.signs 7 0xba71b74174bab7a1b74174baa1b4) = box19941_15_gram114_run0 :=
  box19941_15_gram114_run0_eq

def box19941_15_gram114 : Tree 12 := .close 7 0xba71b74174bab7a1b74174baa1b4
private theorem box19941_15_gram114_checked : box19941_15_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram112_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram114_run (by decide +kernel)

def box19941_15_gram112 : Tree 12 := .split 28 0x50b140b1b671b73071bab6a7b073a653615260526532a341b730632060526532a5b150b143516320a1b4b073605254b170b150b1b051b731 4 11 (56386349537030) box19941_15_gram113 box19941_15_gram114
private theorem box19941_15_gram112_checked : box19941_15_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram111_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram112_run box19941_15_gram112_left_eq box19941_15_gram112_right_eq box19941_15_gram113_checked box19941_15_gram114_checked

private def box19941_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram111_right.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b464b063b0b63072616351b051b68061808694506264b0b6a761b460b4b6546532a6b164b0b6806180632061b48694978164b0b680b6a786949184a65372536052653284b064b06320b6a781738073a65360526532a5b1a3b150b140b1632071baa1b487b381b370b3b073605254b170b150b1b671b051b731))).map Grid.toRows)
private def box19941_15_gram115_run0 : Option (Grid 12) := box19941_15_gram115_run0Rows.map Grid.ofRows
private theorem box19941_15_gram115_run0_eq : (box19941_15_gram111_right.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b464b063b0b63072616351b051b68061808694506264b0b6a761b460b4b6546532a6b164b0b6806180632061b48694978164b0b680b6a786949184a65372536052653284b064b06320b6a781738073a65360526532a5b1a3b150b140b1632071baa1b487b381b370b3b073605254b170b150b1b671b051b731)) = box19941_15_gram115_run0 := by decide +kernel

private def box19941_15_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram115_run0.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b464b063b0b63072616351b051b68061808694506264b0b6a761b460b4b6546532a6b164b0b6806180632061b48694978164b0b680b6a78694))).map Grid.toRows)
private def box19941_15_gram115_run32 : Option (Grid 12) := box19941_15_gram115_run32Rows.map Grid.ofRows
private theorem box19941_15_gram115_run32_eq : (box19941_15_gram115_run0.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b464b063b0b63072616351b051b68061808694506264b0b6a761b460b4b6546532a6b164b0b6806180632061b48694978164b0b680b6a78694)) = box19941_15_gram115_run32 := by decide +kernel

private def box19941_15_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram115_run32.bind (run row19941Orientation.signs 3 0x809490629271))).map Grid.toRows)
private def box19941_15_gram115_run64 : Option (Grid 12) := box19941_15_gram115_run64Rows.map Grid.ofRows
private theorem box19941_15_gram115_run64_eq : (box19941_15_gram115_run32.bind (run row19941Orientation.signs 3 0x809490629271)) = box19941_15_gram115_run64 := by decide +kernel

private theorem box19941_15_gram115_run : box19941_15_gram111_right.bind (run row19941Orientation.signs 67 0x8094906292719761613061b460b464b063b0b63072616351b051b68061808694506264b0b6a761b460b4b6546532a6b164b0b6806180632061b48694978164b0b680b6a786949184a65372536052653284b064b06320b6a781738073a65360526532a5b1a3b150b140b1632071baa1b487b381b370b3b073605254b170b150b1b671b051b731) = box19941_15_gram115_run64 :=
  run_from_eq row19941Orientation.signs 32 35 0x8094906292719761613061b460b464b063b0b63072616351b051b68061808694506264b0b6a761b460b4b6546532a6b164b0b6806180632061b48694978164b0b680b6a786949184a65372536052653284b064b06320b6a781738073a65360526532a5b1a3b150b140b1632071baa1b487b381b370b3b073605254b170b150b1b671b051b731 box19941_15_gram115_run0_eq (run_from_eq row19941Orientation.signs 32 3 0x8094906292719761613061b460b464b063b0b63072616351b051b68061808694506264b0b6a761b460b4b6546532a6b164b0b6806180632061b48694978164b0b680b6a78694 box19941_15_gram115_run32_eq (box19941_15_gram115_run64_eq))

def box19941_15_gram115 : Tree 12 := .close 67 0x8094906292719761613061b460b464b063b0b63072616351b051b68061808694506264b0b6a761b460b4b6546532a6b164b0b6806180632061b48694978164b0b680b6a786949184a65372536052653284b064b06320b6a781738073a65360526532a5b1a3b150b140b1632071baa1b487b381b370b3b073605254b170b150b1b671b051b731
private theorem box19941_15_gram115_checked : box19941_15_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram111_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram115_run (by decide +kernel)

def box19941_15_gram111 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (79518198899637) box19941_15_gram112 box19941_15_gram115
private theorem box19941_15_gram111_checked : box19941_15_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram107_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram111_run box19941_15_gram111_left_eq box19941_15_gram111_right_eq box19941_15_gram112_checked box19941_15_gram115_checked

def box19941_15_gram107 : Tree 12 := .split 6 0x70b4b07370b474baa5b454b1 3 11 (-126299066132964) box19941_15_gram108 box19941_15_gram111
private theorem box19941_15_gram107_checked : box19941_15_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram95_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram107_run box19941_15_gram107_left_eq box19941_15_gram107_right_eq box19941_15_gram108_checked box19941_15_gram111_checked

def box19941_15_gram95 : Tree 12 := .split 1 0xb051 4 11 (44820424855727) box19941_15_gram96 box19941_15_gram107
private theorem box19941_15_gram95_checked : box19941_15_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram94_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram95_run box19941_15_gram95_left_eq box19941_15_gram95_right_eq box19941_15_gram96_checked box19941_15_gram107_checked

private def box19941_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram94_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram116_run0 : Option (Grid 12) := box19941_15_gram116_run0Rows.map Grid.ofRows
private theorem box19941_15_gram116_run0_eq : (box19941_15_gram94_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram116_run0 := by decide +kernel

private theorem box19941_15_gram116_run : box19941_15_gram94_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram116_run0 :=
  box19941_15_gram116_run0_eq

def box19941_15_gram116 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram116_checked : box19941_15_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram94_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram116_run (by decide +kernel)

def box19941_15_gram94 : Tree 12 := .split 0 0x0 1 11 (91084123580941) box19941_15_gram95 box19941_15_gram116
private theorem box19941_15_gram94_checked : box19941_15_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram92_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram94_run box19941_15_gram94_left_eq box19941_15_gram94_right_eq box19941_15_gram95_checked box19941_15_gram116_checked

def box19941_15_gram92 : Tree 12 := .split 0 0x0 3 11 (-138382159322380) box19941_15_gram93 box19941_15_gram94
private theorem box19941_15_gram92_checked : box19941_15_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram91_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram92_run box19941_15_gram92_left_eq box19941_15_gram92_right_eq box19941_15_gram93_checked box19941_15_gram94_checked

private def box19941_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram91_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_15_gram117_run0 : Option (Grid 12) := box19941_15_gram117_run0Rows.map Grid.ofRows
private theorem box19941_15_gram117_run0_eq : (box19941_15_gram91_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_15_gram117_run0 := by decide +kernel

private theorem box19941_15_gram117_run : box19941_15_gram91_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_15_gram117_run0 :=
  box19941_15_gram117_run0_eq

private def box19941_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram117_run0 0 0 3 11 (-148686246677885) false).map Grid.toRows)
private def box19941_15_gram117_left : Option (Grid 12) := box19941_15_gram117_leftRows.map Grid.ofRows
private theorem box19941_15_gram117_left_eq : splitChild? row19941Orientation.signs box19941_15_gram117_run0 0 0 3 11 (-148686246677885) false = box19941_15_gram117_left := by decide +kernel

private def box19941_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram117_run0 0 0 3 11 (-148686246677885) true).map Grid.toRows)
private def box19941_15_gram117_right : Option (Grid 12) := box19941_15_gram117_rightRows.map Grid.ofRows
private theorem box19941_15_gram117_right_eq : splitChild? row19941Orientation.signs box19941_15_gram117_run0 0 0 3 11 (-148686246677885) true = box19941_15_gram117_right := by decide +kernel

private def box19941_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram117_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram118_run0 : Option (Grid 12) := box19941_15_gram118_run0Rows.map Grid.ofRows
private theorem box19941_15_gram118_run0_eq : (box19941_15_gram117_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram118_run0 := by decide +kernel

private theorem box19941_15_gram118_run : box19941_15_gram117_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram118_run0 :=
  box19941_15_gram118_run0_eq

def box19941_15_gram118 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram118_checked : box19941_15_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram117_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram118_run (by decide +kernel)

private theorem box19941_15_gram119_run : box19941_15_gram117_right.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram117_right :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram117_right

private def box19941_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram117_right 0 0 1 11 (91084123580941) false).map Grid.toRows)
private def box19941_15_gram119_left : Option (Grid 12) := box19941_15_gram119_leftRows.map Grid.ofRows
private theorem box19941_15_gram119_left_eq : splitChild? row19941Orientation.signs box19941_15_gram117_right 0 0 1 11 (91084123580941) false = box19941_15_gram119_left := by decide +kernel

private def box19941_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram117_right 0 0 1 11 (91084123580941) true).map Grid.toRows)
private def box19941_15_gram119_right : Option (Grid 12) := box19941_15_gram119_rightRows.map Grid.ofRows
private theorem box19941_15_gram119_right_eq : splitChild? row19941Orientation.signs box19941_15_gram117_right 0 0 1 11 (91084123580941) true = box19941_15_gram119_right := by decide +kernel

private def box19941_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram119_left.bind (run row19941Orientation.signs 12 0xba71b74171baa1b4b47174bab471b74174bab74174bab741))).map Grid.toRows)
private def box19941_15_gram120_run0 : Option (Grid 12) := box19941_15_gram120_run0Rows.map Grid.ofRows
private theorem box19941_15_gram120_run0_eq : (box19941_15_gram119_left.bind (run row19941Orientation.signs 12 0xba71b74171baa1b4b47174bab471b74174bab74174bab741)) = box19941_15_gram120_run0 := by decide +kernel

private theorem box19941_15_gram120_run : box19941_15_gram119_left.bind (run row19941Orientation.signs 12 0xba71b74171baa1b4b47174bab471b74174bab74174bab741) = box19941_15_gram120_run0 :=
  box19941_15_gram120_run0_eq

def box19941_15_gram120 : Tree 12 := .close 12 0xba71b74171baa1b4b47174bab471b74174bab74174bab741
private theorem box19941_15_gram120_checked : box19941_15_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram119_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram120_run (by decide +kernel)

private def box19941_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram119_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_15_gram121_run0 : Option (Grid 12) := box19941_15_gram121_run0Rows.map Grid.ofRows
private theorem box19941_15_gram121_run0_eq : (box19941_15_gram119_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_15_gram121_run0 := by decide +kernel

private theorem box19941_15_gram121_run : box19941_15_gram119_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_15_gram121_run0 :=
  box19941_15_gram121_run0_eq

def box19941_15_gram121 : Tree 12 := .close 1 0xb031
private theorem box19941_15_gram121_checked : box19941_15_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram119_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram121_run (by decide +kernel)

def box19941_15_gram119 : Tree 12 := .split 0 0x0 1 11 (91084123580941) box19941_15_gram120 box19941_15_gram121
private theorem box19941_15_gram119_checked : box19941_15_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram117_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram119_run box19941_15_gram119_left_eq box19941_15_gram119_right_eq box19941_15_gram120_checked box19941_15_gram121_checked

def box19941_15_gram117 : Tree 12 := .split 1 0x74ba 3 11 (-148686246677885) box19941_15_gram118 box19941_15_gram119
private theorem box19941_15_gram117_checked : box19941_15_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram91_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram117_run box19941_15_gram117_left_eq box19941_15_gram117_right_eq box19941_15_gram118_checked box19941_15_gram119_checked

def box19941_15_gram91 : Tree 12 := .split 1 0xb731 4 11 (67952274218334) box19941_15_gram92 box19941_15_gram117
theorem box19941_15_gram91_checked : box19941_15_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram91_run box19941_15_gram91_left_eq box19941_15_gram91_right_eq box19941_15_gram92_checked box19941_15_gram117_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
