module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_25_gram111_run : box19941_25_gram73_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram73_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram73_right

private def box19941_25_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram73_right 0 0 3 11 (-129203739988457) false).map Grid.toRows)
private def box19941_25_gram111_left : Option (Grid 12) := box19941_25_gram111_leftRows.map Grid.ofRows
private theorem box19941_25_gram111_left_eq : splitChild? row19941Orientation.signs box19941_25_gram73_right 0 0 3 11 (-129203739988457) false = box19941_25_gram111_left := by decide +kernel

private def box19941_25_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram73_right 0 0 3 11 (-129203739988457) true).map Grid.toRows)
private def box19941_25_gram111_right : Option (Grid 12) := box19941_25_gram111_rightRows.map Grid.ofRows
private theorem box19941_25_gram111_right_eq : splitChild? row19941Orientation.signs box19941_25_gram73_right 0 0 3 11 (-129203739988457) true = box19941_25_gram111_right := by decide +kernel

private def box19941_25_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram111_left.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3))).map Grid.toRows)
private def box19941_25_gram112_run0 : Option (Grid 12) := box19941_25_gram112_run0Rows.map Grid.ofRows
private theorem box19941_25_gram112_run0_eq : (box19941_25_gram111_left.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3)) = box19941_25_gram112_run0 := by decide +kernel

private theorem box19941_25_gram112_run : box19941_25_gram111_left.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3) = box19941_25_gram112_run0 :=
  box19941_25_gram112_run0_eq

private def box19941_25_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram112_run0 0 0 1 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram112_left : Option (Grid 12) := box19941_25_gram112_leftRows.map Grid.ofRows
private theorem box19941_25_gram112_left_eq : splitChild? row19941Orientation.signs box19941_25_gram112_run0 0 0 1 11 (61157902896870) false = box19941_25_gram112_left := by decide +kernel

private def box19941_25_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram112_run0 0 0 1 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram112_right : Option (Grid 12) := box19941_25_gram112_rightRows.map Grid.ofRows
private theorem box19941_25_gram112_right_eq : splitChild? row19941Orientation.signs box19941_25_gram112_run0 0 0 1 11 (61157902896870) true = box19941_25_gram112_right := by decide +kernel

private def box19941_25_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram112_left.bind (run row19941Orientation.signs 17 0x605250b1b0736532657170316320612074ba71baa1b4b652605250b1b251b731b031))).map Grid.toRows)
private def box19941_25_gram113_run0 : Option (Grid 12) := box19941_25_gram113_run0Rows.map Grid.ofRows
private theorem box19941_25_gram113_run0_eq : (box19941_25_gram112_left.bind (run row19941Orientation.signs 17 0x605250b1b0736532657170316320612074ba71baa1b4b652605250b1b251b731b031)) = box19941_25_gram113_run0 := by decide +kernel

private theorem box19941_25_gram113_run : box19941_25_gram112_left.bind (run row19941Orientation.signs 17 0x605250b1b0736532657170316320612074ba71baa1b4b652605250b1b251b731b031) = box19941_25_gram113_run0 :=
  box19941_25_gram113_run0_eq

private def box19941_25_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram113_run0 0 0 4 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram113_left : Option (Grid 12) := box19941_25_gram113_leftRows.map Grid.ofRows
private theorem box19941_25_gram113_left_eq : splitChild? row19941Orientation.signs box19941_25_gram113_run0 0 0 4 11 (61157902896870) false = box19941_25_gram113_left := by decide +kernel

private def box19941_25_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram113_run0 0 0 4 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram113_right : Option (Grid 12) := box19941_25_gram113_rightRows.map Grid.ofRows
private theorem box19941_25_gram113_right_eq : splitChild? row19941Orientation.signs box19941_25_gram113_run0 0 0 4 11 (61157902896870) true = box19941_25_gram113_right := by decide +kernel

private def box19941_25_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram113_left.bind (run row19941Orientation.signs 7 0xb671612074b1a67171baa1b454b1))).map Grid.toRows)
private def box19941_25_gram114_run0 : Option (Grid 12) := box19941_25_gram114_run0Rows.map Grid.ofRows
private theorem box19941_25_gram114_run0_eq : (box19941_25_gram113_left.bind (run row19941Orientation.signs 7 0xb671612074b1a67171baa1b454b1)) = box19941_25_gram114_run0 := by decide +kernel

private theorem box19941_25_gram114_run : box19941_25_gram113_left.bind (run row19941Orientation.signs 7 0xb671612074b1a67171baa1b454b1) = box19941_25_gram114_run0 :=
  box19941_25_gram114_run0_eq

private def box19941_25_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram114_run0 0 0 3 11 (-134874226412756) false).map Grid.toRows)
private def box19941_25_gram114_left : Option (Grid 12) := box19941_25_gram114_leftRows.map Grid.ofRows
private theorem box19941_25_gram114_left_eq : splitChild? row19941Orientation.signs box19941_25_gram114_run0 0 0 3 11 (-134874226412756) false = box19941_25_gram114_left := by decide +kernel

private def box19941_25_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram114_run0 0 0 3 11 (-134874226412756) true).map Grid.toRows)
private def box19941_25_gram114_right : Option (Grid 12) := box19941_25_gram114_rightRows.map Grid.ofRows
private theorem box19941_25_gram114_right_eq : splitChild? row19941Orientation.signs box19941_25_gram114_run0 0 0 3 11 (-134874226412756) true = box19941_25_gram114_right := by decide +kernel

private def box19941_25_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram114_left.bind (run row19941Orientation.signs 27 0x6152653297819041637061b460b4918484b064b081738073605250b140b1b6717031612071ba60b487b381b3b07340b1b671b731b031))).map Grid.toRows)
private def box19941_25_gram115_run0 : Option (Grid 12) := box19941_25_gram115_run0Rows.map Grid.ofRows
private theorem box19941_25_gram115_run0_eq : (box19941_25_gram114_left.bind (run row19941Orientation.signs 27 0x6152653297819041637061b460b4918484b064b081738073605250b140b1b6717031612071ba60b487b381b3b07340b1b671b731b031)) = box19941_25_gram115_run0 := by decide +kernel

private theorem box19941_25_gram115_run : box19941_25_gram114_left.bind (run row19941Orientation.signs 27 0x6152653297819041637061b460b4918484b064b081738073605250b140b1b6717031612071ba60b487b381b3b07340b1b671b731b031) = box19941_25_gram115_run0 :=
  box19941_25_gram115_run0_eq

private def box19941_25_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram115_run0 0 0 1 11 (55487416472571) false).map Grid.toRows)
private def box19941_25_gram115_left : Option (Grid 12) := box19941_25_gram115_leftRows.map Grid.ofRows
private theorem box19941_25_gram115_left_eq : splitChild? row19941Orientation.signs box19941_25_gram115_run0 0 0 1 11 (55487416472571) false = box19941_25_gram115_left := by decide +kernel

private def box19941_25_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram115_run0 0 0 1 11 (55487416472571) true).map Grid.toRows)
private def box19941_25_gram115_right : Option (Grid 12) := box19941_25_gram115_rightRows.map Grid.ofRows
private theorem box19941_25_gram115_right_eq : splitChild? row19941Orientation.signs box19941_25_gram115_run0 0 0 1 11 (55487416472571) true = box19941_25_gram115_right := by decide +kernel

private def box19941_25_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram115_left.bind (run row19941Orientation.signs 32 0x609490649062605264b192b160b1b6a1b671a67161b0b680b94021306520321071ba9076b265a1b461b460b486949184908481b380b321535062b6526052653253b160b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_25_gram116_run0 : Option (Grid 12) := box19941_25_gram116_run0Rows.map Grid.ofRows
private theorem box19941_25_gram116_run0_eq : (box19941_25_gram115_left.bind (run row19941Orientation.signs 32 0x609490649062605264b192b160b1b6a1b671a67161b0b680b94021306520321071ba9076b265a1b461b460b486949184908481b380b321535062b6526052653253b160b150b140b1b671b251b731b031)) = box19941_25_gram116_run0 := by decide +kernel

private def box19941_25_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram116_run0.bind (run row19941Orientation.signs 8 0x609490649062605264b192b160b1b6a1))).map Grid.toRows)
private def box19941_25_gram116_run32 : Option (Grid 12) := box19941_25_gram116_run32Rows.map Grid.ofRows
private theorem box19941_25_gram116_run32_eq : (box19941_25_gram116_run0.bind (run row19941Orientation.signs 8 0x609490649062605264b192b160b1b6a1)) = box19941_25_gram116_run32 := by decide +kernel

private theorem box19941_25_gram116_run : box19941_25_gram115_left.bind (run row19941Orientation.signs 40 0x609490649062605264b192b160b1b6a1b671a67161b0b680b94021306520321071ba9076b265a1b461b460b486949184908481b380b321535062b6526052653253b160b150b140b1b671b251b731b031) = box19941_25_gram116_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x609490649062605264b192b160b1b6a1b671a67161b0b680b94021306520321071ba9076b265a1b461b460b486949184908481b380b321535062b6526052653253b160b150b140b1b671b251b731b031 box19941_25_gram116_run0_eq (box19941_25_gram116_run32_eq)

def box19941_25_gram116 : Tree 12 := .close 40 0x609490649062605264b192b160b1b6a1b671a67161b0b680b94021306520321071ba9076b265a1b461b460b486949184908481b380b321535062b6526052653253b160b150b140b1b671b251b731b031
private theorem box19941_25_gram116_checked : box19941_25_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram115_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram116_run (by decide +kernel)

private def box19941_25_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram115_right.bind (run row19941Orientation.signs 32 0x9084906292b184b08490b98060b4918480739062605292b150b140b1b671b251703184b0b94021306120321071ba9076b26560b49184908487b381b3b0732153605253b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_25_gram117_run0 : Option (Grid 12) := box19941_25_gram117_run0Rows.map Grid.ofRows
private theorem box19941_25_gram117_run0_eq : (box19941_25_gram115_right.bind (run row19941Orientation.signs 32 0x9084906292b184b08490b98060b4918480739062605292b150b140b1b671b251703184b0b94021306120321071ba9076b26560b49184908487b381b3b0732153605253b150b140b1b671b731b031)) = box19941_25_gram117_run0 := by decide +kernel

private def box19941_25_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram117_run0.bind (run row19941Orientation.signs 7 0x9084906292b184b08490b98060b4))).map Grid.toRows)
private def box19941_25_gram117_run32 : Option (Grid 12) := box19941_25_gram117_run32Rows.map Grid.ofRows
private theorem box19941_25_gram117_run32_eq : (box19941_25_gram117_run0.bind (run row19941Orientation.signs 7 0x9084906292b184b08490b98060b4)) = box19941_25_gram117_run32 := by decide +kernel

private theorem box19941_25_gram117_run : box19941_25_gram115_right.bind (run row19941Orientation.signs 39 0x9084906292b184b08490b98060b4918480739062605292b150b140b1b671b251703184b0b94021306120321071ba9076b26560b49184908487b381b3b0732153605253b150b140b1b671b731b031) = box19941_25_gram117_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x9084906292b184b08490b98060b4918480739062605292b150b140b1b671b251703184b0b94021306120321071ba9076b26560b49184908487b381b3b0732153605253b150b140b1b671b731b031 box19941_25_gram117_run0_eq (box19941_25_gram117_run32_eq)

def box19941_25_gram117 : Tree 12 := .close 39 0x9084906292b184b08490b98060b4918480739062605292b150b140b1b671b251703184b0b94021306120321071ba9076b26560b49184908487b381b3b0732153605253b150b140b1b671b731b031
private theorem box19941_25_gram117_checked : box19941_25_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram115_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram117_run (by decide +kernel)

def box19941_25_gram115 : Tree 12 := .split 27 0x6152653297819041637061b460b4918484b064b081738073605250b140b1b6717031612071ba60b487b381b3b07340b1b671b731b031 1 11 (55487416472571) box19941_25_gram116 box19941_25_gram117
private theorem box19941_25_gram115_checked : box19941_25_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram114_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram115_run box19941_25_gram115_left_eq box19941_25_gram115_right_eq box19941_25_gram116_checked box19941_25_gram117_checked

private def box19941_25_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram114_right.bind (run row19941Orientation.signs 32 0x409390626052653240b1b05163509340324093b8429660b4b05492439043906250626052653264b1b6a16351923161b0b680b9402130321093b8907642b5b26561b460b486949764425321536052653264b1b6a1635161b0b680b94021303210907661b460b486949084976421536052653264b1b6a1b67163515341904161b02130321061b4918484b321536052653243b1b671635184b064b043b081b061b0531081b380b3605250b140b1b031))).map Grid.toRows)
private def box19941_25_gram118_run0 : Option (Grid 12) := box19941_25_gram118_run0Rows.map Grid.ofRows
private theorem box19941_25_gram118_run0_eq : (box19941_25_gram114_right.bind (run row19941Orientation.signs 32 0x409390626052653240b1b05163509340324093b8429660b4b05492439043906250626052653264b1b6a16351923161b0b680b9402130321093b8907642b5b26561b460b486949764425321536052653264b1b6a1635161b0b680b94021303210907661b460b486949084976421536052653264b1b6a1b67163515341904161b02130321061b4918484b321536052653243b1b671635184b064b043b081b061b0531081b380b3605250b140b1b031)) = box19941_25_gram118_run0 := by decide +kernel

private def box19941_25_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram118_run0.bind (run row19941Orientation.signs 32 0x409390626052653240b1b05163509340324093b8429660b4b05492439043906250626052653264b1b6a16351923161b0b680b9402130321093b8907642b5b26561b460b486949764425321536052653264b1b6a1635161b0b680b94021303210907661b460b48694908497642153))).map Grid.toRows)
private def box19941_25_gram118_run32 : Option (Grid 12) := box19941_25_gram118_run32Rows.map Grid.ofRows
private theorem box19941_25_gram118_run32_eq : (box19941_25_gram118_run0.bind (run row19941Orientation.signs 32 0x409390626052653240b1b05163509340324093b8429660b4b05492439043906250626052653264b1b6a16351923161b0b680b9402130321093b8907642b5b26561b460b486949764425321536052653264b1b6a1635161b0b680b94021303210907661b460b48694908497642153)) = box19941_25_gram118_run32 := by decide +kernel

private def box19941_25_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram118_run32.bind (run row19941Orientation.signs 23 0x409390626052653240b1b05163509340324093b8429660b4b05492439043906250626052653264b1b6a163519231))).map Grid.toRows)
private def box19941_25_gram118_run64 : Option (Grid 12) := box19941_25_gram118_run64Rows.map Grid.ofRows
private theorem box19941_25_gram118_run64_eq : (box19941_25_gram118_run32.bind (run row19941Orientation.signs 23 0x409390626052653240b1b05163509340324093b8429660b4b05492439043906250626052653264b1b6a163519231)) = box19941_25_gram118_run64 := by decide +kernel

private theorem box19941_25_gram118_run : box19941_25_gram114_right.bind (run row19941Orientation.signs 87 0x409390626052653240b1b05163509340324093b8429660b4b05492439043906250626052653264b1b6a16351923161b0b680b9402130321093b8907642b5b26561b460b486949764425321536052653264b1b6a1635161b0b680b94021303210907661b460b486949084976421536052653264b1b6a1b67163515341904161b02130321061b4918484b321536052653243b1b671635184b064b043b081b061b0531081b380b3605250b140b1b031) = box19941_25_gram118_run64 :=
  run_from_eq row19941Orientation.signs 32 55 0x409390626052653240b1b05163509340324093b8429660b4b05492439043906250626052653264b1b6a16351923161b0b680b9402130321093b8907642b5b26561b460b486949764425321536052653264b1b6a1635161b0b680b94021303210907661b460b486949084976421536052653264b1b6a1b67163515341904161b02130321061b4918484b321536052653243b1b671635184b064b043b081b061b0531081b380b3605250b140b1b031 box19941_25_gram118_run0_eq (run_from_eq row19941Orientation.signs 32 23 0x409390626052653240b1b05163509340324093b8429660b4b05492439043906250626052653264b1b6a16351923161b0b680b9402130321093b8907642b5b26561b460b486949764425321536052653264b1b6a1635161b0b680b94021303210907661b460b48694908497642153 box19941_25_gram118_run32_eq (box19941_25_gram118_run64_eq))

def box19941_25_gram118 : Tree 12 := .close 87 0x409390626052653240b1b05163509340324093b8429660b4b05492439043906250626052653264b1b6a16351923161b0b680b9402130321093b8907642b5b26561b460b486949764425321536052653264b1b6a1635161b0b680b94021303210907661b460b486949084976421536052653264b1b6a1b67163515341904161b02130321061b4918484b321536052653243b1b671635184b064b043b081b061b0531081b380b3605250b140b1b031
private theorem box19941_25_gram118_checked : box19941_25_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram114_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram118_run (by decide +kernel)

def box19941_25_gram114 : Tree 12 := .split 7 0xb671612074b1a67171baa1b454b1 3 11 (-134874226412756) box19941_25_gram115 box19941_25_gram118
private theorem box19941_25_gram114_checked : box19941_25_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram113_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram114_run box19941_25_gram114_left_eq box19941_25_gram114_right_eq box19941_25_gram115_checked box19941_25_gram118_checked

private def box19941_25_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram113_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174ba71baa1b4))).map Grid.toRows)
private def box19941_25_gram119_run0 : Option (Grid 12) := box19941_25_gram119_run0Rows.map Grid.ofRows
private theorem box19941_25_gram119_run0_eq : (box19941_25_gram113_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174ba71baa1b4)) = box19941_25_gram119_run0 := by decide +kernel

private theorem box19941_25_gram119_run : box19941_25_gram113_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174ba71baa1b4) = box19941_25_gram119_run0 :=
  box19941_25_gram119_run0_eq

def box19941_25_gram119 : Tree 12 := .close 7 0xb7a474b1b7a1b74174ba71baa1b4
private theorem box19941_25_gram119_checked : box19941_25_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram113_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram119_run (by decide +kernel)

def box19941_25_gram113 : Tree 12 := .split 17 0x605250b1b0736532657170316320612074ba71baa1b4b652605250b1b251b731b031 4 11 (61157902896870) box19941_25_gram114 box19941_25_gram119
private theorem box19941_25_gram113_checked : box19941_25_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram112_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram113_run box19941_25_gram113_left_eq box19941_25_gram113_right_eq box19941_25_gram114_checked box19941_25_gram119_checked

private def box19941_25_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram112_right.bind (run row19941Orientation.signs 13 0x605250b140b187b381b3b07365b2b65270b1b671b251b731b031))).map Grid.toRows)
private def box19941_25_gram120_run0 : Option (Grid 12) := box19941_25_gram120_run0Rows.map Grid.ofRows
private theorem box19941_25_gram120_run0_eq : (box19941_25_gram112_right.bind (run row19941Orientation.signs 13 0x605250b140b187b381b3b07365b2b65270b1b671b251b731b031)) = box19941_25_gram120_run0 := by decide +kernel

private theorem box19941_25_gram120_run : box19941_25_gram112_right.bind (run row19941Orientation.signs 13 0x605250b140b187b381b3b07365b2b65270b1b671b251b731b031) = box19941_25_gram120_run0 :=
  box19941_25_gram120_run0_eq

private def box19941_25_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram120_run0 0 0 4 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram120_left : Option (Grid 12) := box19941_25_gram120_leftRows.map Grid.ofRows
private theorem box19941_25_gram120_left_eq : splitChild? row19941Orientation.signs box19941_25_gram120_run0 0 0 4 11 (61157902896870) false = box19941_25_gram120_left := by decide +kernel

private def box19941_25_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram120_run0 0 0 4 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram120_right : Option (Grid 12) := box19941_25_gram120_rightRows.map Grid.ofRows
private theorem box19941_25_gram120_right_eq : splitChild? row19941Orientation.signs box19941_25_gram120_run0 0 0 4 11 (61157902896870) true = box19941_25_gram120_right := by decide +kernel

private def box19941_25_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram120_left.bind (run row19941Orientation.signs 24 0xb6a7a6b1b6716120b6a760b4a6b164b1904161b49184b67184b0612060b48073b6717031612071baa1b443b140b164b0))).map Grid.toRows)
private def box19941_25_gram121_run0 : Option (Grid 12) := box19941_25_gram121_run0Rows.map Grid.ofRows
private theorem box19941_25_gram121_run0_eq : (box19941_25_gram120_left.bind (run row19941Orientation.signs 24 0xb6a7a6b1b6716120b6a760b4a6b164b1904161b49184b67184b0612060b48073b6717031612071baa1b443b140b164b0)) = box19941_25_gram121_run0 := by decide +kernel

private theorem box19941_25_gram121_run : box19941_25_gram120_left.bind (run row19941Orientation.signs 24 0xb6a7a6b1b6716120b6a760b4a6b164b1904161b49184b67184b0612060b48073b6717031612071baa1b443b140b164b0) = box19941_25_gram121_run0 :=
  box19941_25_gram121_run0_eq

private def box19941_25_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram121_run0 0 0 1 11 (66828389321169) false).map Grid.toRows)
private def box19941_25_gram121_left : Option (Grid 12) := box19941_25_gram121_leftRows.map Grid.ofRows
private theorem box19941_25_gram121_left_eq : splitChild? row19941Orientation.signs box19941_25_gram121_run0 0 0 1 11 (66828389321169) false = box19941_25_gram121_left := by decide +kernel

private def box19941_25_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram121_run0 0 0 1 11 (66828389321169) true).map Grid.toRows)
private def box19941_25_gram121_right : Option (Grid 12) := box19941_25_gram121_rightRows.map Grid.ofRows
private theorem box19941_25_gram121_right_eq : splitChild? row19941Orientation.signs box19941_25_gram121_run0 0 0 1 11 (66828389321169) true = box19941_25_gram121_right := by decide +kernel

private def box19941_25_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram121_left.bind (run row19941Orientation.signs 32 0x81308094906292b1b251b980b94021303210b26560b49062653292b1b6716370b9402130612032109076b26560b491849084807321536052653250b140b19781b671b2519041703184b063706120321071baa1b460b487b3b073215353b140b1b671b731b031))).map Grid.toRows)
private def box19941_25_gram122_run0 : Option (Grid 12) := box19941_25_gram122_run0Rows.map Grid.ofRows
private theorem box19941_25_gram122_run0_eq : (box19941_25_gram121_left.bind (run row19941Orientation.signs 32 0x81308094906292b1b251b980b94021303210b26560b49062653292b1b6716370b9402130612032109076b26560b491849084807321536052653250b140b19781b671b2519041703184b063706120321071baa1b460b487b3b073215353b140b1b671b731b031)) = box19941_25_gram122_run0 := by decide +kernel

private def box19941_25_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram122_run0.bind (run row19941Orientation.signs 19 0x81308094906292b1b251b980b94021303210b26560b49062653292b1b6716370b94021306120))).map Grid.toRows)
private def box19941_25_gram122_run32 : Option (Grid 12) := box19941_25_gram122_run32Rows.map Grid.ofRows
private theorem box19941_25_gram122_run32_eq : (box19941_25_gram122_run0.bind (run row19941Orientation.signs 19 0x81308094906292b1b251b980b94021303210b26560b49062653292b1b6716370b94021306120)) = box19941_25_gram122_run32 := by decide +kernel

private theorem box19941_25_gram122_run : box19941_25_gram121_left.bind (run row19941Orientation.signs 51 0x81308094906292b1b251b980b94021303210b26560b49062653292b1b6716370b9402130612032109076b26560b491849084807321536052653250b140b19781b671b2519041703184b063706120321071baa1b460b487b3b073215353b140b1b671b731b031) = box19941_25_gram122_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x81308094906292b1b251b980b94021303210b26560b49062653292b1b6716370b9402130612032109076b26560b491849084807321536052653250b140b19781b671b2519041703184b063706120321071baa1b460b487b3b073215353b140b1b671b731b031 box19941_25_gram122_run0_eq (box19941_25_gram122_run32_eq)

def box19941_25_gram122 : Tree 12 := .close 51 0x81308094906292b1b251b980b94021303210b26560b49062653292b1b6716370b9402130612032109076b26560b491849084807321536052653250b140b19781b671b2519041703184b063706120321071baa1b460b487b3b073215353b140b1b671b731b031
private theorem box19941_25_gram122_checked : box19941_25_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram121_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram122_run (by decide +kernel)

private def box19941_25_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram121_right.bind (run row19941Orientation.signs 32 0x908480739062605292b150b140b1b25184b08490b980b94021303210b26560b49184908487b3b073807321539062605264b192b150b140b1b671b251b341703184b0b94021306120321071bab6a79076b265a1b461b460b4918487b381b3b073215360526532a6b164b163b153b143b150b140b1b671b341b731b031))).map Grid.toRows)
private def box19941_25_gram123_run0 : Option (Grid 12) := box19941_25_gram123_run0Rows.map Grid.ofRows
private theorem box19941_25_gram123_run0_eq : (box19941_25_gram121_right.bind (run row19941Orientation.signs 32 0x908480739062605292b150b140b1b25184b08490b980b94021303210b26560b49184908487b3b073807321539062605264b192b150b140b1b671b251b341703184b0b94021306120321071bab6a79076b265a1b461b460b4918487b381b3b073215360526532a6b164b163b153b143b150b140b1b671b341b731b031)) = box19941_25_gram123_run0 := by decide +kernel

private def box19941_25_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram123_run0.bind (run row19941Orientation.signs 30 0x908480739062605292b150b140b1b25184b08490b980b94021303210b26560b49184908487b3b073807321539062605264b192b150b140b1b671b251))).map Grid.toRows)
private def box19941_25_gram123_run32 : Option (Grid 12) := box19941_25_gram123_run32Rows.map Grid.ofRows
private theorem box19941_25_gram123_run32_eq : (box19941_25_gram123_run0.bind (run row19941Orientation.signs 30 0x908480739062605292b150b140b1b25184b08490b980b94021303210b26560b49184908487b3b073807321539062605264b192b150b140b1b671b251)) = box19941_25_gram123_run32 := by decide +kernel

private theorem box19941_25_gram123_run : box19941_25_gram121_right.bind (run row19941Orientation.signs 62 0x908480739062605292b150b140b1b25184b08490b980b94021303210b26560b49184908487b3b073807321539062605264b192b150b140b1b671b251b341703184b0b94021306120321071bab6a79076b265a1b461b460b4918487b381b3b073215360526532a6b164b163b153b143b150b140b1b671b341b731b031) = box19941_25_gram123_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x908480739062605292b150b140b1b25184b08490b980b94021303210b26560b49184908487b3b073807321539062605264b192b150b140b1b671b251b341703184b0b94021306120321071bab6a79076b265a1b461b460b4918487b381b3b073215360526532a6b164b163b153b143b150b140b1b671b341b731b031 box19941_25_gram123_run0_eq (box19941_25_gram123_run32_eq)

def box19941_25_gram123 : Tree 12 := .close 62 0x908480739062605292b150b140b1b25184b08490b980b94021303210b26560b49184908487b3b073807321539062605264b192b150b140b1b671b251b341703184b0b94021306120321071bab6a79076b265a1b461b460b4918487b381b3b073215360526532a6b164b163b153b143b150b140b1b671b341b731b031
private theorem box19941_25_gram123_checked : box19941_25_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram121_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram123_run (by decide +kernel)

def box19941_25_gram121 : Tree 12 := .split 24 0xb6a7a6b1b6716120b6a760b4a6b164b1904161b49184b67184b0612060b48073b6717031612071baa1b443b140b164b0 1 11 (66828389321169) box19941_25_gram122 box19941_25_gram123
private theorem box19941_25_gram121_checked : box19941_25_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram120_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram121_run box19941_25_gram121_left_eq box19941_25_gram121_right_eq box19941_25_gram122_checked box19941_25_gram123_checked

private def box19941_25_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram120_right.bind (run row19941Orientation.signs 4 0xba71b7a171baa1b4))).map Grid.toRows)
private def box19941_25_gram124_run0 : Option (Grid 12) := box19941_25_gram124_run0Rows.map Grid.ofRows
private theorem box19941_25_gram124_run0_eq : (box19941_25_gram120_right.bind (run row19941Orientation.signs 4 0xba71b7a171baa1b4)) = box19941_25_gram124_run0 := by decide +kernel

private theorem box19941_25_gram124_run : box19941_25_gram120_right.bind (run row19941Orientation.signs 4 0xba71b7a171baa1b4) = box19941_25_gram124_run0 :=
  box19941_25_gram124_run0_eq

def box19941_25_gram124 : Tree 12 := .close 4 0xba71b7a171baa1b4
private theorem box19941_25_gram124_checked : box19941_25_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram120_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram124_run (by decide +kernel)

def box19941_25_gram120 : Tree 12 := .split 13 0x605250b140b187b381b3b07365b2b65270b1b671b251b731b031 4 11 (61157902896870) box19941_25_gram121 box19941_25_gram124
private theorem box19941_25_gram120_checked : box19941_25_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram112_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram120_run box19941_25_gram120_left_eq box19941_25_gram120_right_eq box19941_25_gram121_checked box19941_25_gram124_checked

def box19941_25_gram112 : Tree 12 := .split 5 0x8173b073708187b381b3 1 11 (61157902896870) box19941_25_gram113 box19941_25_gram120
private theorem box19941_25_gram112_checked : box19941_25_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram111_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram112_run box19941_25_gram112_left_eq box19941_25_gram112_right_eq box19941_25_gram113_checked box19941_25_gram120_checked

private def box19941_25_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram111_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_25_gram125_run0 : Option (Grid 12) := box19941_25_gram125_run0Rows.map Grid.ofRows
private theorem box19941_25_gram125_run0_eq : (box19941_25_gram111_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_25_gram125_run0 := by decide +kernel

private theorem box19941_25_gram125_run : box19941_25_gram111_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_25_gram125_run0 :=
  box19941_25_gram125_run0_eq

private def box19941_25_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram125_run0 0 0 1 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram125_left : Option (Grid 12) := box19941_25_gram125_leftRows.map Grid.ofRows
private theorem box19941_25_gram125_left_eq : splitChild? row19941Orientation.signs box19941_25_gram125_run0 0 0 1 11 (61157902896870) false = box19941_25_gram125_left := by decide +kernel

private def box19941_25_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram125_run0 0 0 1 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram125_right : Option (Grid 12) := box19941_25_gram125_rightRows.map Grid.ofRows
private theorem box19941_25_gram125_right_eq : splitChild? row19941Orientation.signs box19941_25_gram125_run0 0 0 1 11 (61157902896870) true = box19941_25_gram125_right := by decide +kernel

private def box19941_25_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram125_left.bind (run row19941Orientation.signs 32 0x63b0b6806350b640634060b48694b65260526532635164b061b0b680b2108694215360526532b6716351803164b061b081b36052653243b1b6716351435184b081b061b0531080b3b652605254b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_25_gram126_run0 : Option (Grid 12) := box19941_25_gram126_run0Rows.map Grid.ofRows
private theorem box19941_25_gram126_run0_eq : (box19941_25_gram125_left.bind (run row19941Orientation.signs 32 0x63b0b6806350b640634060b48694b65260526532635164b061b0b680b2108694215360526532b6716351803164b061b081b36052653243b1b6716351435184b081b061b0531080b3b652605254b150b140b1b671b251b051b731b031)) = box19941_25_gram126_run0 := by decide +kernel

private def box19941_25_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram126_run0.bind (run row19941Orientation.signs 14 0x63b0b6806350b640634060b48694b65260526532635164b061b0b680))).map Grid.toRows)
private def box19941_25_gram126_run32 : Option (Grid 12) := box19941_25_gram126_run32Rows.map Grid.ofRows
private theorem box19941_25_gram126_run32_eq : (box19941_25_gram126_run0.bind (run row19941Orientation.signs 14 0x63b0b6806350b640634060b48694b65260526532635164b061b0b680)) = box19941_25_gram126_run32 := by decide +kernel

private theorem box19941_25_gram126_run : box19941_25_gram125_left.bind (run row19941Orientation.signs 46 0x63b0b6806350b640634060b48694b65260526532635164b061b0b680b2108694215360526532b6716351803164b061b081b36052653243b1b6716351435184b081b061b0531080b3b652605254b150b140b1b671b251b051b731b031) = box19941_25_gram126_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x63b0b6806350b640634060b48694b65260526532635164b061b0b680b2108694215360526532b6716351803164b061b081b36052653243b1b6716351435184b081b061b0531080b3b652605254b150b140b1b671b251b051b731b031 box19941_25_gram126_run0_eq (box19941_25_gram126_run32_eq)

def box19941_25_gram126 : Tree 12 := .close 46 0x63b0b6806350b640634060b48694b65260526532635164b061b0b680b2108694215360526532b6716351803164b061b081b36052653243b1b6716351435184b081b061b0531080b3b652605254b150b140b1b671b251b051b731b031
private theorem box19941_25_gram126_checked : box19941_25_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram125_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram126_run (by decide +kernel)

private def box19941_25_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram125_right.bind (run row19941Orientation.signs 10 0x6571615370b1708171baa1b481b3b073b051b731))).map Grid.toRows)
private def box19941_25_gram127_run0 : Option (Grid 12) := box19941_25_gram127_run0Rows.map Grid.ofRows
private theorem box19941_25_gram127_run0_eq : (box19941_25_gram125_right.bind (run row19941Orientation.signs 10 0x6571615370b1708171baa1b481b3b073b051b731)) = box19941_25_gram127_run0 := by decide +kernel

private theorem box19941_25_gram127_run : box19941_25_gram125_right.bind (run row19941Orientation.signs 10 0x6571615370b1708171baa1b481b3b073b051b731) = box19941_25_gram127_run0 :=
  box19941_25_gram127_run0_eq

private def box19941_25_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram127_run0 0 0 4 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram127_left : Option (Grid 12) := box19941_25_gram127_leftRows.map Grid.ofRows
private theorem box19941_25_gram127_left_eq : splitChild? row19941Orientation.signs box19941_25_gram127_run0 0 0 4 11 (61157902896870) false = box19941_25_gram127_left := by decide +kernel

private def box19941_25_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram127_run0 0 0 4 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram127_right : Option (Grid 12) := box19941_25_gram127_rightRows.map Grid.ofRows
private theorem box19941_25_gram127_right_eq : splitChild? row19941Orientation.signs box19941_25_gram127_run0 0 0 4 11 (61157902896870) true = box19941_25_gram127_right := by decide +kernel

private def box19941_25_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram127_left.bind (run row19941Orientation.signs 9 0x615265326320605250b1b073703171baa1b4))).map Grid.toRows)
private def box19941_25_gram128_run0 : Option (Grid 12) := box19941_25_gram128_run0Rows.map Grid.ofRows
private theorem box19941_25_gram128_run0_eq : (box19941_25_gram127_left.bind (run row19941Orientation.signs 9 0x615265326320605250b1b073703171baa1b4)) = box19941_25_gram128_run0 := by decide +kernel

private theorem box19941_25_gram128_run : box19941_25_gram127_left.bind (run row19941Orientation.signs 9 0x615265326320605250b1b073703171baa1b4) = box19941_25_gram128_run0 :=
  box19941_25_gram128_run0_eq

private def box19941_25_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram128_run0 0 0 1 11 (66828389321169) false).map Grid.toRows)
private def box19941_25_gram128_left : Option (Grid 12) := box19941_25_gram128_leftRows.map Grid.ofRows
private theorem box19941_25_gram128_left_eq : splitChild? row19941Orientation.signs box19941_25_gram128_run0 0 0 1 11 (66828389321169) false = box19941_25_gram128_left := by decide +kernel

private def box19941_25_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram128_run0 0 0 1 11 (66828389321169) true).map Grid.toRows)
private def box19941_25_gram128_right : Option (Grid 12) := box19941_25_gram128_rightRows.map Grid.ofRows
private theorem box19941_25_gram128_right_eq : splitChild? row19941Orientation.signs box19941_25_gram128_run0 0 0 1 11 (66828389321169) true = box19941_25_gram128_right := by decide +kernel

private def box19941_25_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram128_left.bind (run row19941Orientation.signs 26 0xb860b640864060b48694b65260526532b671635184b064b061b0b24042b580b3b652605254b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_25_gram129_run0 : Option (Grid 12) := box19941_25_gram129_run0Rows.map Grid.ofRows
private theorem box19941_25_gram129_run0_eq : (box19941_25_gram128_left.bind (run row19941Orientation.signs 26 0xb860b640864060b48694b65260526532b671635184b064b061b0b24042b580b3b652605254b150b140b1b671b251b051b731b031)) = box19941_25_gram129_run0 := by decide +kernel

private theorem box19941_25_gram129_run : box19941_25_gram128_left.bind (run row19941Orientation.signs 26 0xb860b640864060b48694b65260526532b671635184b064b061b0b24042b580b3b652605254b150b140b1b671b251b051b731b031) = box19941_25_gram129_run0 :=
  box19941_25_gram129_run0_eq

def box19941_25_gram129 : Tree 12 := .close 26 0xb860b640864060b48694b65260526532b671635184b064b061b0b24042b580b3b652605254b150b140b1b671b251b051b731b031
private theorem box19941_25_gram129_checked : box19941_25_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram128_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram129_run (by decide +kernel)

private def box19941_25_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram128_right.bind (run row19941Orientation.signs 23 0x653264b1a63063206120a0b460b4a3b140b1b671a051612071baa5b4a1b4b073b652605254b150b1b251b051b731))).map Grid.toRows)
private def box19941_25_gram130_run0 : Option (Grid 12) := box19941_25_gram130_run0Rows.map Grid.ofRows
private theorem box19941_25_gram130_run0_eq : (box19941_25_gram128_right.bind (run row19941Orientation.signs 23 0x653264b1a63063206120a0b460b4a3b140b1b671a051612071baa5b4a1b4b073b652605254b150b1b251b051b731)) = box19941_25_gram130_run0 := by decide +kernel

private theorem box19941_25_gram130_run : box19941_25_gram128_right.bind (run row19941Orientation.signs 23 0x653264b1a63063206120a0b460b4a3b140b1b671a051612071baa5b4a1b4b073b652605254b150b1b251b051b731) = box19941_25_gram130_run0 :=
  box19941_25_gram130_run0_eq

private def box19941_25_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram130_run0 0 0 3 11 (-123533253564158) false).map Grid.toRows)
private def box19941_25_gram130_left : Option (Grid 12) := box19941_25_gram130_leftRows.map Grid.ofRows
private theorem box19941_25_gram130_left_eq : splitChild? row19941Orientation.signs box19941_25_gram130_run0 0 0 3 11 (-123533253564158) false = box19941_25_gram130_left := by decide +kernel

private def box19941_25_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram130_run0 0 0 3 11 (-123533253564158) true).map Grid.toRows)
private def box19941_25_gram130_right : Option (Grid 12) := box19941_25_gram130_rightRows.map Grid.ofRows
private theorem box19941_25_gram130_right_eq : splitChild? row19941Orientation.signs box19941_25_gram130_run0 0 0 3 11 (-123533253564158) true = box19941_25_gram130_right := by decide +kernel

private def box19941_25_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram130_left.bind (run row19941Orientation.signs 32 0x809490629271976172616180726061b460b48694918464b19781b67184b06180b6a761b460b48694918481738073605264b150b140b1b671703184b0a630612071bab6a761b460b487b381b380b3b073a3b1b671b731b031))).map Grid.toRows)
private def box19941_25_gram131_run0 : Option (Grid 12) := box19941_25_gram131_run0Rows.map Grid.ofRows
private theorem box19941_25_gram131_run0_eq : (box19941_25_gram130_left.bind (run row19941Orientation.signs 32 0x809490629271976172616180726061b460b48694918464b19781b67184b06180b6a761b460b48694918481738073605264b150b140b1b671703184b0a630612071bab6a761b460b487b381b380b3b073a3b1b671b731b031)) = box19941_25_gram131_run0 := by decide +kernel

private def box19941_25_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram131_run0.bind (run row19941Orientation.signs 12 0x809490629271976172616180726061b460b48694918464b1))).map Grid.toRows)
private def box19941_25_gram131_run32 : Option (Grid 12) := box19941_25_gram131_run32Rows.map Grid.ofRows
private theorem box19941_25_gram131_run32_eq : (box19941_25_gram131_run0.bind (run row19941Orientation.signs 12 0x809490629271976172616180726061b460b48694918464b1)) = box19941_25_gram131_run32 := by decide +kernel

private theorem box19941_25_gram131_run : box19941_25_gram130_left.bind (run row19941Orientation.signs 44 0x809490629271976172616180726061b460b48694918464b19781b67184b06180b6a761b460b48694918481738073605264b150b140b1b671703184b0a630612071bab6a761b460b487b381b380b3b073a3b1b671b731b031) = box19941_25_gram131_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x809490629271976172616180726061b460b48694918464b19781b67184b06180b6a761b460b48694918481738073605264b150b140b1b671703184b0a630612071bab6a761b460b487b381b380b3b073a3b1b671b731b031 box19941_25_gram131_run0_eq (box19941_25_gram131_run32_eq)

def box19941_25_gram131 : Tree 12 := .close 44 0x809490629271976172616180726061b460b48694918464b19781b67184b06180b6a761b460b48694918481738073605264b150b140b1b671703184b0a630612071bab6a761b460b487b381b380b3b073a3b1b671b731b031
private theorem box19941_25_gram131_checked : box19941_25_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram130_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram131_run (by decide +kernel)

private def box19941_25_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram130_right.bind (run row19941Orientation.signs 11 0x65326350654065206320531060b4605250b140b1b031))).map Grid.toRows)
private def box19941_25_gram132_run0 : Option (Grid 12) := box19941_25_gram132_run0Rows.map Grid.ofRows
private theorem box19941_25_gram132_run0_eq : (box19941_25_gram130_right.bind (run row19941Orientation.signs 11 0x65326350654065206320531060b4605250b140b1b031)) = box19941_25_gram132_run0 := by decide +kernel

private theorem box19941_25_gram132_run : box19941_25_gram130_right.bind (run row19941Orientation.signs 11 0x65326350654065206320531060b4605250b140b1b031) = box19941_25_gram132_run0 :=
  box19941_25_gram132_run0_eq

def box19941_25_gram132 : Tree 12 := .close 11 0x65326350654065206320531060b4605250b140b1b031
private theorem box19941_25_gram132_checked : box19941_25_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram130_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram132_run (by decide +kernel)

def box19941_25_gram130 : Tree 12 := .split 23 0x653264b1a63063206120a0b460b4a3b140b1b671a051612071baa5b4a1b4b073b652605254b150b1b251b051b731 3 11 (-123533253564158) box19941_25_gram131 box19941_25_gram132
private theorem box19941_25_gram130_checked : box19941_25_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram128_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram130_run box19941_25_gram130_left_eq box19941_25_gram130_right_eq box19941_25_gram131_checked box19941_25_gram132_checked

def box19941_25_gram128 : Tree 12 := .split 9 0x615265326320605250b1b073703171baa1b4 1 11 (66828389321169) box19941_25_gram129 box19941_25_gram130
private theorem box19941_25_gram128_checked : box19941_25_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram127_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram128_run box19941_25_gram128_left_eq box19941_25_gram128_right_eq box19941_25_gram129_checked box19941_25_gram130_checked

private def box19941_25_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram127_right.bind (run row19941Orientation.signs 15 0x61526532637061756052653250b16370b073703175ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_25_gram133_run0 : Option (Grid 12) := box19941_25_gram133_run0Rows.map Grid.ofRows
private theorem box19941_25_gram133_run0_eq : (box19941_25_gram127_right.bind (run row19941Orientation.signs 15 0x61526532637061756052653250b16370b073703175ba71baa5b4a1b454b1)) = box19941_25_gram133_run0 := by decide +kernel

private theorem box19941_25_gram133_run : box19941_25_gram127_right.bind (run row19941Orientation.signs 15 0x61526532637061756052653250b16370b073703175ba71baa5b4a1b454b1) = box19941_25_gram133_run0 :=
  box19941_25_gram133_run0_eq

private def box19941_25_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram133_run0 0 0 1 11 (66828389321169) false).map Grid.toRows)
private def box19941_25_gram133_left : Option (Grid 12) := box19941_25_gram133_leftRows.map Grid.ofRows
private theorem box19941_25_gram133_left_eq : splitChild? row19941Orientation.signs box19941_25_gram133_run0 0 0 1 11 (66828389321169) false = box19941_25_gram133_left := by decide +kernel

private def box19941_25_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram133_run0 0 0 1 11 (66828389321169) true).map Grid.toRows)
private def box19941_25_gram133_right : Option (Grid 12) := box19941_25_gram133_rightRows.map Grid.ofRows
private theorem box19941_25_gram133_right_eq : splitChild? row19941Orientation.signs box19941_25_gram133_run0 0 0 1 11 (66828389321169) true = box19941_25_gram133_right := by decide +kernel

private def box19941_25_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram133_left.bind (run row19941Orientation.signs 24 0xb064b0736052653264b1b7a1b6a1b671a671b73161b0637071baa1b460b4b652605250b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_25_gram134_run0 : Option (Grid 12) := box19941_25_gram134_run0Rows.map Grid.ofRows
private theorem box19941_25_gram134_run0_eq : (box19941_25_gram133_left.bind (run row19941Orientation.signs 24 0xb064b0736052653264b1b7a1b6a1b671a671b73161b0637071baa1b460b4b652605250b140b1b671b251b051b731b031)) = box19941_25_gram134_run0 := by decide +kernel

private theorem box19941_25_gram134_run : box19941_25_gram133_left.bind (run row19941Orientation.signs 24 0xb064b0736052653264b1b7a1b6a1b671a671b73161b0637071baa1b460b4b652605250b140b1b671b251b051b731b031) = box19941_25_gram134_run0 :=
  box19941_25_gram134_run0_eq

def box19941_25_gram134 : Tree 12 := .close 24 0xb064b0736052653264b1b7a1b6a1b671a671b73161b0637071baa1b460b4b652605250b140b1b671b251b051b731b031
private theorem box19941_25_gram134_checked : box19941_25_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram133_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram134_run (by decide +kernel)

private def box19941_25_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram133_right.bind (run row19941Orientation.signs 32 0x76b1b7a1b6a1a671b741617074ba71ba61b460b4b6546052653264b1b6a1b6716371b7416370617074ba61b460b4a6536152653274b150b140b1b671b741703164b06370612074ba71baa1b460b4b073b652605254b1a3b150b140b1b671b251b731))).map Grid.toRows)
private def box19941_25_gram135_run0 : Option (Grid 12) := box19941_25_gram135_run0Rows.map Grid.ofRows
private theorem box19941_25_gram135_run0_eq : (box19941_25_gram133_right.bind (run row19941Orientation.signs 32 0x76b1b7a1b6a1a671b741617074ba71ba61b460b4b6546052653264b1b6a1b6716371b7416370617074ba61b460b4a6536152653274b150b140b1b671b741703164b06370612074ba71baa1b460b4b073b652605254b1a3b150b140b1b671b251b731)) = box19941_25_gram135_run0 := by decide +kernel

private def box19941_25_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram135_run0.bind (run row19941Orientation.signs 17 0x76b1b7a1b6a1a671b741617074ba71ba61b460b4b6546052653264b1b6a1b6716371))).map Grid.toRows)
private def box19941_25_gram135_run32 : Option (Grid 12) := box19941_25_gram135_run32Rows.map Grid.ofRows
private theorem box19941_25_gram135_run32_eq : (box19941_25_gram135_run0.bind (run row19941Orientation.signs 17 0x76b1b7a1b6a1a671b741617074ba71ba61b460b4b6546052653264b1b6a1b6716371)) = box19941_25_gram135_run32 := by decide +kernel

private theorem box19941_25_gram135_run : box19941_25_gram133_right.bind (run row19941Orientation.signs 49 0x76b1b7a1b6a1a671b741617074ba71ba61b460b4b6546052653264b1b6a1b6716371b7416370617074ba61b460b4a6536152653274b150b140b1b671b741703164b06370612074ba71baa1b460b4b073b652605254b1a3b150b140b1b671b251b731) = box19941_25_gram135_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x76b1b7a1b6a1a671b741617074ba71ba61b460b4b6546052653264b1b6a1b6716371b7416370617074ba61b460b4a6536152653274b150b140b1b671b741703164b06370612074ba71baa1b460b4b073b652605254b1a3b150b140b1b671b251b731 box19941_25_gram135_run0_eq (box19941_25_gram135_run32_eq)

def box19941_25_gram135 : Tree 12 := .close 49 0x76b1b7a1b6a1a671b741617074ba71ba61b460b4b6546052653264b1b6a1b6716371b7416370617074ba61b460b4a6536152653274b150b140b1b671b741703164b06370612074ba71baa1b460b4b073b652605254b1a3b150b140b1b671b251b731
private theorem box19941_25_gram135_checked : box19941_25_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram133_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram135_run (by decide +kernel)

def box19941_25_gram133 : Tree 12 := .split 15 0x61526532637061756052653250b16370b073703175ba71baa5b4a1b454b1 1 11 (66828389321169) box19941_25_gram134 box19941_25_gram135
private theorem box19941_25_gram133_checked : box19941_25_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram127_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram133_run box19941_25_gram133_left_eq box19941_25_gram133_right_eq box19941_25_gram134_checked box19941_25_gram135_checked

def box19941_25_gram127 : Tree 12 := .split 10 0x6571615370b1708171baa1b481b3b073b051b731 4 11 (61157902896870) box19941_25_gram128 box19941_25_gram133
private theorem box19941_25_gram127_checked : box19941_25_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram125_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram127_run box19941_25_gram127_left_eq box19941_25_gram127_right_eq box19941_25_gram128_checked box19941_25_gram133_checked

def box19941_25_gram125 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (61157902896870) box19941_25_gram126 box19941_25_gram127
private theorem box19941_25_gram125_checked : box19941_25_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram111_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram125_run box19941_25_gram125_left_eq box19941_25_gram125_right_eq box19941_25_gram126_checked box19941_25_gram127_checked

def box19941_25_gram111 : Tree 12 := .split 0 0x0 3 11 (-129203739988457) box19941_25_gram112 box19941_25_gram125
theorem box19941_25_gram111_checked : box19941_25_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram73_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram111_run box19941_25_gram111_left_eq box19941_25_gram111_right_eq box19941_25_gram112_checked box19941_25_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
