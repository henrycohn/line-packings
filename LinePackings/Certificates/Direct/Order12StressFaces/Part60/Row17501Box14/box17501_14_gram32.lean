module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Box14.Bounds

/-! # Gram checks for row 17501 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17501_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram0_right.bind (run row17501Orientation.signs 1 0x5396))).map Grid.toRows)
private def box17501_14_gram32_run0 : Option (Grid 12) := box17501_14_gram32_run0Rows.map Grid.ofRows
private theorem box17501_14_gram32_run0_eq : (box17501_14_gram0_right.bind (run row17501Orientation.signs 1 0x5396)) = box17501_14_gram32_run0 := by decide +kernel

private theorem box17501_14_gram32_run : box17501_14_gram0_right.bind (run row17501Orientation.signs 1 0x5396) = box17501_14_gram32_run0 :=
  box17501_14_gram32_run0_eq

private def box17501_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram32_run0 0 0 2 3 (86754691486641) false).map Grid.toRows)
private def box17501_14_gram32_left : Option (Grid 12) := box17501_14_gram32_leftRows.map Grid.ofRows
private theorem box17501_14_gram32_left_eq : splitChild? row17501Orientation.signs box17501_14_gram32_run0 0 0 2 3 (86754691486641) false = box17501_14_gram32_left := by decide +kernel

private def box17501_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram32_run0 0 0 2 3 (86754691486641) true).map Grid.toRows)
private def box17501_14_gram32_right : Option (Grid 12) := box17501_14_gram32_rightRows.map Grid.ofRows
private theorem box17501_14_gram32_right_eq : splitChild? row17501Orientation.signs box17501_14_gram32_run0 0 0 2 3 (86754691486641) true = box17501_14_gram32_right := by decide +kernel

private def box17501_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram32_left.bind (run row17501Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17501_14_gram33_run0 : Option (Grid 12) := box17501_14_gram33_run0Rows.map Grid.ofRows
private theorem box17501_14_gram33_run0_eq : (box17501_14_gram32_left.bind (run row17501Orientation.signs 1 0x2130)) = box17501_14_gram33_run0 := by decide +kernel

private theorem box17501_14_gram33_run : box17501_14_gram32_left.bind (run row17501Orientation.signs 1 0x2130) = box17501_14_gram33_run0 :=
  box17501_14_gram33_run0_eq

private def box17501_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram33_run0 0 0 3 6 (-73916127129659) false).map Grid.toRows)
private def box17501_14_gram33_left : Option (Grid 12) := box17501_14_gram33_leftRows.map Grid.ofRows
private theorem box17501_14_gram33_left_eq : splitChild? row17501Orientation.signs box17501_14_gram33_run0 0 0 3 6 (-73916127129659) false = box17501_14_gram33_left := by decide +kernel

private def box17501_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram33_run0 0 0 3 6 (-73916127129659) true).map Grid.toRows)
private def box17501_14_gram33_right : Option (Grid 12) := box17501_14_gram33_rightRows.map Grid.ofRows
private theorem box17501_14_gram33_right_eq : splitChild? row17501Orientation.signs box17501_14_gram33_run0 0 0 3 6 (-73916127129659) true = box17501_14_gram33_right := by decide +kernel

private theorem box17501_14_gram34_run : box17501_14_gram33_left.bind (run row17501Orientation.signs 0 0x0) = box17501_14_gram33_left :=
  run_from_zero row17501Orientation.signs 0 box17501_14_gram33_left

private def box17501_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram33_left 0 0 2 3 (57766526872675) false).map Grid.toRows)
private def box17501_14_gram34_left : Option (Grid 12) := box17501_14_gram34_leftRows.map Grid.ofRows
private theorem box17501_14_gram34_left_eq : splitChild? row17501Orientation.signs box17501_14_gram33_left 0 0 2 3 (57766526872675) false = box17501_14_gram34_left := by decide +kernel

private def box17501_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram33_left 0 0 2 3 (57766526872675) true).map Grid.toRows)
private def box17501_14_gram34_right : Option (Grid 12) := box17501_14_gram34_rightRows.map Grid.ofRows
private theorem box17501_14_gram34_right_eq : splitChild? row17501Orientation.signs box17501_14_gram33_left 0 0 2 3 (57766526872675) true = box17501_14_gram34_right := by decide +kernel

private def box17501_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram34_left.bind (run row17501Orientation.signs 2 0x21305320))).map Grid.toRows)
private def box17501_14_gram35_run0 : Option (Grid 12) := box17501_14_gram35_run0Rows.map Grid.ofRows
private theorem box17501_14_gram35_run0_eq : (box17501_14_gram34_left.bind (run row17501Orientation.signs 2 0x21305320)) = box17501_14_gram35_run0 := by decide +kernel

private theorem box17501_14_gram35_run : box17501_14_gram34_left.bind (run row17501Orientation.signs 2 0x21305320) = box17501_14_gram35_run0 :=
  box17501_14_gram35_run0_eq

private def box17501_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram35_run0 0 0 3 6 (-96485009565134) false).map Grid.toRows)
private def box17501_14_gram35_left : Option (Grid 12) := box17501_14_gram35_leftRows.map Grid.ofRows
private theorem box17501_14_gram35_left_eq : splitChild? row17501Orientation.signs box17501_14_gram35_run0 0 0 3 6 (-96485009565134) false = box17501_14_gram35_left := by decide +kernel

private def box17501_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram35_run0 0 0 3 6 (-96485009565134) true).map Grid.toRows)
private def box17501_14_gram35_right : Option (Grid 12) := box17501_14_gram35_rightRows.map Grid.ofRows
private theorem box17501_14_gram35_right_eq : splitChild? row17501Orientation.signs box17501_14_gram35_run0 0 0 3 6 (-96485009565134) true = box17501_14_gram35_right := by decide +kernel

private def box17501_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram35_left.bind (run row17501Orientation.signs 3 0x619391808032))).map Grid.toRows)
private def box17501_14_gram36_run0 : Option (Grid 12) := box17501_14_gram36_run0Rows.map Grid.ofRows
private theorem box17501_14_gram36_run0_eq : (box17501_14_gram35_left.bind (run row17501Orientation.signs 3 0x619391808032)) = box17501_14_gram36_run0 := by decide +kernel

private theorem box17501_14_gram36_run : box17501_14_gram35_left.bind (run row17501Orientation.signs 3 0x619391808032) = box17501_14_gram36_run0 :=
  box17501_14_gram36_run0_eq

private def box17501_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram36_run0 0 0 2 3 (43272444565692) false).map Grid.toRows)
private def box17501_14_gram36_left : Option (Grid 12) := box17501_14_gram36_leftRows.map Grid.ofRows
private theorem box17501_14_gram36_left_eq : splitChild? row17501Orientation.signs box17501_14_gram36_run0 0 0 2 3 (43272444565692) false = box17501_14_gram36_left := by decide +kernel

private def box17501_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_14_gram36_run0 0 0 2 3 (43272444565692) true).map Grid.toRows)
private def box17501_14_gram36_right : Option (Grid 12) := box17501_14_gram36_rightRows.map Grid.ofRows
private theorem box17501_14_gram36_right_eq : splitChild? row17501Orientation.signs box17501_14_gram36_run0 0 0 2 3 (43272444565692) true = box17501_14_gram36_right := by decide +kernel

private def box17501_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram36_left.bind (run row17501Orientation.signs 32 0x106360525042406161306452605250424061603161304265615464526052634260425042643240314265436264524265645242656452643251324265645251426432432142535362432121305320))).map Grid.toRows)
private def box17501_14_gram37_run0 : Option (Grid 12) := box17501_14_gram37_run0Rows.map Grid.ofRows
private theorem box17501_14_gram37_run0_eq : (box17501_14_gram36_left.bind (run row17501Orientation.signs 32 0x106360525042406161306452605250424061603161304265615464526052634260425042643240314265436264524265645242656452643251324265645251426432432142535362432121305320)) = box17501_14_gram37_run0 := by decide +kernel

private def box17501_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram37_run0.bind (run row17501Orientation.signs 7 0x1063605250424061613064526052))).map Grid.toRows)
private def box17501_14_gram37_run32 : Option (Grid 12) := box17501_14_gram37_run32Rows.map Grid.ofRows
private theorem box17501_14_gram37_run32_eq : (box17501_14_gram37_run0.bind (run row17501Orientation.signs 7 0x1063605250424061613064526052)) = box17501_14_gram37_run32 := by decide +kernel

private theorem box17501_14_gram37_run : box17501_14_gram36_left.bind (run row17501Orientation.signs 39 0x106360525042406161306452605250424061603161304265615464526052634260425042643240314265436264524265645242656452643251324265645251426432432142535362432121305320) = box17501_14_gram37_run32 :=
  run_from_eq row17501Orientation.signs 32 7 0x106360525042406161306452605250424061603161304265615464526052634260425042643240314265436264524265645242656452643251324265645251426432432142535362432121305320 box17501_14_gram37_run0_eq (box17501_14_gram37_run32_eq)

def box17501_14_gram37 : Tree 12 := .close 39 0x106360525042406161306452605250424061603161304265615464526052634260425042643240314265436264524265645242656452643251324265645251426432432142535362432121305320
private theorem box17501_14_gram37_checked : box17501_14_gram37.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box17501_14_gram37_run (by decide +kernel)

private def box17501_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram36_right.bind (run row17501Orientation.signs 22 0x4320406364536352604264324031432153204253504353625321432153204210516240314321502140212130))).map Grid.toRows)
private def box17501_14_gram38_run0 : Option (Grid 12) := box17501_14_gram38_run0Rows.map Grid.ofRows
private theorem box17501_14_gram38_run0_eq : (box17501_14_gram36_right.bind (run row17501Orientation.signs 22 0x4320406364536352604264324031432153204253504353625321432153204210516240314321502140212130)) = box17501_14_gram38_run0 := by decide +kernel

private theorem box17501_14_gram38_run : box17501_14_gram36_right.bind (run row17501Orientation.signs 22 0x4320406364536352604264324031432153204253504353625321432153204210516240314321502140212130) = box17501_14_gram38_run0 :=
  box17501_14_gram38_run0_eq

def box17501_14_gram38 : Tree 12 := .close 22 0x4320406364536352604264324031432153204253504353625321432153204210516240314321502140212130
private theorem box17501_14_gram38_checked : box17501_14_gram38.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box17501_14_gram38_run (by decide +kernel)

def box17501_14_gram36 : Tree 12 := .split 3 0x619391808032 2 3 (43272444565692) box17501_14_gram37 box17501_14_gram38
private theorem box17501_14_gram36_checked : box17501_14_gram36.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box17501_14_gram36_run box17501_14_gram36_left_eq box17501_14_gram36_right_eq box17501_14_gram37_checked box17501_14_gram38_checked

private def box17501_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram35_right.bind (run row17501Orientation.signs 17 0x10636152216061306052503151325182853250328296926353625396928361839863))).map Grid.toRows)
private def box17501_14_gram39_run0 : Option (Grid 12) := box17501_14_gram39_run0Rows.map Grid.ofRows
private theorem box17501_14_gram39_run0_eq : (box17501_14_gram35_right.bind (run row17501Orientation.signs 17 0x10636152216061306052503151325182853250328296926353625396928361839863)) = box17501_14_gram39_run0 := by decide +kernel

private theorem box17501_14_gram39_run : box17501_14_gram35_right.bind (run row17501Orientation.signs 17 0x10636152216061306052503151325182853250328296926353625396928361839863) = box17501_14_gram39_run0 :=
  box17501_14_gram39_run0_eq

def box17501_14_gram39 : Tree 12 := .close 17 0x10636152216061306052503151325182853250328296926353625396928361839863
private theorem box17501_14_gram39_checked : box17501_14_gram39.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box17501_14_gram39_run (by decide +kernel)

def box17501_14_gram35 : Tree 12 := .split 2 0x21305320 3 6 (-96485009565134) box17501_14_gram36 box17501_14_gram39
private theorem box17501_14_gram35_checked : box17501_14_gram35.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box17501_14_gram35_run box17501_14_gram35_left_eq box17501_14_gram35_right_eq box17501_14_gram36_checked box17501_14_gram39_checked

private def box17501_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram34_right.bind (run row17501Orientation.signs 3 0x324143212130))).map Grid.toRows)
private def box17501_14_gram40_run0 : Option (Grid 12) := box17501_14_gram40_run0Rows.map Grid.ofRows
private theorem box17501_14_gram40_run0_eq : (box17501_14_gram34_right.bind (run row17501Orientation.signs 3 0x324143212130)) = box17501_14_gram40_run0 := by decide +kernel

private theorem box17501_14_gram40_run : box17501_14_gram34_right.bind (run row17501Orientation.signs 3 0x324143212130) = box17501_14_gram40_run0 :=
  box17501_14_gram40_run0_eq

def box17501_14_gram40 : Tree 12 := .close 3 0x324143212130
private theorem box17501_14_gram40_checked : box17501_14_gram40.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box17501_14_gram40_run (by decide +kernel)

def box17501_14_gram34 : Tree 12 := .split 0 0x0 2 3 (57766526872675) box17501_14_gram35 box17501_14_gram40
private theorem box17501_14_gram34_checked : box17501_14_gram34.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box17501_14_gram34_run box17501_14_gram34_left_eq box17501_14_gram34_right_eq box17501_14_gram35_checked box17501_14_gram40_checked

private def box17501_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram33_right.bind (run row17501Orientation.signs 4 0x6152216061306183))).map Grid.toRows)
private def box17501_14_gram41_run0 : Option (Grid 12) := box17501_14_gram41_run0Rows.map Grid.ofRows
private theorem box17501_14_gram41_run0_eq : (box17501_14_gram33_right.bind (run row17501Orientation.signs 4 0x6152216061306183)) = box17501_14_gram41_run0 := by decide +kernel

private theorem box17501_14_gram41_run : box17501_14_gram33_right.bind (run row17501Orientation.signs 4 0x6152216061306183) = box17501_14_gram41_run0 :=
  box17501_14_gram41_run0_eq

def box17501_14_gram41 : Tree 12 := .close 4 0x6152216061306183
private theorem box17501_14_gram41_checked : box17501_14_gram41.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box17501_14_gram41_run (by decide +kernel)

def box17501_14_gram33 : Tree 12 := .split 1 0x2130 3 6 (-73916127129659) box17501_14_gram34 box17501_14_gram41
private theorem box17501_14_gram33_checked : box17501_14_gram33.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box17501_14_gram33_run box17501_14_gram33_left_eq box17501_14_gram33_right_eq box17501_14_gram34_checked box17501_14_gram41_checked

private def box17501_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_14_gram32_right.bind (run row17501Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box17501_14_gram42_run0 : Option (Grid 12) := box17501_14_gram42_run0Rows.map Grid.ofRows
private theorem box17501_14_gram42_run0_eq : (box17501_14_gram32_right.bind (run row17501Orientation.signs 2 0x32412130)) = box17501_14_gram42_run0 := by decide +kernel

private theorem box17501_14_gram42_run : box17501_14_gram32_right.bind (run row17501Orientation.signs 2 0x32412130) = box17501_14_gram42_run0 :=
  box17501_14_gram42_run0_eq

def box17501_14_gram42 : Tree 12 := .close 2 0x32412130
private theorem box17501_14_gram42_checked : box17501_14_gram42.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box17501_14_gram42_run (by decide +kernel)

def box17501_14_gram32 : Tree 12 := .split 1 0x5396 2 3 (86754691486641) box17501_14_gram33 box17501_14_gram42
theorem box17501_14_gram32_checked : box17501_14_gram32.checkToFrom row17501Orientation.signs (fun _ => false) box17501_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box17501_14_gram32_run box17501_14_gram32_left_eq box17501_14_gram32_right_eq box17501_14_gram33_checked box17501_14_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
