module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box02.Bounds

/-! # Gram checks for row 18909 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_2_gram145_run : box18909_2_gram129_right.bind (run row18909Orientation.signs 0 0x0) = box18909_2_gram129_right :=
  run_from_zero row18909Orientation.signs 0 box18909_2_gram129_right

private def box18909_2_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram129_right 0 0 5 9 (88802436326211) false).map Grid.toRows)
private def box18909_2_gram145_left : Option (Grid 12) := box18909_2_gram145_leftRows.map Grid.ofRows
private theorem box18909_2_gram145_left_eq : splitChild? row18909Orientation.signs box18909_2_gram129_right 0 0 5 9 (88802436326211) false = box18909_2_gram145_left := by decide +kernel

private def box18909_2_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram129_right 0 0 5 9 (88802436326211) true).map Grid.toRows)
private def box18909_2_gram145_right : Option (Grid 12) := box18909_2_gram145_rightRows.map Grid.ofRows
private theorem box18909_2_gram145_right_eq : splitChild? row18909Orientation.signs box18909_2_gram129_right 0 0 5 9 (88802436326211) true = box18909_2_gram145_right := by decide +kernel

private def box18909_2_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram145_left.bind (run row18909Orientation.signs 2 0x43955491))).map Grid.toRows)
private def box18909_2_gram146_run0 : Option (Grid 12) := box18909_2_gram146_run0Rows.map Grid.ofRows
private theorem box18909_2_gram146_run0_eq : (box18909_2_gram145_left.bind (run row18909Orientation.signs 2 0x43955491)) = box18909_2_gram146_run0 := by decide +kernel

private theorem box18909_2_gram146_run : box18909_2_gram145_left.bind (run row18909Orientation.signs 2 0x43955491) = box18909_2_gram146_run0 :=
  box18909_2_gram146_run0_eq

private def box18909_2_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram146_run0 0 0 1 9 (109390982763004) false).map Grid.toRows)
private def box18909_2_gram146_left : Option (Grid 12) := box18909_2_gram146_leftRows.map Grid.ofRows
private theorem box18909_2_gram146_left_eq : splitChild? row18909Orientation.signs box18909_2_gram146_run0 0 0 1 9 (109390982763004) false = box18909_2_gram146_left := by decide +kernel

private def box18909_2_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram146_run0 0 0 1 9 (109390982763004) true).map Grid.toRows)
private def box18909_2_gram146_right : Option (Grid 12) := box18909_2_gram146_rightRows.map Grid.ofRows
private theorem box18909_2_gram146_right_eq : splitChild? row18909Orientation.signs box18909_2_gram146_run0 0 0 1 9 (109390982763004) true = box18909_2_gram146_right := by decide +kernel

private def box18909_2_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram146_left.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_2_gram147_run0 : Option (Grid 12) := box18909_2_gram147_run0Rows.map Grid.ofRows
private theorem box18909_2_gram147_run0_eq : (box18909_2_gram146_left.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_2_gram147_run0 := by decide +kernel

private theorem box18909_2_gram147_run : box18909_2_gram146_left.bind (run row18909Orientation.signs 2 0x54919051) = box18909_2_gram147_run0 :=
  box18909_2_gram147_run0_eq

private def box18909_2_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram147_run0 0 0 3 9 (-39396362540815) false).map Grid.toRows)
private def box18909_2_gram147_left : Option (Grid 12) := box18909_2_gram147_leftRows.map Grid.ofRows
private theorem box18909_2_gram147_left_eq : splitChild? row18909Orientation.signs box18909_2_gram147_run0 0 0 3 9 (-39396362540815) false = box18909_2_gram147_left := by decide +kernel

private def box18909_2_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram147_run0 0 0 3 9 (-39396362540815) true).map Grid.toRows)
private def box18909_2_gram147_right : Option (Grid 12) := box18909_2_gram147_rightRows.map Grid.ofRows
private theorem box18909_2_gram147_right_eq : splitChild? row18909Orientation.signs box18909_2_gram147_run0 0 0 3 9 (-39396362540815) true = box18909_2_gram147_right := by decide +kernel

private def box18909_2_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram147_left.bind (run row18909Orientation.signs 3 0x423192534391))).map Grid.toRows)
private def box18909_2_gram148_run0 : Option (Grid 12) := box18909_2_gram148_run0Rows.map Grid.ofRows
private theorem box18909_2_gram148_run0_eq : (box18909_2_gram147_left.bind (run row18909Orientation.signs 3 0x423192534391)) = box18909_2_gram148_run0 := by decide +kernel

private theorem box18909_2_gram148_run : box18909_2_gram147_left.bind (run row18909Orientation.signs 3 0x423192534391) = box18909_2_gram148_run0 :=
  box18909_2_gram148_run0_eq

private def box18909_2_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram148_run0 0 0 5 9 (69506712263619) false).map Grid.toRows)
private def box18909_2_gram148_left : Option (Grid 12) := box18909_2_gram148_leftRows.map Grid.ofRows
private theorem box18909_2_gram148_left_eq : splitChild? row18909Orientation.signs box18909_2_gram148_run0 0 0 5 9 (69506712263619) false = box18909_2_gram148_left := by decide +kernel

private def box18909_2_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram148_run0 0 0 5 9 (69506712263619) true).map Grid.toRows)
private def box18909_2_gram148_right : Option (Grid 12) := box18909_2_gram148_rightRows.map Grid.ofRows
private theorem box18909_2_gram148_right_eq : splitChild? row18909Orientation.signs box18909_2_gram148_run0 0 0 5 9 (69506712263619) true = box18909_2_gram148_right := by decide +kernel

private def box18909_2_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram148_left.bind (run row18909Orientation.signs 17 0x54325341432121303210429621966194649361936392639043959253549153919051))).map Grid.toRows)
private def box18909_2_gram149_run0 : Option (Grid 12) := box18909_2_gram149_run0Rows.map Grid.ofRows
private theorem box18909_2_gram149_run0_eq : (box18909_2_gram148_left.bind (run row18909Orientation.signs 17 0x54325341432121303210429621966194649361936392639043959253549153919051)) = box18909_2_gram149_run0 := by decide +kernel

private theorem box18909_2_gram149_run : box18909_2_gram148_left.bind (run row18909Orientation.signs 17 0x54325341432121303210429621966194649361936392639043959253549153919051) = box18909_2_gram149_run0 :=
  box18909_2_gram149_run0_eq

def box18909_2_gram149 : Tree 12 := .close 17 0x54325341432121303210429621966194649361936392639043959253549153919051
private theorem box18909_2_gram149_checked : box18909_2_gram149.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram148_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram149_run (by decide +kernel)

private def box18909_2_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram148_right.bind (run row18909Orientation.signs 16 0x1052504240314321213032104296219661946493619363926390925360929051))).map Grid.toRows)
private def box18909_2_gram150_run0 : Option (Grid 12) := box18909_2_gram150_run0Rows.map Grid.ofRows
private theorem box18909_2_gram150_run0_eq : (box18909_2_gram148_right.bind (run row18909Orientation.signs 16 0x1052504240314321213032104296219661946493619363926390925360929051)) = box18909_2_gram150_run0 := by decide +kernel

private theorem box18909_2_gram150_run : box18909_2_gram148_right.bind (run row18909Orientation.signs 16 0x1052504240314321213032104296219661946493619363926390925360929051) = box18909_2_gram150_run0 :=
  box18909_2_gram150_run0_eq

def box18909_2_gram150 : Tree 12 := .close 16 0x1052504240314321213032104296219661946493619363926390925360929051
private theorem box18909_2_gram150_checked : box18909_2_gram150.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram148_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram150_run (by decide +kernel)

def box18909_2_gram148 : Tree 12 := .split 3 0x423192534391 5 9 (69506712263619) box18909_2_gram149 box18909_2_gram150
private theorem box18909_2_gram148_checked : box18909_2_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram147_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram148_run box18909_2_gram148_left_eq box18909_2_gram148_right_eq box18909_2_gram149_checked box18909_2_gram150_checked

private def box18909_2_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram147_right.bind (run row18909Orientation.signs 20 0x74314321213032104296219661946453615265326391619465936493639263906092423192534391))).map Grid.toRows)
private def box18909_2_gram151_run0 : Option (Grid 12) := box18909_2_gram151_run0Rows.map Grid.ofRows
private theorem box18909_2_gram151_run0_eq : (box18909_2_gram147_right.bind (run row18909Orientation.signs 20 0x74314321213032104296219661946453615265326391619465936493639263906092423192534391)) = box18909_2_gram151_run0 := by decide +kernel

private theorem box18909_2_gram151_run : box18909_2_gram147_right.bind (run row18909Orientation.signs 20 0x74314321213032104296219661946453615265326391619465936493639263906092423192534391) = box18909_2_gram151_run0 :=
  box18909_2_gram151_run0_eq

def box18909_2_gram151 : Tree 12 := .close 20 0x74314321213032104296219661946453615265326391619465936493639263906092423192534391
private theorem box18909_2_gram151_checked : box18909_2_gram151.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram147_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram151_run (by decide +kernel)

def box18909_2_gram147 : Tree 12 := .split 2 0x54919051 3 9 (-39396362540815) box18909_2_gram148 box18909_2_gram151
private theorem box18909_2_gram147_checked : box18909_2_gram147.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram146_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram147_run box18909_2_gram147_left_eq box18909_2_gram147_right_eq box18909_2_gram148_checked box18909_2_gram151_checked

private def box18909_2_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram146_right.bind (run row18909Orientation.signs 8 0x91749253215374915391719491747491))).map Grid.toRows)
private def box18909_2_gram152_run0 : Option (Grid 12) := box18909_2_gram152_run0Rows.map Grid.ofRows
private theorem box18909_2_gram152_run0_eq : (box18909_2_gram146_right.bind (run row18909Orientation.signs 8 0x91749253215374915391719491747491)) = box18909_2_gram152_run0 := by decide +kernel

private theorem box18909_2_gram152_run : box18909_2_gram146_right.bind (run row18909Orientation.signs 8 0x91749253215374915391719491747491) = box18909_2_gram152_run0 :=
  box18909_2_gram152_run0_eq

private def box18909_2_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram152_run0 0 0 3 9 (-39396362540815) false).map Grid.toRows)
private def box18909_2_gram152_left : Option (Grid 12) := box18909_2_gram152_leftRows.map Grid.ofRows
private theorem box18909_2_gram152_left_eq : splitChild? row18909Orientation.signs box18909_2_gram152_run0 0 0 3 9 (-39396362540815) false = box18909_2_gram152_left := by decide +kernel

private def box18909_2_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram152_run0 0 0 3 9 (-39396362540815) true).map Grid.toRows)
private def box18909_2_gram152_right : Option (Grid 12) := box18909_2_gram152_rightRows.map Grid.ofRows
private theorem box18909_2_gram152_right_eq : splitChild? row18909Orientation.signs box18909_2_gram152_run0 0 0 3 9 (-39396362540815) true = box18909_2_gram152_right := by decide +kernel

private def box18909_2_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram152_left.bind (run row18909Orientation.signs 24 0x653265916391321021966194649361939253639243516390213032109253215360925491539143919051953190313210))).map Grid.toRows)
private def box18909_2_gram153_run0 : Option (Grid 12) := box18909_2_gram153_run0Rows.map Grid.ofRows
private theorem box18909_2_gram153_run0_eq : (box18909_2_gram152_left.bind (run row18909Orientation.signs 24 0x653265916391321021966194649361939253639243516390213032109253215360925491539143919051953190313210)) = box18909_2_gram153_run0 := by decide +kernel

private theorem box18909_2_gram153_run : box18909_2_gram152_left.bind (run row18909Orientation.signs 24 0x653265916391321021966194649361939253639243516390213032109253215360925491539143919051953190313210) = box18909_2_gram153_run0 :=
  box18909_2_gram153_run0_eq

def box18909_2_gram153 : Tree 12 := .close 24 0x653265916391321021966194649361939253639243516390213032109253215360925491539143919051953190313210
private theorem box18909_2_gram153_checked : box18909_2_gram153.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram152_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram153_run (by decide +kernel)

private def box18909_2_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram152_right.bind (run row18909Orientation.signs 25 0x2165619421946593926364536352615265326591639132104296619464936193215363924231639060929051925353914391))).map Grid.toRows)
private def box18909_2_gram154_run0 : Option (Grid 12) := box18909_2_gram154_run0Rows.map Grid.ofRows
private theorem box18909_2_gram154_run0_eq : (box18909_2_gram152_right.bind (run row18909Orientation.signs 25 0x2165619421946593926364536352615265326591639132104296619464936193215363924231639060929051925353914391)) = box18909_2_gram154_run0 := by decide +kernel

private theorem box18909_2_gram154_run : box18909_2_gram152_right.bind (run row18909Orientation.signs 25 0x2165619421946593926364536352615265326591639132104296619464936193215363924231639060929051925353914391) = box18909_2_gram154_run0 :=
  box18909_2_gram154_run0_eq

def box18909_2_gram154 : Tree 12 := .close 25 0x2165619421946593926364536352615265326591639132104296619464936193215363924231639060929051925353914391
private theorem box18909_2_gram154_checked : box18909_2_gram154.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram152_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram154_run (by decide +kernel)

def box18909_2_gram152 : Tree 12 := .split 8 0x91749253215374915391719491747491 3 9 (-39396362540815) box18909_2_gram153 box18909_2_gram154
private theorem box18909_2_gram152_checked : box18909_2_gram152.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram146_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram152_run box18909_2_gram152_left_eq box18909_2_gram152_right_eq box18909_2_gram153_checked box18909_2_gram154_checked

def box18909_2_gram146 : Tree 12 := .split 2 0x43955491 1 9 (109390982763004) box18909_2_gram147 box18909_2_gram152
private theorem box18909_2_gram146_checked : box18909_2_gram146.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram145_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram146_run box18909_2_gram146_left_eq box18909_2_gram146_right_eq box18909_2_gram147_checked box18909_2_gram152_checked

private def box18909_2_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram145_right.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_2_gram155_run0 : Option (Grid 12) := box18909_2_gram155_run0Rows.map Grid.ofRows
private theorem box18909_2_gram155_run0_eq : (box18909_2_gram145_right.bind (run row18909Orientation.signs 1 0x9051)) = box18909_2_gram155_run0 := by decide +kernel

private theorem box18909_2_gram155_run : box18909_2_gram145_right.bind (run row18909Orientation.signs 1 0x9051) = box18909_2_gram155_run0 :=
  box18909_2_gram155_run0_eq

private def box18909_2_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram155_run0 0 0 1 9 (109390982763004) false).map Grid.toRows)
private def box18909_2_gram155_left : Option (Grid 12) := box18909_2_gram155_leftRows.map Grid.ofRows
private theorem box18909_2_gram155_left_eq : splitChild? row18909Orientation.signs box18909_2_gram155_run0 0 0 1 9 (109390982763004) false = box18909_2_gram155_left := by decide +kernel

private def box18909_2_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram155_run0 0 0 1 9 (109390982763004) true).map Grid.toRows)
private def box18909_2_gram155_right : Option (Grid 12) := box18909_2_gram155_rightRows.map Grid.ofRows
private theorem box18909_2_gram155_right_eq : splitChild? row18909Orientation.signs box18909_2_gram155_run0 0 0 1 9 (109390982763004) true = box18909_2_gram155_right := by decide +kernel

private def box18909_2_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram155_left.bind (run row18909Orientation.signs 2 0x43955491))).map Grid.toRows)
private def box18909_2_gram156_run0 : Option (Grid 12) := box18909_2_gram156_run0Rows.map Grid.ofRows
private theorem box18909_2_gram156_run0_eq : (box18909_2_gram155_left.bind (run row18909Orientation.signs 2 0x43955491)) = box18909_2_gram156_run0 := by decide +kernel

private theorem box18909_2_gram156_run : box18909_2_gram155_left.bind (run row18909Orientation.signs 2 0x43955491) = box18909_2_gram156_run0 :=
  box18909_2_gram156_run0_eq

private def box18909_2_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram156_run0 0 0 3 9 (-39396362540815) false).map Grid.toRows)
private def box18909_2_gram156_left : Option (Grid 12) := box18909_2_gram156_leftRows.map Grid.ofRows
private theorem box18909_2_gram156_left_eq : splitChild? row18909Orientation.signs box18909_2_gram156_run0 0 0 3 9 (-39396362540815) false = box18909_2_gram156_left := by decide +kernel

private def box18909_2_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram156_run0 0 0 3 9 (-39396362540815) true).map Grid.toRows)
private def box18909_2_gram156_right : Option (Grid 12) := box18909_2_gram156_rightRows.map Grid.ofRows
private theorem box18909_2_gram156_right_eq : splitChild? row18909Orientation.signs box18909_2_gram156_run0 0 0 3 9 (-39396362540815) true = box18909_2_gram156_right := by decide +kernel

private def box18909_2_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram156_left.bind (run row18909Orientation.signs 1 0x6390))).map Grid.toRows)
private def box18909_2_gram157_run0 : Option (Grid 12) := box18909_2_gram157_run0Rows.map Grid.ofRows
private theorem box18909_2_gram157_run0_eq : (box18909_2_gram156_left.bind (run row18909Orientation.signs 1 0x6390)) = box18909_2_gram157_run0 := by decide +kernel

private theorem box18909_2_gram157_run : box18909_2_gram156_left.bind (run row18909Orientation.signs 1 0x6390) = box18909_2_gram157_run0 :=
  box18909_2_gram157_run0_eq

private def box18909_2_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram157_run0 0 0 5 9 (108098160388803) false).map Grid.toRows)
private def box18909_2_gram157_left : Option (Grid 12) := box18909_2_gram157_leftRows.map Grid.ofRows
private theorem box18909_2_gram157_left_eq : splitChild? row18909Orientation.signs box18909_2_gram157_run0 0 0 5 9 (108098160388803) false = box18909_2_gram157_left := by decide +kernel

private def box18909_2_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram157_run0 0 0 5 9 (108098160388803) true).map Grid.toRows)
private def box18909_2_gram157_right : Option (Grid 12) := box18909_2_gram157_rightRows.map Grid.ofRows
private theorem box18909_2_gram157_right_eq : splitChild? row18909Orientation.signs box18909_2_gram157_run0 0 0 5 9 (108098160388803) true = box18909_2_gram157_right := by decide +kernel

private def box18909_2_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram157_left.bind (run row18909Orientation.signs 1 0x9253))).map Grid.toRows)
private def box18909_2_gram158_run0 : Option (Grid 12) := box18909_2_gram158_run0Rows.map Grid.ofRows
private theorem box18909_2_gram158_run0_eq : (box18909_2_gram157_left.bind (run row18909Orientation.signs 1 0x9253)) = box18909_2_gram158_run0 := by decide +kernel

private theorem box18909_2_gram158_run : box18909_2_gram157_left.bind (run row18909Orientation.signs 1 0x9253) = box18909_2_gram158_run0 :=
  box18909_2_gram158_run0_eq

private def box18909_2_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram158_run0 0 0 1 9 (94437537920003) false).map Grid.toRows)
private def box18909_2_gram158_left : Option (Grid 12) := box18909_2_gram158_leftRows.map Grid.ofRows
private theorem box18909_2_gram158_left_eq : splitChild? row18909Orientation.signs box18909_2_gram158_run0 0 0 1 9 (94437537920003) false = box18909_2_gram158_left := by decide +kernel

private def box18909_2_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram158_run0 0 0 1 9 (94437537920003) true).map Grid.toRows)
private def box18909_2_gram158_right : Option (Grid 12) := box18909_2_gram158_rightRows.map Grid.ofRows
private theorem box18909_2_gram158_right_eq : splitChild? row18909Orientation.signs box18909_2_gram158_run0 0 0 1 9 (94437537920003) true = box18909_2_gram158_right := by decide +kernel

private def box18909_2_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram158_left.bind (run row18909Orientation.signs 9 0x429664936392423163909253539143919031))).map Grid.toRows)
private def box18909_2_gram159_run0 : Option (Grid 12) := box18909_2_gram159_run0Rows.map Grid.ofRows
private theorem box18909_2_gram159_run0_eq : (box18909_2_gram158_left.bind (run row18909Orientation.signs 9 0x429664936392423163909253539143919031)) = box18909_2_gram159_run0 := by decide +kernel

private theorem box18909_2_gram159_run : box18909_2_gram158_left.bind (run row18909Orientation.signs 9 0x429664936392423163909253539143919031) = box18909_2_gram159_run0 :=
  box18909_2_gram159_run0_eq

def box18909_2_gram159 : Tree 12 := .close 9 0x429664936392423163909253539143919031
private theorem box18909_2_gram159_checked : box18909_2_gram159.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram158_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram159_run (by decide +kernel)

private def box18909_2_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram158_right.bind (run row18909Orientation.signs 17 0x54315421432121303210429621966194649361936392423163906092549143919051))).map Grid.toRows)
private def box18909_2_gram160_run0 : Option (Grid 12) := box18909_2_gram160_run0Rows.map Grid.ofRows
private theorem box18909_2_gram160_run0_eq : (box18909_2_gram158_right.bind (run row18909Orientation.signs 17 0x54315421432121303210429621966194649361936392423163906092549143919051)) = box18909_2_gram160_run0 := by decide +kernel

private theorem box18909_2_gram160_run : box18909_2_gram158_right.bind (run row18909Orientation.signs 17 0x54315421432121303210429621966194649361936392423163906092549143919051) = box18909_2_gram160_run0 :=
  box18909_2_gram160_run0_eq

def box18909_2_gram160 : Tree 12 := .close 17 0x54315421432121303210429621966194649361936392423163906092549143919051
private theorem box18909_2_gram160_checked : box18909_2_gram160.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram158_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram160_run (by decide +kernel)

def box18909_2_gram158 : Tree 12 := .split 1 0x9253 1 9 (94437537920003) box18909_2_gram159 box18909_2_gram160
private theorem box18909_2_gram158_checked : box18909_2_gram158.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram157_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram158_run box18909_2_gram158_left_eq box18909_2_gram158_right_eq box18909_2_gram159_checked box18909_2_gram160_checked

private def box18909_2_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram157_right.bind (run row18909Orientation.signs 3 0x639565939253))).map Grid.toRows)
private def box18909_2_gram161_run0 : Option (Grid 12) := box18909_2_gram161_run0Rows.map Grid.ofRows
private theorem box18909_2_gram161_run0_eq : (box18909_2_gram157_right.bind (run row18909Orientation.signs 3 0x639565939253)) = box18909_2_gram161_run0 := by decide +kernel

private theorem box18909_2_gram161_run : box18909_2_gram157_right.bind (run row18909Orientation.signs 3 0x639565939253) = box18909_2_gram161_run0 :=
  box18909_2_gram161_run0_eq

private def box18909_2_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram161_run0 0 0 1 9 (94437537920003) false).map Grid.toRows)
private def box18909_2_gram161_left : Option (Grid 12) := box18909_2_gram161_leftRows.map Grid.ofRows
private theorem box18909_2_gram161_left_eq : splitChild? row18909Orientation.signs box18909_2_gram161_run0 0 0 1 9 (94437537920003) false = box18909_2_gram161_left := by decide +kernel

private def box18909_2_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram161_run0 0 0 1 9 (94437537920003) true).map Grid.toRows)
private def box18909_2_gram161_right : Option (Grid 12) := box18909_2_gram161_rightRows.map Grid.ofRows
private theorem box18909_2_gram161_right_eq : splitChild? row18909Orientation.signs box18909_2_gram161_run0 0 0 1 9 (94437537920003) true = box18909_2_gram161_right := by decide +kernel

private def box18909_2_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram161_left.bind (run row18909Orientation.signs 15 0x219661946453925363926152653292316390213032102193539143919031))).map Grid.toRows)
private def box18909_2_gram162_run0 : Option (Grid 12) := box18909_2_gram162_run0Rows.map Grid.ofRows
private theorem box18909_2_gram162_run0_eq : (box18909_2_gram161_left.bind (run row18909Orientation.signs 15 0x219661946453925363926152653292316390213032102193539143919031)) = box18909_2_gram162_run0 := by decide +kernel

private theorem box18909_2_gram162_run : box18909_2_gram161_left.bind (run row18909Orientation.signs 15 0x219661946453925363926152653292316390213032102193539143919031) = box18909_2_gram162_run0 :=
  box18909_2_gram162_run0_eq

def box18909_2_gram162 : Tree 12 := .close 15 0x219661946453925363926152653292316390213032102193539143919031
private theorem box18909_2_gram162_checked : box18909_2_gram162.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram161_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram162_run (by decide +kernel)

private def box18909_2_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram161_right.bind (run row18909Orientation.signs 18 0x432121303210429621966194645361526532639161946453653263903290549143919031))).map Grid.toRows)
private def box18909_2_gram163_run0 : Option (Grid 12) := box18909_2_gram163_run0Rows.map Grid.ofRows
private theorem box18909_2_gram163_run0_eq : (box18909_2_gram161_right.bind (run row18909Orientation.signs 18 0x432121303210429621966194645361526532639161946453653263903290549143919031)) = box18909_2_gram163_run0 := by decide +kernel

private theorem box18909_2_gram163_run : box18909_2_gram161_right.bind (run row18909Orientation.signs 18 0x432121303210429621966194645361526532639161946453653263903290549143919031) = box18909_2_gram163_run0 :=
  box18909_2_gram163_run0_eq

def box18909_2_gram163 : Tree 12 := .close 18 0x432121303210429621966194645361526532639161946453653263903290549143919031
private theorem box18909_2_gram163_checked : box18909_2_gram163.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram161_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram163_run (by decide +kernel)

def box18909_2_gram161 : Tree 12 := .split 3 0x639565939253 1 9 (94437537920003) box18909_2_gram162 box18909_2_gram163
private theorem box18909_2_gram161_checked : box18909_2_gram161.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram157_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram161_run box18909_2_gram161_left_eq box18909_2_gram161_right_eq box18909_2_gram162_checked box18909_2_gram163_checked

def box18909_2_gram157 : Tree 12 := .split 1 0x6390 5 9 (108098160388803) box18909_2_gram158 box18909_2_gram161
private theorem box18909_2_gram157_checked : box18909_2_gram157.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram156_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram157_run box18909_2_gram157_left_eq box18909_2_gram157_right_eq box18909_2_gram158_checked box18909_2_gram161_checked

private def box18909_2_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram156_right.bind (run row18909Orientation.signs 15 0x429664936392923142316390213032102193925332102193925343919031))).map Grid.toRows)
private def box18909_2_gram164_run0 : Option (Grid 12) := box18909_2_gram164_run0Rows.map Grid.ofRows
private theorem box18909_2_gram164_run0_eq : (box18909_2_gram156_right.bind (run row18909Orientation.signs 15 0x429664936392923142316390213032102193925332102193925343919031)) = box18909_2_gram164_run0 := by decide +kernel

private theorem box18909_2_gram164_run : box18909_2_gram156_right.bind (run row18909Orientation.signs 15 0x429664936392923142316390213032102193925332102193925343919031) = box18909_2_gram164_run0 :=
  box18909_2_gram164_run0_eq

def box18909_2_gram164 : Tree 12 := .close 15 0x429664936392923142316390213032102193925332102193925343919031
private theorem box18909_2_gram164_checked : box18909_2_gram164.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram156_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram164_run (by decide +kernel)

def box18909_2_gram156 : Tree 12 := .split 2 0x43955491 3 9 (-39396362540815) box18909_2_gram157 box18909_2_gram164
private theorem box18909_2_gram156_checked : box18909_2_gram156.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram155_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram156_run box18909_2_gram156_left_eq box18909_2_gram156_right_eq box18909_2_gram157_checked box18909_2_gram164_checked

private def box18909_2_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram155_right.bind (run row18909Orientation.signs 8 0x61949174749143519174749154917194))).map Grid.toRows)
private def box18909_2_gram165_run0 : Option (Grid 12) := box18909_2_gram165_run0Rows.map Grid.ofRows
private theorem box18909_2_gram165_run0_eq : (box18909_2_gram155_right.bind (run row18909Orientation.signs 8 0x61949174749143519174749154917194)) = box18909_2_gram165_run0 := by decide +kernel

private theorem box18909_2_gram165_run : box18909_2_gram155_right.bind (run row18909Orientation.signs 8 0x61949174749143519174749154917194) = box18909_2_gram165_run0 :=
  box18909_2_gram165_run0_eq

private def box18909_2_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram165_run0 0 0 3 9 (-39396362540815) false).map Grid.toRows)
private def box18909_2_gram165_left : Option (Grid 12) := box18909_2_gram165_leftRows.map Grid.ofRows
private theorem box18909_2_gram165_left_eq : splitChild? row18909Orientation.signs box18909_2_gram165_run0 0 0 3 9 (-39396362540815) false = box18909_2_gram165_left := by decide +kernel

private def box18909_2_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram165_run0 0 0 3 9 (-39396362540815) true).map Grid.toRows)
private def box18909_2_gram165_right : Option (Grid 12) := box18909_2_gram165_rightRows.map Grid.ofRows
private theorem box18909_2_gram165_right_eq : splitChild? row18909Orientation.signs box18909_2_gram165_run0 0 0 3 9 (-39396362540815) true = box18909_2_gram165_right := by decide +kernel

private def box18909_2_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram165_left.bind (run row18909Orientation.signs 4 0x6390639143919031))).map Grid.toRows)
private def box18909_2_gram166_run0 : Option (Grid 12) := box18909_2_gram166_run0Rows.map Grid.ofRows
private theorem box18909_2_gram166_run0_eq : (box18909_2_gram165_left.bind (run row18909Orientation.signs 4 0x6390639143919031)) = box18909_2_gram166_run0 := by decide +kernel

private theorem box18909_2_gram166_run : box18909_2_gram165_left.bind (run row18909Orientation.signs 4 0x6390639143919031) = box18909_2_gram166_run0 :=
  box18909_2_gram166_run0_eq

private def box18909_2_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram166_run0 0 0 5 9 (108098160388803) false).map Grid.toRows)
private def box18909_2_gram166_left : Option (Grid 12) := box18909_2_gram166_leftRows.map Grid.ofRows
private theorem box18909_2_gram166_left_eq : splitChild? row18909Orientation.signs box18909_2_gram166_run0 0 0 5 9 (108098160388803) false = box18909_2_gram166_left := by decide +kernel

private def box18909_2_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram166_run0 0 0 5 9 (108098160388803) true).map Grid.toRows)
private def box18909_2_gram166_right : Option (Grid 12) := box18909_2_gram166_rightRows.map Grid.ofRows
private theorem box18909_2_gram166_right_eq : splitChild? row18909Orientation.signs box18909_2_gram166_run0 0 0 5 9 (108098160388803) true = box18909_2_gram166_right := by decide +kernel

private def box18909_2_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram166_left.bind (run row18909Orientation.signs 22 0x5042504140314321213032104296219661946193645363926390659360924351423163909253549153919051))).map Grid.toRows)
private def box18909_2_gram167_run0 : Option (Grid 12) := box18909_2_gram167_run0Rows.map Grid.ofRows
private theorem box18909_2_gram167_run0_eq : (box18909_2_gram166_left.bind (run row18909Orientation.signs 22 0x5042504140314321213032104296219661946193645363926390659360924351423163909253549153919051)) = box18909_2_gram167_run0 := by decide +kernel

private theorem box18909_2_gram167_run : box18909_2_gram166_left.bind (run row18909Orientation.signs 22 0x5042504140314321213032104296219661946193645363926390659360924351423163909253549153919051) = box18909_2_gram167_run0 :=
  box18909_2_gram167_run0_eq

def box18909_2_gram167 : Tree 12 := .close 22 0x5042504140314321213032104296219661946193645363926390659360924351423163909253549153919051
private theorem box18909_2_gram167_checked : box18909_2_gram167.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram166_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram167_run (by decide +kernel)

private def box18909_2_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram166_right.bind (run row18909Orientation.signs 6 0x653263906395659392539051))).map Grid.toRows)
private def box18909_2_gram168_run0 : Option (Grid 12) := box18909_2_gram168_run0Rows.map Grid.ofRows
private theorem box18909_2_gram168_run0_eq : (box18909_2_gram166_right.bind (run row18909Orientation.signs 6 0x653263906395659392539051)) = box18909_2_gram168_run0 := by decide +kernel

private theorem box18909_2_gram168_run : box18909_2_gram166_right.bind (run row18909Orientation.signs 6 0x653263906395659392539051) = box18909_2_gram168_run0 :=
  box18909_2_gram168_run0_eq

private def box18909_2_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram168_run0 0 0 1 9 (121941821006333) false).map Grid.toRows)
private def box18909_2_gram168_left : Option (Grid 12) := box18909_2_gram168_leftRows.map Grid.ofRows
private theorem box18909_2_gram168_left_eq : splitChild? row18909Orientation.signs box18909_2_gram168_run0 0 0 1 9 (121941821006333) false = box18909_2_gram168_left := by decide +kernel

private def box18909_2_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram168_run0 0 0 1 9 (121941821006333) true).map Grid.toRows)
private def box18909_2_gram168_right : Option (Grid 12) := box18909_2_gram168_rightRows.map Grid.ofRows
private theorem box18909_2_gram168_right_eq : splitChild? row18909Orientation.signs box18909_2_gram168_run0 0 0 1 9 (121941821006333) true = box18909_2_gram168_right := by decide +kernel

private def box18909_2_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram168_left.bind (run row18909Orientation.signs 22 0x4321213032104296219661942194645392536152653263914231639032904296619464535491439190519031))).map Grid.toRows)
private def box18909_2_gram169_run0 : Option (Grid 12) := box18909_2_gram169_run0Rows.map Grid.ofRows
private theorem box18909_2_gram169_run0_eq : (box18909_2_gram168_left.bind (run row18909Orientation.signs 22 0x4321213032104296219661942194645392536152653263914231639032904296619464535491439190519031)) = box18909_2_gram169_run0 := by decide +kernel

private theorem box18909_2_gram169_run : box18909_2_gram168_left.bind (run row18909Orientation.signs 22 0x4321213032104296219661942194645392536152653263914231639032904296619464535491439190519031) = box18909_2_gram169_run0 :=
  box18909_2_gram169_run0_eq

def box18909_2_gram169 : Tree 12 := .close 22 0x4321213032104296219661942194645392536152653263914231639032904296619464535491439190519031
private theorem box18909_2_gram169_checked : box18909_2_gram169.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram168_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram169_run (by decide +kernel)

private def box18909_2_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram168_right.bind (run row18909Orientation.signs 16 0x5432534143213290924042966453925342536532549163915391439190519031))).map Grid.toRows)
private def box18909_2_gram170_run0 : Option (Grid 12) := box18909_2_gram170_run0Rows.map Grid.ofRows
private theorem box18909_2_gram170_run0_eq : (box18909_2_gram168_right.bind (run row18909Orientation.signs 16 0x5432534143213290924042966453925342536532549163915391439190519031)) = box18909_2_gram170_run0 := by decide +kernel

private theorem box18909_2_gram170_run : box18909_2_gram168_right.bind (run row18909Orientation.signs 16 0x5432534143213290924042966453925342536532549163915391439190519031) = box18909_2_gram170_run0 :=
  box18909_2_gram170_run0_eq

def box18909_2_gram170 : Tree 12 := .close 16 0x5432534143213290924042966453925342536532549163915391439190519031
private theorem box18909_2_gram170_checked : box18909_2_gram170.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram168_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram170_run (by decide +kernel)

def box18909_2_gram168 : Tree 12 := .split 6 0x653263906395659392539051 1 9 (121941821006333) box18909_2_gram169 box18909_2_gram170
private theorem box18909_2_gram168_checked : box18909_2_gram168.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram166_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram168_run box18909_2_gram168_left_eq box18909_2_gram168_right_eq box18909_2_gram169_checked box18909_2_gram170_checked

def box18909_2_gram166 : Tree 12 := .split 4 0x6390639143919031 5 9 (108098160388803) box18909_2_gram167 box18909_2_gram168
private theorem box18909_2_gram166_checked : box18909_2_gram166.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram165_left = true :=
  Tree.checkToFrom_split_eq box18909_2_gram166_run box18909_2_gram166_left_eq box18909_2_gram166_right_eq box18909_2_gram167_checked box18909_2_gram168_checked

private def box18909_2_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram165_right.bind (run row18909Orientation.signs 1 0x4391))).map Grid.toRows)
private def box18909_2_gram171_run0 : Option (Grid 12) := box18909_2_gram171_run0Rows.map Grid.ofRows
private theorem box18909_2_gram171_run0_eq : (box18909_2_gram165_right.bind (run row18909Orientation.signs 1 0x4391)) = box18909_2_gram171_run0 := by decide +kernel

private theorem box18909_2_gram171_run : box18909_2_gram165_right.bind (run row18909Orientation.signs 1 0x4391) = box18909_2_gram171_run0 :=
  box18909_2_gram171_run0_eq

private def box18909_2_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram171_run0 0 0 5 9 (108098160388803) false).map Grid.toRows)
private def box18909_2_gram171_left : Option (Grid 12) := box18909_2_gram171_leftRows.map Grid.ofRows
private theorem box18909_2_gram171_left_eq : splitChild? row18909Orientation.signs box18909_2_gram171_run0 0 0 5 9 (108098160388803) false = box18909_2_gram171_left := by decide +kernel

private def box18909_2_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram171_run0 0 0 5 9 (108098160388803) true).map Grid.toRows)
private def box18909_2_gram171_right : Option (Grid 12) := box18909_2_gram171_rightRows.map Grid.ofRows
private theorem box18909_2_gram171_right_eq : splitChild? row18909Orientation.signs box18909_2_gram171_run0 0 0 5 9 (108098160388803) true = box18909_2_gram171_right := by decide +kernel

private def box18909_2_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram171_left.bind (run row18909Orientation.signs 13 0x4321213032104296219661946493619363926390609292539051))).map Grid.toRows)
private def box18909_2_gram172_run0 : Option (Grid 12) := box18909_2_gram172_run0Rows.map Grid.ofRows
private theorem box18909_2_gram172_run0_eq : (box18909_2_gram171_left.bind (run row18909Orientation.signs 13 0x4321213032104296219661946493619363926390609292539051)) = box18909_2_gram172_run0 := by decide +kernel

private theorem box18909_2_gram172_run : box18909_2_gram171_left.bind (run row18909Orientation.signs 13 0x4321213032104296219661946493619363926390609292539051) = box18909_2_gram172_run0 :=
  box18909_2_gram172_run0_eq

def box18909_2_gram172 : Tree 12 := .close 13 0x4321213032104296219661946493619363926390609292539051
private theorem box18909_2_gram172_checked : box18909_2_gram172.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram171_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram172_run (by decide +kernel)

private def box18909_2_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram171_right.bind (run row18909Orientation.signs 4 0x6593639092539051))).map Grid.toRows)
private def box18909_2_gram173_run0 : Option (Grid 12) := box18909_2_gram173_run0Rows.map Grid.ofRows
private theorem box18909_2_gram173_run0_eq : (box18909_2_gram171_right.bind (run row18909Orientation.signs 4 0x6593639092539051)) = box18909_2_gram173_run0 := by decide +kernel

private theorem box18909_2_gram173_run : box18909_2_gram171_right.bind (run row18909Orientation.signs 4 0x6593639092539051) = box18909_2_gram173_run0 :=
  box18909_2_gram173_run0_eq

private def box18909_2_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram173_run0 0 0 1 9 (121941821006333) false).map Grid.toRows)
private def box18909_2_gram173_left : Option (Grid 12) := box18909_2_gram173_leftRows.map Grid.ofRows
private theorem box18909_2_gram173_left_eq : splitChild? row18909Orientation.signs box18909_2_gram173_run0 0 0 1 9 (121941821006333) false = box18909_2_gram173_left := by decide +kernel

private def box18909_2_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_2_gram173_run0 0 0 1 9 (121941821006333) true).map Grid.toRows)
private def box18909_2_gram173_right : Option (Grid 12) := box18909_2_gram173_rightRows.map Grid.ofRows
private theorem box18909_2_gram173_right_eq : splitChild? row18909Orientation.signs box18909_2_gram173_run0 0 0 1 9 (121941821006333) true = box18909_2_gram173_right := by decide +kernel

private def box18909_2_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram173_left.bind (run row18909Orientation.signs 17 0x42966453925363926391423163902130321061946593219360925491539143919051))).map Grid.toRows)
private def box18909_2_gram174_run0 : Option (Grid 12) := box18909_2_gram174_run0Rows.map Grid.ofRows
private theorem box18909_2_gram174_run0_eq : (box18909_2_gram173_left.bind (run row18909Orientation.signs 17 0x42966453925363926391423163902130321061946593219360925491539143919051)) = box18909_2_gram174_run0 := by decide +kernel

private theorem box18909_2_gram174_run : box18909_2_gram173_left.bind (run row18909Orientation.signs 17 0x42966453925363926391423163902130321061946593219360925491539143919051) = box18909_2_gram174_run0 :=
  box18909_2_gram174_run0_eq

def box18909_2_gram174 : Tree 12 := .close 17 0x42966453925363926391423163902130321061946593219360925491539143919051
private theorem box18909_2_gram174_checked : box18909_2_gram174.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram173_left = true :=
  Tree.checkToFrom_close_eq box18909_2_gram174_run (by decide +kernel)

private def box18909_2_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_2_gram173_right.bind (run row18909Orientation.signs 14 0x42966453925363925491639143714231639032907194609243919051))).map Grid.toRows)
private def box18909_2_gram175_run0 : Option (Grid 12) := box18909_2_gram175_run0Rows.map Grid.ofRows
private theorem box18909_2_gram175_run0_eq : (box18909_2_gram173_right.bind (run row18909Orientation.signs 14 0x42966453925363925491639143714231639032907194609243919051)) = box18909_2_gram175_run0 := by decide +kernel

private theorem box18909_2_gram175_run : box18909_2_gram173_right.bind (run row18909Orientation.signs 14 0x42966453925363925491639143714231639032907194609243919051) = box18909_2_gram175_run0 :=
  box18909_2_gram175_run0_eq

def box18909_2_gram175 : Tree 12 := .close 14 0x42966453925363925491639143714231639032907194609243919051
private theorem box18909_2_gram175_checked : box18909_2_gram175.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram173_right = true :=
  Tree.checkToFrom_close_eq box18909_2_gram175_run (by decide +kernel)

def box18909_2_gram173 : Tree 12 := .split 4 0x6593639092539051 1 9 (121941821006333) box18909_2_gram174 box18909_2_gram175
private theorem box18909_2_gram173_checked : box18909_2_gram173.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram171_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram173_run box18909_2_gram173_left_eq box18909_2_gram173_right_eq box18909_2_gram174_checked box18909_2_gram175_checked

def box18909_2_gram171 : Tree 12 := .split 1 0x4391 5 9 (108098160388803) box18909_2_gram172 box18909_2_gram173
private theorem box18909_2_gram171_checked : box18909_2_gram171.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram165_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram171_run box18909_2_gram171_left_eq box18909_2_gram171_right_eq box18909_2_gram172_checked box18909_2_gram173_checked

def box18909_2_gram165 : Tree 12 := .split 8 0x61949174749143519174749154917194 3 9 (-39396362540815) box18909_2_gram166 box18909_2_gram171
private theorem box18909_2_gram165_checked : box18909_2_gram165.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram155_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram165_run box18909_2_gram165_left_eq box18909_2_gram165_right_eq box18909_2_gram166_checked box18909_2_gram171_checked

def box18909_2_gram155 : Tree 12 := .split 1 0x9051 1 9 (109390982763004) box18909_2_gram156 box18909_2_gram165
private theorem box18909_2_gram155_checked : box18909_2_gram155.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram145_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram155_run box18909_2_gram155_left_eq box18909_2_gram155_right_eq box18909_2_gram156_checked box18909_2_gram165_checked

def box18909_2_gram145 : Tree 12 := .split 0 0x0 5 9 (88802436326211) box18909_2_gram146 box18909_2_gram155
theorem box18909_2_gram145_checked : box18909_2_gram145.checkToFrom row18909Orientation.signs (fun _ => false) box18909_2_gram129_right = true :=
  Tree.checkToFrom_split_eq box18909_2_gram145_run box18909_2_gram145_left_eq box18909_2_gram145_right_eq box18909_2_gram146_checked box18909_2_gram155_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
