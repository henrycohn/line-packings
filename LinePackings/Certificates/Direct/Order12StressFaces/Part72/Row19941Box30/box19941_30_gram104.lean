module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram103_left.bind (run row19941Orientation.signs 3 0x708187b381b3))).map Grid.toRows)
private def box19941_30_gram104_run0 : Option (Grid 12) := box19941_30_gram104_run0Rows.map Grid.ofRows
private theorem box19941_30_gram104_run0_eq : (box19941_30_gram103_left.bind (run row19941Orientation.signs 3 0x708187b381b3)) = box19941_30_gram104_run0 := by decide +kernel

private theorem box19941_30_gram104_run : box19941_30_gram103_left.bind (run row19941Orientation.signs 3 0x708187b381b3) = box19941_30_gram104_run0 :=
  box19941_30_gram104_run0_eq

private def box19941_30_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram104_run0 0 0 1 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram104_left : Option (Grid 12) := box19941_30_gram104_leftRows.map Grid.ofRows
private theorem box19941_30_gram104_left_eq : splitChild? row19941Orientation.signs box19941_30_gram104_run0 0 0 1 11 (63558453405296) false = box19941_30_gram104_left := by decide +kernel

private def box19941_30_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram104_run0 0 0 1 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram104_right : Option (Grid 12) := box19941_30_gram104_rightRows.map Grid.ofRows
private theorem box19941_30_gram104_right_eq : splitChild? row19941Orientation.signs box19941_30_gram104_run0 0 0 1 11 (63558453405296) true = box19941_30_gram104_right := by decide +kernel

private def box19941_30_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram104_left.bind (run row19941Orientation.signs 4 0x65b2b671b251b731))).map Grid.toRows)
private def box19941_30_gram105_run0 : Option (Grid 12) := box19941_30_gram105_run0Rows.map Grid.ofRows
private theorem box19941_30_gram105_run0_eq : (box19941_30_gram104_left.bind (run row19941Orientation.signs 4 0x65b2b671b251b731)) = box19941_30_gram105_run0 := by decide +kernel

private theorem box19941_30_gram105_run : box19941_30_gram104_left.bind (run row19941Orientation.signs 4 0x65b2b671b251b731) = box19941_30_gram105_run0 :=
  box19941_30_gram105_run0_eq

private def box19941_30_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram105_run0 0 0 4 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram105_left : Option (Grid 12) := box19941_30_gram105_leftRows.map Grid.ofRows
private theorem box19941_30_gram105_left_eq : splitChild? row19941Orientation.signs box19941_30_gram105_run0 0 0 4 11 (63558453405296) false = box19941_30_gram105_left := by decide +kernel

private def box19941_30_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram105_run0 0 0 4 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram105_right : Option (Grid 12) := box19941_30_gram105_rightRows.map Grid.ofRows
private theorem box19941_30_gram105_right_eq : splitChild? row19941Orientation.signs box19941_30_gram105_run0 0 0 4 11 (63558453405296) true = box19941_30_gram105_right := by decide +kernel

private theorem box19941_30_gram106_run : box19941_30_gram105_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram105_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram105_left

private def box19941_30_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram105_left 0 0 1 11 (57944773163347) false).map Grid.toRows)
private def box19941_30_gram106_left : Option (Grid 12) := box19941_30_gram106_leftRows.map Grid.ofRows
private theorem box19941_30_gram106_left_eq : splitChild? row19941Orientation.signs box19941_30_gram105_left 0 0 1 11 (57944773163347) false = box19941_30_gram106_left := by decide +kernel

private def box19941_30_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram105_left 0 0 1 11 (57944773163347) true).map Grid.toRows)
private def box19941_30_gram106_right : Option (Grid 12) := box19941_30_gram106_rightRows.map Grid.ofRows
private theorem box19941_30_gram106_right_eq : splitChild? row19941Orientation.signs box19941_30_gram105_left 0 0 1 11 (57944773163347) true = box19941_30_gram106_right := by decide +kernel

private def box19941_30_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram106_left.bind (run row19941Orientation.signs 32 0x60b42153b652b671b25121306120321060b42153b67121306120321060b42153b652b67121306120605250b140b17031321071baa1b4b073215353b1b731b031))).map Grid.toRows)
private def box19941_30_gram107_run0 : Option (Grid 12) := box19941_30_gram107_run0Rows.map Grid.ofRows
private theorem box19941_30_gram107_run0_eq : (box19941_30_gram106_left.bind (run row19941Orientation.signs 32 0x60b42153b652b671b25121306120321060b42153b67121306120321060b42153b652b67121306120605250b140b17031321071baa1b4b073215353b1b731b031)) = box19941_30_gram107_run0 := by decide +kernel

private theorem box19941_30_gram107_run : box19941_30_gram106_left.bind (run row19941Orientation.signs 32 0x60b42153b652b671b25121306120321060b42153b67121306120321060b42153b652b67121306120605250b140b17031321071baa1b4b073215353b1b731b031) = box19941_30_gram107_run0 :=
  box19941_30_gram107_run0_eq

private def box19941_30_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram107_run0 0 0 3 11 (-136536296550635) false).map Grid.toRows)
private def box19941_30_gram107_left : Option (Grid 12) := box19941_30_gram107_leftRows.map Grid.ofRows
private theorem box19941_30_gram107_left_eq : splitChild? row19941Orientation.signs box19941_30_gram107_run0 0 0 3 11 (-136536296550635) false = box19941_30_gram107_left := by decide +kernel

private def box19941_30_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram107_run0 0 0 3 11 (-136536296550635) true).map Grid.toRows)
private def box19941_30_gram107_right : Option (Grid 12) := box19941_30_gram107_rightRows.map Grid.ofRows
private theorem box19941_30_gram107_right_eq : splitChild? row19941Orientation.signs box19941_30_gram107_run0 0 0 3 11 (-136536296550635) true = box19941_30_gram107_right := by decide +kernel

private def box19941_30_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram107_left.bind (run row19941Orientation.signs 32 0x321032b663b5b653b25321535362b6526532b671b25163b0213063206120321060b421535362b6526052653250b140b1b6716351b25121306120321071ba60b4b073215353b1b671b731b03121303210))).map Grid.toRows)
private def box19941_30_gram108_run0 : Option (Grid 12) := box19941_30_gram108_run0Rows.map Grid.ofRows
private theorem box19941_30_gram108_run0_eq : (box19941_30_gram107_left.bind (run row19941Orientation.signs 32 0x321032b663b5b653b25321535362b6526532b671b25163b0213063206120321060b421535362b6526052653250b140b1b6716351b25121306120321071ba60b4b073215353b1b671b731b03121303210)) = box19941_30_gram108_run0 := by decide +kernel

private def box19941_30_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram108_run0.bind (run row19941Orientation.signs 8 0x321032b663b5b653b25321535362b652))).map Grid.toRows)
private def box19941_30_gram108_run32 : Option (Grid 12) := box19941_30_gram108_run32Rows.map Grid.ofRows
private theorem box19941_30_gram108_run32_eq : (box19941_30_gram108_run0.bind (run row19941Orientation.signs 8 0x321032b663b5b653b25321535362b652)) = box19941_30_gram108_run32 := by decide +kernel

private theorem box19941_30_gram108_run : box19941_30_gram107_left.bind (run row19941Orientation.signs 40 0x321032b663b5b653b25321535362b6526532b671b25163b0213063206120321060b421535362b6526052653250b140b1b6716351b25121306120321071ba60b4b073215353b1b671b731b03121303210) = box19941_30_gram108_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x321032b663b5b653b25321535362b6526532b671b25163b0213063206120321060b421535362b6526052653250b140b1b6716351b25121306120321071ba60b4b073215353b1b671b731b03121303210 box19941_30_gram108_run0_eq (box19941_30_gram108_run32_eq)

def box19941_30_gram108 : Tree 12 := .close 40 0x321032b663b5b653b25321535362b6526532b671b25163b0213063206120321060b421535362b6526052653250b140b1b6716351b25121306120321071ba60b4b073215353b1b671b731b03121303210
private theorem box19941_30_gram108_checked : box19941_30_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram107_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram108_run (by decide +kernel)

private def box19941_30_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram107_right.bind (run row19941Orientation.signs 25 0xb860b640864060b4869460526532b671635184b064b061b080b3b6526052653263b150b140b1b671b251b031213061203210))).map Grid.toRows)
private def box19941_30_gram109_run0 : Option (Grid 12) := box19941_30_gram109_run0Rows.map Grid.ofRows
private theorem box19941_30_gram109_run0_eq : (box19941_30_gram107_right.bind (run row19941Orientation.signs 25 0xb860b640864060b4869460526532b671635184b064b061b080b3b6526052653263b150b140b1b671b251b031213061203210)) = box19941_30_gram109_run0 := by decide +kernel

private theorem box19941_30_gram109_run : box19941_30_gram107_right.bind (run row19941Orientation.signs 25 0xb860b640864060b4869460526532b671635184b064b061b080b3b6526052653263b150b140b1b671b251b031213061203210) = box19941_30_gram109_run0 :=
  box19941_30_gram109_run0_eq

def box19941_30_gram109 : Tree 12 := .close 25 0xb860b640864060b4869460526532b671635184b064b061b080b3b6526052653263b150b140b1b671b251b031213061203210
private theorem box19941_30_gram109_checked : box19941_30_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram107_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram109_run (by decide +kernel)

def box19941_30_gram107 : Tree 12 := .split 32 0x60b42153b652b671b25121306120321060b42153b67121306120321060b42153b652b67121306120605250b140b17031321071baa1b4b073215353b1b731b031 3 11 (-136536296550635) box19941_30_gram108 box19941_30_gram109
private theorem box19941_30_gram107_checked : box19941_30_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram106_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram107_run box19941_30_gram107_left_eq box19941_30_gram107_right_eq box19941_30_gram108_checked box19941_30_gram109_checked

private def box19941_30_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram106_right.bind (run row19941Orientation.signs 25 0x60526032325150212130321021535362213032102153536221303210215353622130321021536532213063203210215353b1))).map Grid.toRows)
private def box19941_30_gram110_run0 : Option (Grid 12) := box19941_30_gram110_run0Rows.map Grid.ofRows
private theorem box19941_30_gram110_run0_eq : (box19941_30_gram106_right.bind (run row19941Orientation.signs 25 0x60526032325150212130321021535362213032102153536221303210215353622130321021536532213063203210215353b1)) = box19941_30_gram110_run0 := by decide +kernel

private theorem box19941_30_gram110_run : box19941_30_gram106_right.bind (run row19941Orientation.signs 25 0x60526032325150212130321021535362213032102153536221303210215353622130321021536532213063203210215353b1) = box19941_30_gram110_run0 :=
  box19941_30_gram110_run0_eq

def box19941_30_gram110 : Tree 12 := .close 25 0x60526032325150212130321021535362213032102153536221303210215353622130321021536532213063203210215353b1
private theorem box19941_30_gram110_checked : box19941_30_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram106_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram110_run (by decide +kernel)

def box19941_30_gram106 : Tree 12 := .split 0 0x0 1 11 (57944773163347) box19941_30_gram107 box19941_30_gram110
private theorem box19941_30_gram106_checked : box19941_30_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram105_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram106_run box19941_30_gram106_left_eq box19941_30_gram106_right_eq box19941_30_gram107_checked box19941_30_gram110_checked

private def box19941_30_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram105_right.bind (run row19941Orientation.signs 2 0x71baa1b4))).map Grid.toRows)
private def box19941_30_gram111_run0 : Option (Grid 12) := box19941_30_gram111_run0Rows.map Grid.ofRows
private theorem box19941_30_gram111_run0_eq : (box19941_30_gram105_right.bind (run row19941Orientation.signs 2 0x71baa1b4)) = box19941_30_gram111_run0 := by decide +kernel

private theorem box19941_30_gram111_run : box19941_30_gram105_right.bind (run row19941Orientation.signs 2 0x71baa1b4) = box19941_30_gram111_run0 :=
  box19941_30_gram111_run0_eq

private def box19941_30_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram111_run0 0 0 1 11 (57944773163347) false).map Grid.toRows)
private def box19941_30_gram111_left : Option (Grid 12) := box19941_30_gram111_leftRows.map Grid.ofRows
private theorem box19941_30_gram111_left_eq : splitChild? row19941Orientation.signs box19941_30_gram111_run0 0 0 1 11 (57944773163347) false = box19941_30_gram111_left := by decide +kernel

private def box19941_30_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram111_run0 0 0 1 11 (57944773163347) true).map Grid.toRows)
private def box19941_30_gram111_right : Option (Grid 12) := box19941_30_gram111_rightRows.map Grid.ofRows
private theorem box19941_30_gram111_right_eq : splitChild? row19941Orientation.signs box19941_30_gram111_run0 0 0 1 11 (57944773163347) true = box19941_30_gram111_right := by decide +kernel

private def box19941_30_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram111_left.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_30_gram112_run0 : Option (Grid 12) := box19941_30_gram112_run0Rows.map Grid.ofRows
private theorem box19941_30_gram112_run0_eq : (box19941_30_gram111_left.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_30_gram112_run0 := by decide +kernel

private theorem box19941_30_gram112_run : box19941_30_gram111_left.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_30_gram112_run0 :=
  box19941_30_gram112_run0_eq

def box19941_30_gram112 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_30_gram112_checked : box19941_30_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram111_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram112_run (by decide +kernel)

private def box19941_30_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram111_right.bind (run row19941Orientation.signs 3 0xba71b7a1b731))).map Grid.toRows)
private def box19941_30_gram113_run0 : Option (Grid 12) := box19941_30_gram113_run0Rows.map Grid.ofRows
private theorem box19941_30_gram113_run0_eq : (box19941_30_gram111_right.bind (run row19941Orientation.signs 3 0xba71b7a1b731)) = box19941_30_gram113_run0 := by decide +kernel

private theorem box19941_30_gram113_run : box19941_30_gram111_right.bind (run row19941Orientation.signs 3 0xba71b7a1b731) = box19941_30_gram113_run0 :=
  box19941_30_gram113_run0_eq

def box19941_30_gram113 : Tree 12 := .close 3 0xba71b7a1b731
private theorem box19941_30_gram113_checked : box19941_30_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram111_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram113_run (by decide +kernel)

def box19941_30_gram111 : Tree 12 := .split 2 0x71baa1b4 1 11 (57944773163347) box19941_30_gram112 box19941_30_gram113
private theorem box19941_30_gram111_checked : box19941_30_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram105_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram111_run box19941_30_gram111_left_eq box19941_30_gram111_right_eq box19941_30_gram112_checked box19941_30_gram113_checked

def box19941_30_gram105 : Tree 12 := .split 4 0x65b2b671b251b731 4 11 (63558453405296) box19941_30_gram106 box19941_30_gram111
private theorem box19941_30_gram105_checked : box19941_30_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram104_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram105_run box19941_30_gram105_left_eq box19941_30_gram105_right_eq box19941_30_gram106_checked box19941_30_gram111_checked

private def box19941_30_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram104_right.bind (run row19941Orientation.signs 19 0x53625321213032102153536221303210215353626532213063203210215321303210215353b1))).map Grid.toRows)
private def box19941_30_gram114_run0 : Option (Grid 12) := box19941_30_gram114_run0Rows.map Grid.ofRows
private theorem box19941_30_gram114_run0_eq : (box19941_30_gram104_right.bind (run row19941Orientation.signs 19 0x53625321213032102153536221303210215353626532213063203210215321303210215353b1)) = box19941_30_gram114_run0 := by decide +kernel

private theorem box19941_30_gram114_run : box19941_30_gram104_right.bind (run row19941Orientation.signs 19 0x53625321213032102153536221303210215353626532213063203210215321303210215353b1) = box19941_30_gram114_run0 :=
  box19941_30_gram114_run0_eq

def box19941_30_gram114 : Tree 12 := .close 19 0x53625321213032102153536221303210215353626532213063203210215321303210215353b1
private theorem box19941_30_gram114_checked : box19941_30_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram104_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram114_run (by decide +kernel)

def box19941_30_gram104 : Tree 12 := .split 3 0x708187b381b3 1 11 (63558453405296) box19941_30_gram105 box19941_30_gram114
theorem box19941_30_gram104_checked : box19941_30_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram103_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram104_run box19941_30_gram104_left_eq box19941_30_gram104_right_eq box19941_30_gram105_checked box19941_30_gram114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
