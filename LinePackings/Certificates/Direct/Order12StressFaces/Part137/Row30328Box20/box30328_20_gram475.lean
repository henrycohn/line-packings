module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_20_gram475_run : box30328_20_gram419_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram419_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram419_right

private def box30328_20_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram419_right 0 0 0 7 (161851649837042) false).map Grid.toRows)
private def box30328_20_gram475_left : Option (Grid 12) := box30328_20_gram475_leftRows.map Grid.ofRows
private theorem box30328_20_gram475_left_eq : splitChild? row30328Orientation.signs box30328_20_gram419_right 0 0 0 7 (161851649837042) false = box30328_20_gram475_left := by decide +kernel

private def box30328_20_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram419_right 0 0 0 7 (161851649837042) true).map Grid.toRows)
private def box30328_20_gram475_right : Option (Grid 12) := box30328_20_gram475_rightRows.map Grid.ofRows
private theorem box30328_20_gram475_right_eq : splitChild? row30328Orientation.signs box30328_20_gram419_right 0 0 0 7 (161851649837042) true = box30328_20_gram475_right := by decide +kernel

private theorem box30328_20_gram476_run : box30328_20_gram475_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram475_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram475_left

private def box30328_20_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram475_left 0 0 5 7 (-165395113538820) false).map Grid.toRows)
private def box30328_20_gram476_left : Option (Grid 12) := box30328_20_gram476_leftRows.map Grid.ofRows
private theorem box30328_20_gram476_left_eq : splitChild? row30328Orientation.signs box30328_20_gram475_left 0 0 5 7 (-165395113538820) false = box30328_20_gram476_left := by decide +kernel

private def box30328_20_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram475_left 0 0 5 7 (-165395113538820) true).map Grid.toRows)
private def box30328_20_gram476_right : Option (Grid 12) := box30328_20_gram476_rightRows.map Grid.ofRows
private theorem box30328_20_gram476_right_eq : splitChild? row30328Orientation.signs box30328_20_gram475_left 0 0 5 7 (-165395113538820) true = box30328_20_gram476_right := by decide +kernel

private def box30328_20_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram476_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram477_run0 : Option (Grid 12) := box30328_20_gram477_run0Rows.map Grid.ofRows
private theorem box30328_20_gram477_run0_eq : (box30328_20_gram476_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram477_run0 := by decide +kernel

private theorem box30328_20_gram477_run : box30328_20_gram476_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram477_run0 :=
  box30328_20_gram477_run0_eq

def box30328_20_gram477 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram477_checked : box30328_20_gram477.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram476_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram477_run (by decide +kernel)

private def box30328_20_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram476_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_20_gram478_run0 : Option (Grid 12) := box30328_20_gram478_run0Rows.map Grid.ofRows
private theorem box30328_20_gram478_run0_eq : (box30328_20_gram476_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_20_gram478_run0 := by decide +kernel

private theorem box30328_20_gram478_run : box30328_20_gram476_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_20_gram478_run0 :=
  box30328_20_gram478_run0_eq

private def box30328_20_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram478_run0 0 0 0 5 (184759304999174) false).map Grid.toRows)
private def box30328_20_gram478_left : Option (Grid 12) := box30328_20_gram478_leftRows.map Grid.ofRows
private theorem box30328_20_gram478_left_eq : splitChild? row30328Orientation.signs box30328_20_gram478_run0 0 0 0 5 (184759304999174) false = box30328_20_gram478_left := by decide +kernel

private def box30328_20_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram478_run0 0 0 0 5 (184759304999174) true).map Grid.toRows)
private def box30328_20_gram478_right : Option (Grid 12) := box30328_20_gram478_rightRows.map Grid.ofRows
private theorem box30328_20_gram478_right_eq : splitChild? row30328Orientation.signs box30328_20_gram478_run0 0 0 0 5 (184759304999174) true = box30328_20_gram478_right := by decide +kernel

private def box30328_20_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram478_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_20_gram479_run0 : Option (Grid 12) := box30328_20_gram479_run0Rows.map Grid.ofRows
private theorem box30328_20_gram479_run0_eq : (box30328_20_gram478_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_20_gram479_run0 := by decide +kernel

private theorem box30328_20_gram479_run : box30328_20_gram478_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_20_gram479_run0 :=
  box30328_20_gram479_run0_eq

private def box30328_20_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram479_run0 0 0 0 7 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram479_left : Option (Grid 12) := box30328_20_gram479_leftRows.map Grid.ofRows
private theorem box30328_20_gram479_left_eq : splitChild? row30328Orientation.signs box30328_20_gram479_run0 0 0 0 7 (138943994674910) false = box30328_20_gram479_left := by decide +kernel

private def box30328_20_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram479_run0 0 0 0 7 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram479_right : Option (Grid 12) := box30328_20_gram479_rightRows.map Grid.ofRows
private theorem box30328_20_gram479_right_eq : splitChild? row30328Orientation.signs box30328_20_gram479_run0 0 0 0 7 (138943994674910) true = box30328_20_gram479_right := by decide +kernel

private def box30328_20_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram479_left.bind (run row30328Orientation.signs 8 0xa37272a03270a0b572a0b0a7a0b5b0a5))).map Grid.toRows)
private def box30328_20_gram480_run0 : Option (Grid 12) := box30328_20_gram480_run0Rows.map Grid.ofRows
private theorem box30328_20_gram480_run0_eq : (box30328_20_gram479_left.bind (run row30328Orientation.signs 8 0xa37272a03270a0b572a0b0a7a0b5b0a5)) = box30328_20_gram480_run0 := by decide +kernel

private theorem box30328_20_gram480_run : box30328_20_gram479_left.bind (run row30328Orientation.signs 8 0xa37272a03270a0b572a0b0a7a0b5b0a5) = box30328_20_gram480_run0 :=
  box30328_20_gram480_run0_eq

private def box30328_20_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram480_run0 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram480_left : Option (Grid 12) := box30328_20_gram480_leftRows.map Grid.ofRows
private theorem box30328_20_gram480_left_eq : splitChild? row30328Orientation.signs box30328_20_gram480_run0 0 0 5 7 (-144259190227577) false = box30328_20_gram480_left := by decide +kernel

private def box30328_20_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram480_run0 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram480_right : Option (Grid 12) := box30328_20_gram480_rightRows.map Grid.ofRows
private theorem box30328_20_gram480_right_eq : splitChild? row30328Orientation.signs box30328_20_gram480_run0 0 0 5 7 (-144259190227577) true = box30328_20_gram480_right := by decide +kernel

private def box30328_20_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram480_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram481_run0 : Option (Grid 12) := box30328_20_gram481_run0Rows.map Grid.ofRows
private theorem box30328_20_gram481_run0_eq : (box30328_20_gram480_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram481_run0 := by decide +kernel

private theorem box30328_20_gram481_run : box30328_20_gram480_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram481_run0 :=
  box30328_20_gram481_run0_eq

def box30328_20_gram481 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram481_checked : box30328_20_gram481.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram480_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram481_run (by decide +kernel)

private def box30328_20_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram480_right.bind (run row30328Orientation.signs 32 0x76535382637253627632653263b853b76587b38782b68675876582538732653232a08730652063b853a782b68673807360738253b3a26572a3726372805287b072a032a08230531063b853a782b6a2b5a0b5b0a58673b3a2a37263723172b052805287b0b2a072a032a0823063b882b6a2b5a0b571a586738073b3a2a3726372a172b05287b0b2a072a032a0713063b8a2b5a0b5b0a58073b3a2a3723172b05287b086a0b2a072a032a071303120a8b7a2b5a0b571a5b0a58073a672a3726072b052a8b087b0a1b0b2a072a032a0a2b5a0b5b0a58073a372b05287b0b2a072a032a0b3a7b0a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_20_gram482_run0 : Option (Grid 12) := box30328_20_gram482_run0Rows.map Grid.ofRows
private theorem box30328_20_gram482_run0_eq : (box30328_20_gram480_right.bind (run row30328Orientation.signs 32 0x76535382637253627632653263b853b76587b38782b68675876582538732653232a08730652063b853a782b68673807360738253b3a26572a3726372805287b072a032a08230531063b853a782b6a2b5a0b5b0a58673b3a2a37263723172b052805287b0b2a072a032a0823063b882b6a2b5a0b571a586738073b3a2a3726372a172b05287b0b2a072a032a0713063b8a2b5a0b5b0a58073b3a2a3723172b05287b086a0b2a072a032a071303120a8b7a2b5a0b571a5b0a58073a672a3726072b052a8b087b0a1b0b2a072a032a0a2b5a0b5b0a58073a372b05287b0b2a072a032a0b3a7b0a7a0b5b0a5ba75)) = box30328_20_gram482_run0 := by decide +kernel

private def box30328_20_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram482_run0.bind (run row30328Orientation.signs 32 0x76535382637253627632653263b853b76587b38782b68675876582538732653232a08730652063b853a782b68673807360738253b3a26572a3726372805287b072a032a08230531063b853a782b6a2b5a0b5b0a58673b3a2a37263723172b052805287b0b2a072a032a0823063b882b6a2b5a0b571a586738073b3a2a3726372a172b05287b0b2a072a032a0713063b8a2b5a0b5b0a58073b3a2a3723172b05287b086a0b2a072a032a07130))).map Grid.toRows)
private def box30328_20_gram482_run32 : Option (Grid 12) := box30328_20_gram482_run32Rows.map Grid.ofRows
private theorem box30328_20_gram482_run32_eq : (box30328_20_gram482_run0.bind (run row30328Orientation.signs 32 0x76535382637253627632653263b853b76587b38782b68675876582538732653232a08730652063b853a782b68673807360738253b3a26572a3726372805287b072a032a08230531063b853a782b6a2b5a0b5b0a58673b3a2a37263723172b052805287b0b2a072a032a0823063b882b6a2b5a0b571a586738073b3a2a3726372a172b05287b0b2a072a032a0713063b8a2b5a0b5b0a58073b3a2a3723172b05287b086a0b2a072a032a07130)) = box30328_20_gram482_run32 := by decide +kernel

private def box30328_20_gram482_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram482_run32.bind (run row30328Orientation.signs 32 0x76535382637253627632653263b853b76587b38782b68675876582538732653232a08730652063b853a782b68673807360738253b3a26572a3726372805287b072a032a08230531063b853a782b6a2b5a0b5b0a58673b3a2a37263723172b052805287b0b2a072a032a08230))).map Grid.toRows)
private def box30328_20_gram482_run64 : Option (Grid 12) := box30328_20_gram482_run64Rows.map Grid.ofRows
private theorem box30328_20_gram482_run64_eq : (box30328_20_gram482_run32.bind (run row30328Orientation.signs 32 0x76535382637253627632653263b853b76587b38782b68675876582538732653232a08730652063b853a782b68673807360738253b3a26572a3726372805287b072a032a08230531063b853a782b6a2b5a0b5b0a58673b3a2a37263723172b052805287b0b2a072a032a08230)) = box30328_20_gram482_run64 := by decide +kernel

private def box30328_20_gram482_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram482_run64.bind (run row30328Orientation.signs 22 0x76535382637253627632653263b853b76587b38782b68675876582538732653232a08730652063b853a782b6))).map Grid.toRows)
private def box30328_20_gram482_run96 : Option (Grid 12) := box30328_20_gram482_run96Rows.map Grid.ofRows
private theorem box30328_20_gram482_run96_eq : (box30328_20_gram482_run64.bind (run row30328Orientation.signs 22 0x76535382637253627632653263b853b76587b38782b68675876582538732653232a08730652063b853a782b6)) = box30328_20_gram482_run96 := by decide +kernel

private theorem box30328_20_gram482_run : box30328_20_gram480_right.bind (run row30328Orientation.signs 118 0x76535382637253627632653263b853b76587b38782b68675876582538732653232a08730652063b853a782b68673807360738253b3a26572a3726372805287b072a032a08230531063b853a782b6a2b5a0b5b0a58673b3a2a37263723172b052805287b0b2a072a032a0823063b882b6a2b5a0b571a586738073b3a2a3726372a172b05287b0b2a072a032a0713063b8a2b5a0b5b0a58073b3a2a3723172b05287b086a0b2a072a032a071303120a8b7a2b5a0b571a5b0a58073a672a3726072b052a8b087b0a1b0b2a072a032a0a2b5a0b5b0a58073a372b05287b0b2a072a032a0b3a7b0a7a0b5b0a5ba75) = box30328_20_gram482_run96 :=
  run_from_eq row30328Orientation.signs 32 86 0x76535382637253627632653263b853b76587b38782b68675876582538732653232a08730652063b853a782b68673807360738253b3a26572a3726372805287b072a032a08230531063b853a782b6a2b5a0b5b0a58673b3a2a37263723172b052805287b0b2a072a032a0823063b882b6a2b5a0b571a586738073b3a2a3726372a172b05287b0b2a072a032a0713063b8a2b5a0b5b0a58073b3a2a3723172b05287b086a0b2a072a032a071303120a8b7a2b5a0b571a5b0a58073a672a3726072b052a8b087b0a1b0b2a072a032a0a2b5a0b5b0a58073a372b05287b0b2a072a032a0b3a7b0a7a0b5b0a5ba75 box30328_20_gram482_run0_eq (run_from_eq row30328Orientation.signs 32 54 0x76535382637253627632653263b853b76587b38782b68675876582538732653232a08730652063b853a782b68673807360738253b3a26572a3726372805287b072a032a08230531063b853a782b6a2b5a0b5b0a58673b3a2a37263723172b052805287b0b2a072a032a0823063b882b6a2b5a0b571a586738073b3a2a3726372a172b05287b0b2a072a032a0713063b8a2b5a0b5b0a58073b3a2a3723172b05287b086a0b2a072a032a07130 box30328_20_gram482_run32_eq (run_from_eq row30328Orientation.signs 32 22 0x76535382637253627632653263b853b76587b38782b68675876582538732653232a08730652063b853a782b68673807360738253b3a26572a3726372805287b072a032a08230531063b853a782b6a2b5a0b5b0a58673b3a2a37263723172b052805287b0b2a072a032a08230 box30328_20_gram482_run64_eq (box30328_20_gram482_run96_eq)))

def box30328_20_gram482 : Tree 12 := .close 118 0x76535382637253627632653263b853b76587b38782b68675876582538732653232a08730652063b853a782b68673807360738253b3a26572a3726372805287b072a032a08230531063b853a782b6a2b5a0b5b0a58673b3a2a37263723172b052805287b0b2a072a032a0823063b882b6a2b5a0b571a586738073b3a2a3726372a172b05287b0b2a072a032a0713063b8a2b5a0b5b0a58073b3a2a3723172b05287b086a0b2a072a032a071303120a8b7a2b5a0b571a5b0a58073a672a3726072b052a8b087b0a1b0b2a072a032a0a2b5a0b5b0a58073a372b05287b0b2a072a032a0b3a7b0a7a0b5b0a5ba75
private theorem box30328_20_gram482_checked : box30328_20_gram482.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram480_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram482_run (by decide +kernel)

def box30328_20_gram480 : Tree 12 := .split 8 0xa37272a03270a0b572a0b0a7a0b5b0a5 5 7 (-144259190227577) box30328_20_gram481 box30328_20_gram482
private theorem box30328_20_gram480_checked : box30328_20_gram480.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram479_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram480_run box30328_20_gram480_left_eq box30328_20_gram480_right_eq box30328_20_gram481_checked box30328_20_gram482_checked

private def box30328_20_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram479_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram483_run0 : Option (Grid 12) := box30328_20_gram483_run0Rows.map Grid.ofRows
private theorem box30328_20_gram483_run0_eq : (box30328_20_gram479_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram483_run0 := by decide +kernel

private theorem box30328_20_gram483_run : box30328_20_gram479_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram483_run0 :=
  box30328_20_gram483_run0_eq

def box30328_20_gram483 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram483_checked : box30328_20_gram483.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram479_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram483_run (by decide +kernel)

def box30328_20_gram479 : Tree 12 := .split 1 0x2150 0 7 (138943994674910) box30328_20_gram480 box30328_20_gram483
private theorem box30328_20_gram479_checked : box30328_20_gram479.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram478_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram479_run box30328_20_gram479_left_eq box30328_20_gram479_right_eq box30328_20_gram480_checked box30328_20_gram483_checked

private def box30328_20_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram478_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram484_run0 : Option (Grid 12) := box30328_20_gram484_run0Rows.map Grid.ofRows
private theorem box30328_20_gram484_run0_eq : (box30328_20_gram478_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram484_run0 := by decide +kernel

private theorem box30328_20_gram484_run : box30328_20_gram478_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram484_run0 :=
  box30328_20_gram484_run0_eq

def box30328_20_gram484 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram484_checked : box30328_20_gram484.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram478_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram484_run (by decide +kernel)

def box30328_20_gram478 : Tree 12 := .split 1 0xba75 0 5 (184759304999174) box30328_20_gram479 box30328_20_gram484
private theorem box30328_20_gram478_checked : box30328_20_gram478.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram476_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram478_run box30328_20_gram478_left_eq box30328_20_gram478_right_eq box30328_20_gram479_checked box30328_20_gram484_checked

def box30328_20_gram476 : Tree 12 := .split 0 0x0 5 7 (-165395113538820) box30328_20_gram477 box30328_20_gram478
private theorem box30328_20_gram476_checked : box30328_20_gram476.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram475_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram476_run box30328_20_gram476_left_eq box30328_20_gram476_right_eq box30328_20_gram477_checked box30328_20_gram478_checked

private def box30328_20_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram475_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram485_run0 : Option (Grid 12) := box30328_20_gram485_run0Rows.map Grid.ofRows
private theorem box30328_20_gram485_run0_eq : (box30328_20_gram475_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram485_run0 := by decide +kernel

private theorem box30328_20_gram485_run : box30328_20_gram475_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram485_run0 :=
  box30328_20_gram485_run0_eq

def box30328_20_gram485 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram485_checked : box30328_20_gram485.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram475_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram485_run (by decide +kernel)

def box30328_20_gram475 : Tree 12 := .split 0 0x0 0 7 (161851649837042) box30328_20_gram476 box30328_20_gram485
theorem box30328_20_gram475_checked : box30328_20_gram475.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram419_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram475_run box30328_20_gram475_left_eq box30328_20_gram475_right_eq box30328_20_gram476_checked box30328_20_gram485_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
