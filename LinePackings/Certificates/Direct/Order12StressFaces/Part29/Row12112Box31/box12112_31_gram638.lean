module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_31_gram638_run : box12112_31_gram637_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram637_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram637_left

private def box12112_31_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram637_left 0 0 2 3 (77549299592455) false).map Grid.toRows)
private def box12112_31_gram638_left : Option (Grid 12) := box12112_31_gram638_leftRows.map Grid.ofRows
private theorem box12112_31_gram638_left_eq : splitChild? row12112Orientation.signs box12112_31_gram637_left 0 0 2 3 (77549299592455) false = box12112_31_gram638_left := by decide +kernel

private def box12112_31_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram637_left 0 0 2 3 (77549299592455) true).map Grid.toRows)
private def box12112_31_gram638_right : Option (Grid 12) := box12112_31_gram638_rightRows.map Grid.ofRows
private theorem box12112_31_gram638_right_eq : splitChild? row12112Orientation.signs box12112_31_gram637_left 0 0 2 3 (77549299592455) true = box12112_31_gram638_right := by decide +kernel

private def box12112_31_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram638_left.bind (run row12112Orientation.signs 4 0x5162653261322130))).map Grid.toRows)
private def box12112_31_gram639_run0 : Option (Grid 12) := box12112_31_gram639_run0Rows.map Grid.ofRows
private theorem box12112_31_gram639_run0_eq : (box12112_31_gram638_left.bind (run row12112Orientation.signs 4 0x5162653261322130)) = box12112_31_gram639_run0 := by decide +kernel

private theorem box12112_31_gram639_run : box12112_31_gram638_left.bind (run row12112Orientation.signs 4 0x5162653261322130) = box12112_31_gram639_run0 :=
  box12112_31_gram639_run0_eq

private def box12112_31_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram639_run0 0 0 3 6 (10520234941155) false).map Grid.toRows)
private def box12112_31_gram639_left : Option (Grid 12) := box12112_31_gram639_leftRows.map Grid.ofRows
private theorem box12112_31_gram639_left_eq : splitChild? row12112Orientation.signs box12112_31_gram639_run0 0 0 3 6 (10520234941155) false = box12112_31_gram639_left := by decide +kernel

private def box12112_31_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram639_run0 0 0 3 6 (10520234941155) true).map Grid.toRows)
private def box12112_31_gram639_right : Option (Grid 12) := box12112_31_gram639_rightRows.map Grid.ofRows
private theorem box12112_31_gram639_right_eq : splitChild? row12112Orientation.signs box12112_31_gram639_run0 0 0 3 6 (10520234941155) true = box12112_31_gram639_right := by decide +kernel

private def box12112_31_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram639_left.bind (run row12112Orientation.signs 2 0x7263b163))).map Grid.toRows)
private def box12112_31_gram640_run0 : Option (Grid 12) := box12112_31_gram640_run0Rows.map Grid.ofRows
private theorem box12112_31_gram640_run0_eq : (box12112_31_gram639_left.bind (run row12112Orientation.signs 2 0x7263b163)) = box12112_31_gram640_run0 := by decide +kernel

private theorem box12112_31_gram640_run : box12112_31_gram639_left.bind (run row12112Orientation.signs 2 0x7263b163) = box12112_31_gram640_run0 :=
  box12112_31_gram640_run0_eq

private def box12112_31_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram640_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram640_left : Option (Grid 12) := box12112_31_gram640_leftRows.map Grid.ofRows
private theorem box12112_31_gram640_left_eq : splitChild? row12112Orientation.signs box12112_31_gram640_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram640_left := by decide +kernel

private def box12112_31_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram640_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram640_right : Option (Grid 12) := box12112_31_gram640_rightRows.map Grid.ofRows
private theorem box12112_31_gram640_right_eq : splitChild? row12112Orientation.signs box12112_31_gram640_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram640_right := by decide +kernel

private def box12112_31_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram640_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_31_gram641_run0 : Option (Grid 12) := box12112_31_gram641_run0Rows.map Grid.ofRows
private theorem box12112_31_gram641_run0_eq : (box12112_31_gram640_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_31_gram641_run0 := by decide +kernel

private theorem box12112_31_gram641_run : box12112_31_gram640_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_31_gram641_run0 :=
  box12112_31_gram641_run0_eq

private def box12112_31_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram641_run0 0 0 2 3 (69695433681711) false).map Grid.toRows)
private def box12112_31_gram641_left : Option (Grid 12) := box12112_31_gram641_leftRows.map Grid.ofRows
private theorem box12112_31_gram641_left_eq : splitChild? row12112Orientation.signs box12112_31_gram641_run0 0 0 2 3 (69695433681711) false = box12112_31_gram641_left := by decide +kernel

private def box12112_31_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram641_run0 0 0 2 3 (69695433681711) true).map Grid.toRows)
private def box12112_31_gram641_right : Option (Grid 12) := box12112_31_gram641_rightRows.map Grid.ofRows
private theorem box12112_31_gram641_right_eq : splitChild? row12112Orientation.signs box12112_31_gram641_run0 0 0 2 3 (69695433681711) true = box12112_31_gram641_right := by decide +kernel

private def box12112_31_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram641_left.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5a1949183b563a182b372b17293629271a251a8b5a1949183b873b563b263b3729362b263b3729271b263b37265328132713251327283b2635382815251322130))).map Grid.toRows)
private def box12112_31_gram642_run0 : Option (Grid 12) := box12112_31_gram642_run0Rows.map Grid.ofRows
private theorem box12112_31_gram642_run0_eq : (box12112_31_gram641_left.bind (run row12112Orientation.signs 32 0x81528132825151bab1a5a1949183b563a182b372b17293629271a251a8b5a1949183b873b563b263b3729362b263b3729271b263b37265328132713251327283b2635382815251322130)) = box12112_31_gram642_run0 := by decide +kernel

private def box12112_31_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram642_run0.bind (run row12112Orientation.signs 5 0x81528132825151bab1a5))).map Grid.toRows)
private def box12112_31_gram642_run32 : Option (Grid 12) := box12112_31_gram642_run32Rows.map Grid.ofRows
private theorem box12112_31_gram642_run32_eq : (box12112_31_gram642_run0.bind (run row12112Orientation.signs 5 0x81528132825151bab1a5)) = box12112_31_gram642_run32 := by decide +kernel

private theorem box12112_31_gram642_run : box12112_31_gram641_left.bind (run row12112Orientation.signs 37 0x81528132825151bab1a5a1949183b563a182b372b17293629271a251a8b5a1949183b873b563b263b3729362b263b3729271b263b37265328132713251327283b2635382815251322130) = box12112_31_gram642_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x81528132825151bab1a5a1949183b563a182b372b17293629271a251a8b5a1949183b873b563b263b3729362b263b3729271b263b37265328132713251327283b2635382815251322130 box12112_31_gram642_run0_eq (box12112_31_gram642_run32_eq)

def box12112_31_gram642 : Tree 12 := .close 37 0x81528132825151bab1a5a1949183b563a182b372b17293629271a251a8b5a1949183b873b563b263b3729362b263b3729271b263b37265328132713251327283b2635382815251322130
private theorem box12112_31_gram642_checked : box12112_31_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram641_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram642_run (by decide +kernel)

private def box12112_31_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram641_right.bind (run row12112Orientation.signs 19 0x8690907191837063936276329271728391837183936290628652815281325132603292712130))).map Grid.toRows)
private def box12112_31_gram643_run0 : Option (Grid 12) := box12112_31_gram643_run0Rows.map Grid.ofRows
private theorem box12112_31_gram643_run0_eq : (box12112_31_gram641_right.bind (run row12112Orientation.signs 19 0x8690907191837063936276329271728391837183936290628652815281325132603292712130)) = box12112_31_gram643_run0 := by decide +kernel

private theorem box12112_31_gram643_run : box12112_31_gram641_right.bind (run row12112Orientation.signs 19 0x8690907191837063936276329271728391837183936290628652815281325132603292712130) = box12112_31_gram643_run0 :=
  box12112_31_gram643_run0_eq

private def box12112_31_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram643_run0 0 0 3 6 (4662040155617) false).map Grid.toRows)
private def box12112_31_gram643_left : Option (Grid 12) := box12112_31_gram643_leftRows.map Grid.ofRows
private theorem box12112_31_gram643_left_eq : splitChild? row12112Orientation.signs box12112_31_gram643_run0 0 0 3 6 (4662040155617) false = box12112_31_gram643_left := by decide +kernel

private def box12112_31_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram643_run0 0 0 3 6 (4662040155617) true).map Grid.toRows)
private def box12112_31_gram643_right : Option (Grid 12) := box12112_31_gram643_rightRows.map Grid.ofRows
private theorem box12112_31_gram643_right_eq : splitChild? row12112Orientation.signs box12112_31_gram643_run0 0 0 3 6 (4662040155617) true = box12112_31_gram643_right := by decide +kernel

private def box12112_31_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram643_left.bind (run row12112Orientation.signs 32 0x84918461869081969086918380639362906281329071869092869183718381638063706393629062863292719071869092867683918371838163706393628632763261326032))).map Grid.toRows)
private def box12112_31_gram644_run0 : Option (Grid 12) := box12112_31_gram644_run0Rows.map Grid.ofRows
private theorem box12112_31_gram644_run0_eq : (box12112_31_gram643_left.bind (run row12112Orientation.signs 32 0x84918461869081969086918380639362906281329071869092869183718381638063706393629062863292719071869092867683918371838163706393628632763261326032)) = box12112_31_gram644_run0 := by decide +kernel

private def box12112_31_gram644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram644_run0.bind (run row12112Orientation.signs 3 0x849184618690))).map Grid.toRows)
private def box12112_31_gram644_run32 : Option (Grid 12) := box12112_31_gram644_run32Rows.map Grid.ofRows
private theorem box12112_31_gram644_run32_eq : (box12112_31_gram644_run0.bind (run row12112Orientation.signs 3 0x849184618690)) = box12112_31_gram644_run32 := by decide +kernel

private theorem box12112_31_gram644_run : box12112_31_gram643_left.bind (run row12112Orientation.signs 35 0x84918461869081969086918380639362906281329071869092869183718381638063706393629062863292719071869092867683918371838163706393628632763261326032) = box12112_31_gram644_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x84918461869081969086918380639362906281329071869092869183718381638063706393629062863292719071869092867683918371838163706393628632763261326032 box12112_31_gram644_run0_eq (box12112_31_gram644_run32_eq)

def box12112_31_gram644 : Tree 12 := .close 35 0x84918461869081969086918380639362906281329071869092869183718381638063706393629062863292719071869092867683918371838163706393628632763261326032
private theorem box12112_31_gram644_checked : box12112_31_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram643_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram644_run (by decide +kernel)

private def box12112_31_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram643_right.bind (run row12112Orientation.signs 25 0x8641869081969086806384919071869090869183936290628132927190719286718381638063863286909071706361326032))).map Grid.toRows)
private def box12112_31_gram645_run0 : Option (Grid 12) := box12112_31_gram645_run0Rows.map Grid.ofRows
private theorem box12112_31_gram645_run0_eq : (box12112_31_gram643_right.bind (run row12112Orientation.signs 25 0x8641869081969086806384919071869090869183936290628132927190719286718381638063863286909071706361326032)) = box12112_31_gram645_run0 := by decide +kernel

private theorem box12112_31_gram645_run : box12112_31_gram643_right.bind (run row12112Orientation.signs 25 0x8641869081969086806384919071869090869183936290628132927190719286718381638063863286909071706361326032) = box12112_31_gram645_run0 :=
  box12112_31_gram645_run0_eq

def box12112_31_gram645 : Tree 12 := .close 25 0x8641869081969086806384919071869090869183936290628132927190719286718381638063863286909071706361326032
private theorem box12112_31_gram645_checked : box12112_31_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram643_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram645_run (by decide +kernel)

def box12112_31_gram643 : Tree 12 := .split 19 0x8690907191837063936276329271728391837183936290628652815281325132603292712130 3 6 (4662040155617) box12112_31_gram644 box12112_31_gram645
private theorem box12112_31_gram643_checked : box12112_31_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram641_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram643_run box12112_31_gram643_left_eq box12112_31_gram643_right_eq box12112_31_gram644_checked box12112_31_gram645_checked

def box12112_31_gram641 : Tree 12 := .split 1 0x7283 2 3 (69695433681711) box12112_31_gram642 box12112_31_gram643
private theorem box12112_31_gram641_checked : box12112_31_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram640_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram641_run box12112_31_gram641_left_eq box12112_31_gram641_right_eq box12112_31_gram642_checked box12112_31_gram643_checked

private def box12112_31_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram640_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b376816386327632768372838652))).map Grid.toRows)
private def box12112_31_gram646_run0 : Option (Grid 12) := box12112_31_gram646_run0Rows.map Grid.ofRows
private theorem box12112_31_gram646_run0_eq : (box12112_31_gram640_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b376816386327632768372838652)) = box12112_31_gram646_run0 := by decide +kernel

private theorem box12112_31_gram646_run : box12112_31_gram640_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b376816386327632768372838652) = box12112_31_gram646_run0 :=
  box12112_31_gram646_run0_eq

private def box12112_31_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram646_run0 0 0 2 3 (69695433681711) false).map Grid.toRows)
private def box12112_31_gram646_left : Option (Grid 12) := box12112_31_gram646_leftRows.map Grid.ofRows
private theorem box12112_31_gram646_left_eq : splitChild? row12112Orientation.signs box12112_31_gram646_run0 0 0 2 3 (69695433681711) false = box12112_31_gram646_left := by decide +kernel

private def box12112_31_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram646_run0 0 0 2 3 (69695433681711) true).map Grid.toRows)
private def box12112_31_gram646_right : Option (Grid 12) := box12112_31_gram646_rightRows.map Grid.ofRows
private theorem box12112_31_gram646_right_eq : splitChild? row12112Orientation.signs box12112_31_gram646_run0 0 0 2 3 (69695433681711) true = box12112_31_gram646_right := by decide +kernel

private def box12112_31_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram646_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153829182863281326132))).map Grid.toRows)
private def box12112_31_gram647_run0 : Option (Grid 12) := box12112_31_gram647_run0Rows.map Grid.ofRows
private theorem box12112_31_gram647_run0_eq : (box12112_31_gram646_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153829182863281326132)) = box12112_31_gram647_run0 := by decide +kernel

private theorem box12112_31_gram647_run : box12112_31_gram646_left.bind (run row12112Orientation.signs 11 0x61949184648384534381846153829182863281326132) = box12112_31_gram647_run0 :=
  box12112_31_gram647_run0_eq

def box12112_31_gram647 : Tree 12 := .close 11 0x61949184648384534381846153829182863281326132
private theorem box12112_31_gram647_checked : box12112_31_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram646_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram647_run (by decide +kernel)

private def box12112_31_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram646_right.bind (run row12112Orientation.signs 32 0x84318421432142a5a2535461425151ba5496a3b5b5639582a182b372b1329271a251a3b6a8b5b873b863b563b263a653b3726532a1947283b263538291825182b3728132613251322130))).map Grid.toRows)
private def box12112_31_gram648_run0 : Option (Grid 12) := box12112_31_gram648_run0Rows.map Grid.ofRows
private theorem box12112_31_gram648_run0_eq : (box12112_31_gram646_right.bind (run row12112Orientation.signs 32 0x84318421432142a5a2535461425151ba5496a3b5b5639582a182b372b1329271a251a3b6a8b5b873b863b563b263a653b3726532a1947283b263538291825182b3728132613251322130)) = box12112_31_gram648_run0 := by decide +kernel

private def box12112_31_gram648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram648_run0.bind (run row12112Orientation.signs 5 0x84318421432142a5a253))).map Grid.toRows)
private def box12112_31_gram648_run32 : Option (Grid 12) := box12112_31_gram648_run32Rows.map Grid.ofRows
private theorem box12112_31_gram648_run32_eq : (box12112_31_gram648_run0.bind (run row12112Orientation.signs 5 0x84318421432142a5a253)) = box12112_31_gram648_run32 := by decide +kernel

private theorem box12112_31_gram648_run : box12112_31_gram646_right.bind (run row12112Orientation.signs 37 0x84318421432142a5a2535461425151ba5496a3b5b5639582a182b372b1329271a251a3b6a8b5b873b863b563b263a653b3726532a1947283b263538291825182b3728132613251322130) = box12112_31_gram648_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x84318421432142a5a2535461425151ba5496a3b5b5639582a182b372b1329271a251a3b6a8b5b873b863b563b263a653b3726532a1947283b263538291825182b3728132613251322130 box12112_31_gram648_run0_eq (box12112_31_gram648_run32_eq)

def box12112_31_gram648 : Tree 12 := .close 37 0x84318421432142a5a2535461425151ba5496a3b5b5639582a182b372b1329271a251a3b6a8b5b873b863b563b263a653b3726532a1947283b263538291825182b3728132613251322130
private theorem box12112_31_gram648_checked : box12112_31_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram646_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram648_run (by decide +kernel)

def box12112_31_gram646 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b376816386327632768372838652 2 3 (69695433681711) box12112_31_gram647 box12112_31_gram648
private theorem box12112_31_gram646_checked : box12112_31_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram640_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram646_run box12112_31_gram646_left_eq box12112_31_gram646_right_eq box12112_31_gram647_checked box12112_31_gram648_checked

def box12112_31_gram640 : Tree 12 := .split 2 0x7263b163 2 8 (-108857933793625) box12112_31_gram641 box12112_31_gram646
private theorem box12112_31_gram640_checked : box12112_31_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram639_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram640_run box12112_31_gram640_left_eq box12112_31_gram640_right_eq box12112_31_gram641_checked box12112_31_gram646_checked

private def box12112_31_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram639_right.bind (run row12112Orientation.signs 2 0x7263b163))).map Grid.toRows)
private def box12112_31_gram649_run0 : Option (Grid 12) := box12112_31_gram649_run0Rows.map Grid.ofRows
private theorem box12112_31_gram649_run0_eq : (box12112_31_gram639_right.bind (run row12112Orientation.signs 2 0x7263b163)) = box12112_31_gram649_run0 := by decide +kernel

private theorem box12112_31_gram649_run : box12112_31_gram639_right.bind (run row12112Orientation.signs 2 0x7263b163) = box12112_31_gram649_run0 :=
  box12112_31_gram649_run0_eq

private def box12112_31_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram649_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram649_left : Option (Grid 12) := box12112_31_gram649_leftRows.map Grid.ofRows
private theorem box12112_31_gram649_left_eq : splitChild? row12112Orientation.signs box12112_31_gram649_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram649_left := by decide +kernel

private def box12112_31_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram649_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram649_right : Option (Grid 12) := box12112_31_gram649_rightRows.map Grid.ofRows
private theorem box12112_31_gram649_right_eq : splitChild? row12112Orientation.signs box12112_31_gram649_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram649_right := by decide +kernel

private theorem box12112_31_gram650_run : box12112_31_gram649_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram649_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram649_left

private def box12112_31_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram649_left 0 0 2 3 (69695433681711) false).map Grid.toRows)
private def box12112_31_gram650_left : Option (Grid 12) := box12112_31_gram650_leftRows.map Grid.ofRows
private theorem box12112_31_gram650_left_eq : splitChild? row12112Orientation.signs box12112_31_gram649_left 0 0 2 3 (69695433681711) false = box12112_31_gram650_left := by decide +kernel

private def box12112_31_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram649_left 0 0 2 3 (69695433681711) true).map Grid.toRows)
private def box12112_31_gram650_right : Option (Grid 12) := box12112_31_gram650_rightRows.map Grid.ofRows
private theorem box12112_31_gram650_right_eq : splitChild? row12112Orientation.signs box12112_31_gram649_left 0 0 2 3 (69695433681711) true = box12112_31_gram650_right := by decide +kernel

private def box12112_31_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram650_left.bind (run row12112Orientation.signs 29 0x825151bab1a5b563b372b172a152a2b1b1a5a1949183b563b263b372b17293629271b263b37265328132713251327283b2635382815251322130))).map Grid.toRows)
private def box12112_31_gram651_run0 : Option (Grid 12) := box12112_31_gram651_run0Rows.map Grid.ofRows
private theorem box12112_31_gram651_run0_eq : (box12112_31_gram650_left.bind (run row12112Orientation.signs 29 0x825151bab1a5b563b372b172a152a2b1b1a5a1949183b563b263b372b17293629271b263b37265328132713251327283b2635382815251322130)) = box12112_31_gram651_run0 := by decide +kernel

private theorem box12112_31_gram651_run : box12112_31_gram650_left.bind (run row12112Orientation.signs 29 0x825151bab1a5b563b372b172a152a2b1b1a5a1949183b563b263b372b17293629271b263b37265328132713251327283b2635382815251322130) = box12112_31_gram651_run0 :=
  box12112_31_gram651_run0_eq

def box12112_31_gram651 : Tree 12 := .close 29 0x825151bab1a5b563b372b172a152a2b1b1a5a1949183b563b263b372b17293629271b263b37265328132713251327283b2635382815251322130
private theorem box12112_31_gram651_checked : box12112_31_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram650_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram651_run (by decide +kernel)

private def box12112_31_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram650_right.bind (run row12112Orientation.signs 7 0x9271728386528152813251322130))).map Grid.toRows)
private def box12112_31_gram652_run0 : Option (Grid 12) := box12112_31_gram652_run0Rows.map Grid.ofRows
private theorem box12112_31_gram652_run0_eq : (box12112_31_gram650_right.bind (run row12112Orientation.signs 7 0x9271728386528152813251322130)) = box12112_31_gram652_run0 := by decide +kernel

private theorem box12112_31_gram652_run : box12112_31_gram650_right.bind (run row12112Orientation.signs 7 0x9271728386528152813251322130) = box12112_31_gram652_run0 :=
  box12112_31_gram652_run0_eq

private def box12112_31_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram652_run0 0 0 3 6 (16378429726693) false).map Grid.toRows)
private def box12112_31_gram652_left : Option (Grid 12) := box12112_31_gram652_leftRows.map Grid.ofRows
private theorem box12112_31_gram652_left_eq : splitChild? row12112Orientation.signs box12112_31_gram652_run0 0 0 3 6 (16378429726693) false = box12112_31_gram652_left := by decide +kernel

private def box12112_31_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram652_run0 0 0 3 6 (16378429726693) true).map Grid.toRows)
private def box12112_31_gram652_right : Option (Grid 12) := box12112_31_gram652_rightRows.map Grid.ofRows
private theorem box12112_31_gram652_right_eq : splitChild? row12112Orientation.signs box12112_31_gram652_run0 0 0 3 6 (16378429726693) true = box12112_31_gram652_right := by decide +kernel

private def box12112_31_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram652_left.bind (run row12112Orientation.signs 22 0x6194648164808491918393628132928681638632869092719071718370637683918393629062863261326032))).map Grid.toRows)
private def box12112_31_gram653_run0 : Option (Grid 12) := box12112_31_gram653_run0Rows.map Grid.ofRows
private theorem box12112_31_gram653_run0_eq : (box12112_31_gram652_left.bind (run row12112Orientation.signs 22 0x6194648164808491918393628132928681638632869092719071718370637683918393629062863261326032)) = box12112_31_gram653_run0 := by decide +kernel

private theorem box12112_31_gram653_run : box12112_31_gram652_left.bind (run row12112Orientation.signs 22 0x6194648164808491918393628132928681638632869092719071718370637683918393629062863261326032) = box12112_31_gram653_run0 :=
  box12112_31_gram653_run0_eq

def box12112_31_gram653 : Tree 12 := .close 22 0x6194648164808491918393628132928681638632869092719071718370637683918393629062863261326032
private theorem box12112_31_gram653_checked : box12112_31_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram652_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram653_run (by decide +kernel)

private def box12112_31_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram652_right.bind (run row12112Orientation.signs 25 0xb3877285816375218690b8607285b06390717521b3877183a251b860a1949183b06370639362906286527632653261326032))).map Grid.toRows)
private def box12112_31_gram654_run0 : Option (Grid 12) := box12112_31_gram654_run0Rows.map Grid.ofRows
private theorem box12112_31_gram654_run0_eq : (box12112_31_gram652_right.bind (run row12112Orientation.signs 25 0xb3877285816375218690b8607285b06390717521b3877183a251b860a1949183b06370639362906286527632653261326032)) = box12112_31_gram654_run0 := by decide +kernel

private theorem box12112_31_gram654_run : box12112_31_gram652_right.bind (run row12112Orientation.signs 25 0xb3877285816375218690b8607285b06390717521b3877183a251b860a1949183b06370639362906286527632653261326032) = box12112_31_gram654_run0 :=
  box12112_31_gram654_run0_eq

private def box12112_31_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram654_run0 0 0 2 8 (-114460207341170) false).map Grid.toRows)
private def box12112_31_gram654_left : Option (Grid 12) := box12112_31_gram654_leftRows.map Grid.ofRows
private theorem box12112_31_gram654_left_eq : splitChild? row12112Orientation.signs box12112_31_gram654_run0 0 0 2 8 (-114460207341170) false = box12112_31_gram654_left := by decide +kernel

private def box12112_31_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram654_run0 0 0 2 8 (-114460207341170) true).map Grid.toRows)
private def box12112_31_gram654_right : Option (Grid 12) := box12112_31_gram654_rightRows.map Grid.ofRows
private theorem box12112_31_gram654_right_eq : splitChild? row12112Orientation.signs box12112_31_gram654_run0 0 0 2 8 (-114460207341170) true = box12112_31_gram654_right := by decide +kernel

private def box12112_31_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram654_left.bind (run row12112Orientation.signs 32 0x852151ba8196b1a5a1949183b563a98265825182b372b1729362863281329271a2519286a194918386738173b263a982b37276327132513292717283b263538286328132))).map Grid.toRows)
private def box12112_31_gram655_run0 : Option (Grid 12) := box12112_31_gram655_run0Rows.map Grid.ofRows
private theorem box12112_31_gram655_run0_eq : (box12112_31_gram654_left.bind (run row12112Orientation.signs 32 0x852151ba8196b1a5a1949183b563a98265825182b372b1729362863281329271a2519286a194918386738173b263a982b37276327132513292717283b263538286328132)) = box12112_31_gram655_run0 := by decide +kernel

private def box12112_31_gram655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram655_run0.bind (run row12112Orientation.signs 2 0x852151ba))).map Grid.toRows)
private def box12112_31_gram655_run32 : Option (Grid 12) := box12112_31_gram655_run32Rows.map Grid.ofRows
private theorem box12112_31_gram655_run32_eq : (box12112_31_gram655_run0.bind (run row12112Orientation.signs 2 0x852151ba)) = box12112_31_gram655_run32 := by decide +kernel

private theorem box12112_31_gram655_run : box12112_31_gram654_left.bind (run row12112Orientation.signs 34 0x852151ba8196b1a5a1949183b563a98265825182b372b1729362863281329271a2519286a194918386738173b263a982b37276327132513292717283b263538286328132) = box12112_31_gram655_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x852151ba8196b1a5a1949183b563a98265825182b372b1729362863281329271a2519286a194918386738173b263a982b37276327132513292717283b263538286328132 box12112_31_gram655_run0_eq (box12112_31_gram655_run32_eq)

def box12112_31_gram655 : Tree 12 := .close 34 0x852151ba8196b1a5a1949183b563a98265825182b372b1729362863281329271a2519286a194918386738173b263a982b37276327132513292717283b263538286328132
private theorem box12112_31_gram655_checked : box12112_31_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram654_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram655_run (by decide +kernel)

private def box12112_31_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram654_right.bind (run row12112Orientation.signs 17 0xb1a5a1949183b563a982b372b17271329271b2767683728365825382518286328132))).map Grid.toRows)
private def box12112_31_gram656_run0 : Option (Grid 12) := box12112_31_gram656_run0Rows.map Grid.ofRows
private theorem box12112_31_gram656_run0_eq : (box12112_31_gram654_right.bind (run row12112Orientation.signs 17 0xb1a5a1949183b563a982b372b17271329271b2767683728365825382518286328132)) = box12112_31_gram656_run0 := by decide +kernel

private theorem box12112_31_gram656_run : box12112_31_gram654_right.bind (run row12112Orientation.signs 17 0xb1a5a1949183b563a982b372b17271329271b2767683728365825382518286328132) = box12112_31_gram656_run0 :=
  box12112_31_gram656_run0_eq

def box12112_31_gram656 : Tree 12 := .close 17 0xb1a5a1949183b563a982b372b17271329271b2767683728365825382518286328132
private theorem box12112_31_gram656_checked : box12112_31_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram654_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram656_run (by decide +kernel)

def box12112_31_gram654 : Tree 12 := .split 25 0xb3877285816375218690b8607285b06390717521b3877183a251b860a1949183b06370639362906286527632653261326032 2 8 (-114460207341170) box12112_31_gram655 box12112_31_gram656
private theorem box12112_31_gram654_checked : box12112_31_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram652_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram654_run box12112_31_gram654_left_eq box12112_31_gram654_right_eq box12112_31_gram655_checked box12112_31_gram656_checked

def box12112_31_gram652 : Tree 12 := .split 7 0x9271728386528152813251322130 3 6 (16378429726693) box12112_31_gram653 box12112_31_gram654
private theorem box12112_31_gram652_checked : box12112_31_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram650_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram652_run box12112_31_gram652_left_eq box12112_31_gram652_right_eq box12112_31_gram653_checked box12112_31_gram654_checked

def box12112_31_gram650 : Tree 12 := .split 0 0x0 2 3 (69695433681711) box12112_31_gram651 box12112_31_gram652
private theorem box12112_31_gram650_checked : box12112_31_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram649_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram650_run box12112_31_gram650_left_eq box12112_31_gram650_right_eq box12112_31_gram651_checked box12112_31_gram652_checked

private def box12112_31_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram649_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b26372837263815251327683506353828652))).map Grid.toRows)
private def box12112_31_gram657_run0 : Option (Grid 12) := box12112_31_gram657_run0Rows.map Grid.ofRows
private theorem box12112_31_gram657_run0_eq : (box12112_31_gram649_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b26372837263815251327683506353828652)) = box12112_31_gram657_run0 := by decide +kernel

private theorem box12112_31_gram657_run : box12112_31_gram649_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b26372837263815251327683506353828652) = box12112_31_gram657_run0 :=
  box12112_31_gram657_run0_eq

private def box12112_31_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram657_run0 0 0 2 3 (69695433681711) false).map Grid.toRows)
private def box12112_31_gram657_left : Option (Grid 12) := box12112_31_gram657_leftRows.map Grid.ofRows
private theorem box12112_31_gram657_left_eq : splitChild? row12112Orientation.signs box12112_31_gram657_run0 0 0 2 3 (69695433681711) false = box12112_31_gram657_left := by decide +kernel

private def box12112_31_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram657_run0 0 0 2 3 (69695433681711) true).map Grid.toRows)
private def box12112_31_gram657_right : Option (Grid 12) := box12112_31_gram657_rightRows.map Grid.ofRows
private theorem box12112_31_gram657_right_eq : splitChild? row12112Orientation.signs box12112_31_gram657_run0 0 0 2 3 (69695433681711) true = box12112_31_gram657_right := by decide +kernel

private def box12112_31_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram657_left.bind (run row12112Orientation.signs 27 0x805454828452503242b1408184615461425154969586b1a58465a194b563b2638063538291825182b37286326532b132813261322130))).map Grid.toRows)
private def box12112_31_gram658_run0 : Option (Grid 12) := box12112_31_gram658_run0Rows.map Grid.ofRows
private theorem box12112_31_gram658_run0_eq : (box12112_31_gram657_left.bind (run row12112Orientation.signs 27 0x805454828452503242b1408184615461425154969586b1a58465a194b563b2638063538291825182b37286326532b132813261322130)) = box12112_31_gram658_run0 := by decide +kernel

private theorem box12112_31_gram658_run : box12112_31_gram657_left.bind (run row12112Orientation.signs 27 0x805454828452503242b1408184615461425154969586b1a58465a194b563b2638063538291825182b37286326532b132813261322130) = box12112_31_gram658_run0 :=
  box12112_31_gram658_run0_eq

def box12112_31_gram658 : Tree 12 := .close 27 0x805454828452503242b1408184615461425154969586b1a58465a194b563b2638063538291825182b37286326532b132813261322130
private theorem box12112_31_gram658_checked : box12112_31_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram657_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram658_run (by decide +kernel)

private def box12112_31_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram657_right.bind (run row12112Orientation.signs 16 0x6194918464838453438184615461538291825182863265328132613251322130))).map Grid.toRows)
private def box12112_31_gram659_run0 : Option (Grid 12) := box12112_31_gram659_run0Rows.map Grid.ofRows
private theorem box12112_31_gram659_run0_eq : (box12112_31_gram657_right.bind (run row12112Orientation.signs 16 0x6194918464838453438184615461538291825182863265328132613251322130)) = box12112_31_gram659_run0 := by decide +kernel

private theorem box12112_31_gram659_run : box12112_31_gram657_right.bind (run row12112Orientation.signs 16 0x6194918464838453438184615461538291825182863265328132613251322130) = box12112_31_gram659_run0 :=
  box12112_31_gram659_run0_eq

def box12112_31_gram659 : Tree 12 := .close 16 0x6194918464838453438184615461538291825182863265328132613251322130
private theorem box12112_31_gram659_checked : box12112_31_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram657_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram659_run (by decide +kernel)

def box12112_31_gram657 : Tree 12 := .split 15 0xb263b372b263b372b263b372b26372837263815251327683506353828652 2 3 (69695433681711) box12112_31_gram658 box12112_31_gram659
private theorem box12112_31_gram657_checked : box12112_31_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram649_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram657_run box12112_31_gram657_left_eq box12112_31_gram657_right_eq box12112_31_gram658_checked box12112_31_gram659_checked

def box12112_31_gram649 : Tree 12 := .split 2 0x7263b163 2 8 (-108857933793625) box12112_31_gram650 box12112_31_gram657
private theorem box12112_31_gram649_checked : box12112_31_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram639_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram649_run box12112_31_gram649_left_eq box12112_31_gram649_right_eq box12112_31_gram650_checked box12112_31_gram657_checked

def box12112_31_gram639 : Tree 12 := .split 4 0x5162653261322130 3 6 (10520234941155) box12112_31_gram640 box12112_31_gram649
private theorem box12112_31_gram639_checked : box12112_31_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram638_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram639_run box12112_31_gram639_left_eq box12112_31_gram639_right_eq box12112_31_gram640_checked box12112_31_gram649_checked

private def box12112_31_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram638_right.bind (run row12112Orientation.signs 13 0x9271918393625132927142107283726351626532813261322130))).map Grid.toRows)
private def box12112_31_gram660_run0 : Option (Grid 12) := box12112_31_gram660_run0Rows.map Grid.ofRows
private theorem box12112_31_gram660_run0_eq : (box12112_31_gram638_right.bind (run row12112Orientation.signs 13 0x9271918393625132927142107283726351626532813261322130)) = box12112_31_gram660_run0 := by decide +kernel

private theorem box12112_31_gram660_run : box12112_31_gram638_right.bind (run row12112Orientation.signs 13 0x9271918393625132927142107283726351626532813261322130) = box12112_31_gram660_run0 :=
  box12112_31_gram660_run0_eq

private def box12112_31_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram660_run0 0 0 3 6 (10520234941155) false).map Grid.toRows)
private def box12112_31_gram660_left : Option (Grid 12) := box12112_31_gram660_leftRows.map Grid.ofRows
private theorem box12112_31_gram660_left_eq : splitChild? row12112Orientation.signs box12112_31_gram660_run0 0 0 3 6 (10520234941155) false = box12112_31_gram660_left := by decide +kernel

private def box12112_31_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram660_run0 0 0 3 6 (10520234941155) true).map Grid.toRows)
private def box12112_31_gram660_right : Option (Grid 12) := box12112_31_gram660_rightRows.map Grid.ofRows
private theorem box12112_31_gram660_right_eq : splitChild? row12112Orientation.signs box12112_31_gram660_run0 0 0 3 6 (10520234941155) true = box12112_31_gram660_right := by decide +kernel

private def box12112_31_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram660_left.bind (run row12112Orientation.signs 5 0x86737263936261326032))).map Grid.toRows)
private def box12112_31_gram661_run0 : Option (Grid 12) := box12112_31_gram661_run0Rows.map Grid.ofRows
private theorem box12112_31_gram661_run0_eq : (box12112_31_gram660_left.bind (run row12112Orientation.signs 5 0x86737263936261326032)) = box12112_31_gram661_run0 := by decide +kernel

private theorem box12112_31_gram661_run : box12112_31_gram660_left.bind (run row12112Orientation.signs 5 0x86737263936261326032) = box12112_31_gram661_run0 :=
  box12112_31_gram661_run0_eq

private def box12112_31_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram661_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram661_left : Option (Grid 12) := box12112_31_gram661_leftRows.map Grid.ofRows
private theorem box12112_31_gram661_left_eq : splitChild? row12112Orientation.signs box12112_31_gram661_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram661_left := by decide +kernel

private def box12112_31_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram661_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram661_right : Option (Grid 12) := box12112_31_gram661_rightRows.map Grid.ofRows
private theorem box12112_31_gram661_right_eq : splitChild? row12112Orientation.signs box12112_31_gram661_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram661_right := by decide +kernel

private def box12112_31_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram661_left.bind (run row12112Orientation.signs 15 0x619464304063403143214391918393829362927192867283918386328132))).map Grid.toRows)
private def box12112_31_gram662_run0 : Option (Grid 12) := box12112_31_gram662_run0Rows.map Grid.ofRows
private theorem box12112_31_gram662_run0_eq : (box12112_31_gram661_left.bind (run row12112Orientation.signs 15 0x619464304063403143214391918393829362927192867283918386328132)) = box12112_31_gram662_run0 := by decide +kernel

private theorem box12112_31_gram662_run : box12112_31_gram661_left.bind (run row12112Orientation.signs 15 0x619464304063403143214391918393829362927192867283918386328132) = box12112_31_gram662_run0 :=
  box12112_31_gram662_run0_eq

def box12112_31_gram662 : Tree 12 := .close 15 0x619464304063403143214391918393829362927192867283918386328132
private theorem box12112_31_gram662_checked : box12112_31_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram661_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram662_run (by decide +kernel)

private theorem box12112_31_gram663_run : box12112_31_gram661_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram661_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram661_right

private def box12112_31_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram661_right 0 0 2 3 (85403165503199) false).map Grid.toRows)
private def box12112_31_gram663_left : Option (Grid 12) := box12112_31_gram663_leftRows.map Grid.ofRows
private theorem box12112_31_gram663_left_eq : splitChild? row12112Orientation.signs box12112_31_gram661_right 0 0 2 3 (85403165503199) false = box12112_31_gram663_left := by decide +kernel

private def box12112_31_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram661_right 0 0 2 3 (85403165503199) true).map Grid.toRows)
private def box12112_31_gram663_right : Option (Grid 12) := box12112_31_gram663_rightRows.map Grid.ofRows
private theorem box12112_31_gram663_right_eq : splitChild? row12112Orientation.signs box12112_31_gram661_right 0 0 2 3 (85403165503199) true = box12112_31_gram663_right := by decide +kernel

private def box12112_31_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram663_left.bind (run row12112Orientation.signs 32 0x916464b3b463b372b4326481432186906480b263b37284914391425154969183b2639082b3729562936290629271907192869183b26380635182b372936290628632813286738173b263b372763265327132513270327283b2635382613260322130))).map Grid.toRows)
private def box12112_31_gram664_run0 : Option (Grid 12) := box12112_31_gram664_run0Rows.map Grid.ofRows
private theorem box12112_31_gram664_run0_eq : (box12112_31_gram663_left.bind (run row12112Orientation.signs 32 0x916464b3b463b372b4326481432186906480b263b37284914391425154969183b2639082b3729562936290629271907192869183b26380635182b372936290628632813286738173b263b372763265327132513270327283b2635382613260322130)) = box12112_31_gram664_run0 := by decide +kernel

private def box12112_31_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram664_run0.bind (run row12112Orientation.signs 17 0x916464b3b463b372b4326481432186906480b263b37284914391425154969183b263))).map Grid.toRows)
private def box12112_31_gram664_run32 : Option (Grid 12) := box12112_31_gram664_run32Rows.map Grid.ofRows
private theorem box12112_31_gram664_run32_eq : (box12112_31_gram664_run0.bind (run row12112Orientation.signs 17 0x916464b3b463b372b4326481432186906480b263b37284914391425154969183b263)) = box12112_31_gram664_run32 := by decide +kernel

private theorem box12112_31_gram664_run : box12112_31_gram663_left.bind (run row12112Orientation.signs 49 0x916464b3b463b372b4326481432186906480b263b37284914391425154969183b2639082b3729562936290629271907192869183b26380635182b372936290628632813286738173b263b372763265327132513270327283b2635382613260322130) = box12112_31_gram664_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x916464b3b463b372b4326481432186906480b263b37284914391425154969183b2639082b3729562936290629271907192869183b26380635182b372936290628632813286738173b263b372763265327132513270327283b2635382613260322130 box12112_31_gram664_run0_eq (box12112_31_gram664_run32_eq)

def box12112_31_gram664 : Tree 12 := .close 49 0x916464b3b463b372b4326481432186906480b263b37284914391425154969183b2639082b3729562936290629271907192869183b26380635182b372936290628632813286738173b263b372763265327132513270327283b2635382613260322130
private theorem box12112_31_gram664_checked : box12112_31_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram663_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram664_run (by decide +kernel)

private def box12112_31_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram663_right.bind (run row12112Orientation.signs 32 0x619881966194648391838163845386929382936264329271432192867183816343918690918393829362906292719071425190314210928672839183706393628632763281326132513260322130))).map Grid.toRows)
private def box12112_31_gram665_run0 : Option (Grid 12) := box12112_31_gram665_run0Rows.map Grid.ofRows
private theorem box12112_31_gram665_run0_eq : (box12112_31_gram663_right.bind (run row12112Orientation.signs 32 0x619881966194648391838163845386929382936264329271432192867183816343918690918393829362906292719071425190314210928672839183706393628632763281326132513260322130)) = box12112_31_gram665_run0 := by decide +kernel

private def box12112_31_gram665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram665_run0.bind (run row12112Orientation.signs 7 0x6198819661946483918381638453))).map Grid.toRows)
private def box12112_31_gram665_run32 : Option (Grid 12) := box12112_31_gram665_run32Rows.map Grid.ofRows
private theorem box12112_31_gram665_run32_eq : (box12112_31_gram665_run0.bind (run row12112Orientation.signs 7 0x6198819661946483918381638453)) = box12112_31_gram665_run32 := by decide +kernel

private theorem box12112_31_gram665_run : box12112_31_gram663_right.bind (run row12112Orientation.signs 39 0x619881966194648391838163845386929382936264329271432192867183816343918690918393829362906292719071425190314210928672839183706393628632763281326132513260322130) = box12112_31_gram665_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x619881966194648391838163845386929382936264329271432192867183816343918690918393829362906292719071425190314210928672839183706393628632763281326132513260322130 box12112_31_gram665_run0_eq (box12112_31_gram665_run32_eq)

def box12112_31_gram665 : Tree 12 := .close 39 0x619881966194648391838163845386929382936264329271432192867183816343918690918393829362906292719071425190314210928672839183706393628632763281326132513260322130
private theorem box12112_31_gram665_checked : box12112_31_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram663_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram665_run (by decide +kernel)

def box12112_31_gram663 : Tree 12 := .split 0 0x0 2 3 (85403165503199) box12112_31_gram664 box12112_31_gram665
private theorem box12112_31_gram663_checked : box12112_31_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram661_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram663_run box12112_31_gram663_left_eq box12112_31_gram663_right_eq box12112_31_gram664_checked box12112_31_gram665_checked

def box12112_31_gram661 : Tree 12 := .split 5 0x86737263936261326032 2 8 (-108857933793625) box12112_31_gram662 box12112_31_gram663
private theorem box12112_31_gram661_checked : box12112_31_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram660_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram661_run box12112_31_gram661_left_eq box12112_31_gram661_right_eq box12112_31_gram662_checked box12112_31_gram663_checked

private def box12112_31_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram660_right.bind (run row12112Orientation.signs 4 0x8673936290626032))).map Grid.toRows)
private def box12112_31_gram666_run0 : Option (Grid 12) := box12112_31_gram666_run0Rows.map Grid.ofRows
private theorem box12112_31_gram666_run0_eq : (box12112_31_gram660_right.bind (run row12112Orientation.signs 4 0x8673936290626032)) = box12112_31_gram666_run0 := by decide +kernel

private theorem box12112_31_gram666_run : box12112_31_gram660_right.bind (run row12112Orientation.signs 4 0x8673936290626032) = box12112_31_gram666_run0 :=
  box12112_31_gram666_run0_eq

private def box12112_31_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram666_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram666_left : Option (Grid 12) := box12112_31_gram666_leftRows.map Grid.ofRows
private theorem box12112_31_gram666_left_eq : splitChild? row12112Orientation.signs box12112_31_gram666_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram666_left := by decide +kernel

private def box12112_31_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram666_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram666_right : Option (Grid 12) := box12112_31_gram666_rightRows.map Grid.ofRows
private theorem box12112_31_gram666_right_eq : splitChild? row12112Orientation.signs box12112_31_gram666_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram666_right := by decide +kernel

private def box12112_31_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram666_left.bind (run row12112Orientation.signs 7 0x9071706376837283918386328132))).map Grid.toRows)
private def box12112_31_gram667_run0 : Option (Grid 12) := box12112_31_gram667_run0Rows.map Grid.ofRows
private theorem box12112_31_gram667_run0_eq : (box12112_31_gram666_left.bind (run row12112Orientation.signs 7 0x9071706376837283918386328132)) = box12112_31_gram667_run0 := by decide +kernel

private theorem box12112_31_gram667_run : box12112_31_gram666_left.bind (run row12112Orientation.signs 7 0x9071706376837283918386328132) = box12112_31_gram667_run0 :=
  box12112_31_gram667_run0_eq

private def box12112_31_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram667_run0 0 0 2 3 (85403165503199) false).map Grid.toRows)
private def box12112_31_gram667_left : Option (Grid 12) := box12112_31_gram667_leftRows.map Grid.ofRows
private theorem box12112_31_gram667_left_eq : splitChild? row12112Orientation.signs box12112_31_gram667_run0 0 0 2 3 (85403165503199) false = box12112_31_gram667_left := by decide +kernel

private def box12112_31_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram667_run0 0 0 2 3 (85403165503199) true).map Grid.toRows)
private def box12112_31_gram667_right : Option (Grid 12) := box12112_31_gram667_rightRows.map Grid.ofRows
private theorem box12112_31_gram667_right_eq : splitChild? row12112Orientation.signs box12112_31_gram667_run0 0 0 2 3 (85403165503199) true = box12112_31_gram667_right := by decide +kernel

private def box12112_31_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram667_left.bind (run row12112Orientation.signs 32 0x864186908196908661946483918381639382936284919271432186904210928691837183816380639382936290624391927190714031869092867285918371838163706376324391907142517521869072839183706393829362906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_31_gram668_run0 : Option (Grid 12) := box12112_31_gram668_run0Rows.map Grid.ofRows
private theorem box12112_31_gram668_run0_eq : (box12112_31_gram667_left.bind (run row12112Orientation.signs 32 0x864186908196908661946483918381639382936284919271432186904210928691837183816380639382936290624391927190714031869092867285918371838163706376324391907142517521869072839183706393829362906281528632813261325132603292712130)) = box12112_31_gram668_run0 := by decide +kernel

private def box12112_31_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram668_run0.bind (run row12112Orientation.signs 22 0x8641869081969086619464839183816393829362849192714321869042109286918371838163806393829362))).map Grid.toRows)
private def box12112_31_gram668_run32 : Option (Grid 12) := box12112_31_gram668_run32Rows.map Grid.ofRows
private theorem box12112_31_gram668_run32_eq : (box12112_31_gram668_run0.bind (run row12112Orientation.signs 22 0x8641869081969086619464839183816393829362849192714321869042109286918371838163806393829362)) = box12112_31_gram668_run32 := by decide +kernel

private theorem box12112_31_gram668_run : box12112_31_gram667_left.bind (run row12112Orientation.signs 54 0x864186908196908661946483918381639382936284919271432186904210928691837183816380639382936290624391927190714031869092867285918371838163706376324391907142517521869072839183706393829362906281528632813261325132603292712130) = box12112_31_gram668_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x864186908196908661946483918381639382936284919271432186904210928691837183816380639382936290624391927190714031869092867285918371838163706376324391907142517521869072839183706393829362906281528632813261325132603292712130 box12112_31_gram668_run0_eq (box12112_31_gram668_run32_eq)

def box12112_31_gram668 : Tree 12 := .close 54 0x864186908196908661946483918381639382936284919271432186904210928691837183816380639382936290624391927190714031869092867285918371838163706376324391907142517521869072839183706393829362906281528632813261325132603292712130
private theorem box12112_31_gram668_checked : box12112_31_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram667_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram668_run (by decide +kernel)

private def box12112_31_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram667_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_31_gram669_run0 : Option (Grid 12) := box12112_31_gram669_run0Rows.map Grid.ofRows
private theorem box12112_31_gram669_run0_eq : (box12112_31_gram667_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_31_gram669_run0 := by decide +kernel

private theorem box12112_31_gram669_run : box12112_31_gram667_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_31_gram669_run0 :=
  box12112_31_gram669_run0_eq

def box12112_31_gram669 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_31_gram669_checked : box12112_31_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram667_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram669_run (by decide +kernel)

def box12112_31_gram667 : Tree 12 := .split 7 0x9071706376837283918386328132 2 3 (85403165503199) box12112_31_gram668 box12112_31_gram669
private theorem box12112_31_gram667_checked : box12112_31_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram666_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram667_run box12112_31_gram667_left_eq box12112_31_gram667_right_eq box12112_31_gram668_checked box12112_31_gram669_checked

private theorem box12112_31_gram670_run : box12112_31_gram666_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram666_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram666_right

private def box12112_31_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram666_right 0 0 2 3 (85403165503199) false).map Grid.toRows)
private def box12112_31_gram670_left : Option (Grid 12) := box12112_31_gram670_leftRows.map Grid.ofRows
private theorem box12112_31_gram670_left_eq : splitChild? row12112Orientation.signs box12112_31_gram666_right 0 0 2 3 (85403165503199) false = box12112_31_gram670_left := by decide +kernel

private def box12112_31_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram666_right 0 0 2 3 (85403165503199) true).map Grid.toRows)
private def box12112_31_gram670_right : Option (Grid 12) := box12112_31_gram670_rightRows.map Grid.ofRows
private theorem box12112_31_gram670_right_eq : splitChild? row12112Orientation.signs box12112_31_gram666_right 0 0 2 3 (85403165503199) true = box12112_31_gram670_right := by decide +kernel

private def box12112_31_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram670_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b2635182b372813271327283b162865281526532513272857583b263538275212130))).map Grid.toRows)
private def box12112_31_gram671_run0 : Option (Grid 12) := box12112_31_gram671_run0Rows.map Grid.ofRows
private theorem box12112_31_gram671_run0_eq : (box12112_31_gram670_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b2635182b372813271327283b162865281526532513272857583b263538275212130)) = box12112_31_gram671_run0 := by decide +kernel

private theorem box12112_31_gram671_run : box12112_31_gram670_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b2635182b372813271327283b162865281526532513272857583b263538275212130) = box12112_31_gram671_run0 :=
  box12112_31_gram671_run0_eq

private def box12112_31_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram671_run0 0 0 3 6 (16378429726693) false).map Grid.toRows)
private def box12112_31_gram671_left : Option (Grid 12) := box12112_31_gram671_leftRows.map Grid.ofRows
private theorem box12112_31_gram671_left_eq : splitChild? row12112Orientation.signs box12112_31_gram671_run0 0 0 3 6 (16378429726693) false = box12112_31_gram671_left := by decide +kernel

private def box12112_31_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram671_run0 0 0 3 6 (16378429726693) true).map Grid.toRows)
private def box12112_31_gram671_right : Option (Grid 12) := box12112_31_gram671_rightRows.map Grid.ofRows
private theorem box12112_31_gram671_right_eq : splitChild? row12112Orientation.signs box12112_31_gram671_run0 0 0 3 6 (16378429726693) true = box12112_31_gram671_right := by decide +kernel

private def box12112_31_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram671_left.bind (run row12112Orientation.signs 18 0x51bab1a5a1949183b563a982b372b17293629271a2519286a1949183b263b37293628632))).map Grid.toRows)
private def box12112_31_gram672_run0 : Option (Grid 12) := box12112_31_gram672_run0Rows.map Grid.ofRows
private theorem box12112_31_gram672_run0_eq : (box12112_31_gram671_left.bind (run row12112Orientation.signs 18 0x51bab1a5a1949183b563a982b372b17293629271a2519286a1949183b263b37293628632)) = box12112_31_gram672_run0 := by decide +kernel

private theorem box12112_31_gram672_run : box12112_31_gram671_left.bind (run row12112Orientation.signs 18 0x51bab1a5a1949183b563a982b372b17293629271a2519286a1949183b263b37293628632) = box12112_31_gram672_run0 :=
  box12112_31_gram672_run0_eq

def box12112_31_gram672 : Tree 12 := .close 18 0x51bab1a5a1949183b563a982b372b17293629271a2519286a1949183b263b37293628632
private theorem box12112_31_gram672_checked : box12112_31_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram671_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram672_run (by decide +kernel)

private def box12112_31_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram671_right.bind (run row12112Orientation.signs 24 0xb1a5a1949183815251bab1a5b563a982b372b172a152a2859271a251a8b5a1949183b863b563b263b372936286326532))).map Grid.toRows)
private def box12112_31_gram673_run0 : Option (Grid 12) := box12112_31_gram673_run0Rows.map Grid.ofRows
private theorem box12112_31_gram673_run0_eq : (box12112_31_gram671_right.bind (run row12112Orientation.signs 24 0xb1a5a1949183815251bab1a5b563a982b372b172a152a2859271a251a8b5a1949183b863b563b263b372936286326532)) = box12112_31_gram673_run0 := by decide +kernel

private theorem box12112_31_gram673_run : box12112_31_gram671_right.bind (run row12112Orientation.signs 24 0xb1a5a1949183815251bab1a5b563a982b372b172a152a2859271a251a8b5a1949183b863b563b263b372936286326532) = box12112_31_gram673_run0 :=
  box12112_31_gram673_run0_eq

def box12112_31_gram673 : Tree 12 := .close 24 0xb1a5a1949183815251bab1a5b563a982b372b172a152a2859271a251a8b5a1949183b863b563b263b372936286326532
private theorem box12112_31_gram673_checked : box12112_31_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram671_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram673_run (by decide +kernel)

def box12112_31_gram671 : Tree 12 := .split 21 0xb263b372b263b372b2635182b372813271327283b162865281526532513272857583b263538275212130 3 6 (16378429726693) box12112_31_gram672 box12112_31_gram673
private theorem box12112_31_gram671_checked : box12112_31_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram670_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram671_run box12112_31_gram671_left_eq box12112_31_gram671_right_eq box12112_31_gram672_checked box12112_31_gram673_checked

private def box12112_31_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram670_right.bind (run row12112Orientation.signs 32 0x61946430403143214391918381639382936292718690928690718690918371838163936290629271907192869183869090717063936276324251728391839062863281326132513260322130))).map Grid.toRows)
private def box12112_31_gram674_run0 : Option (Grid 12) := box12112_31_gram674_run0Rows.map Grid.ofRows
private theorem box12112_31_gram674_run0_eq : (box12112_31_gram670_right.bind (run row12112Orientation.signs 32 0x61946430403143214391918381639382936292718690928690718690918371838163936290629271907192869183869090717063936276324251728391839062863281326132513260322130)) = box12112_31_gram674_run0 := by decide +kernel

private def box12112_31_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram674_run0.bind (run row12112Orientation.signs 6 0x619464304031432143919183))).map Grid.toRows)
private def box12112_31_gram674_run32 : Option (Grid 12) := box12112_31_gram674_run32Rows.map Grid.ofRows
private theorem box12112_31_gram674_run32_eq : (box12112_31_gram674_run0.bind (run row12112Orientation.signs 6 0x619464304031432143919183)) = box12112_31_gram674_run32 := by decide +kernel

private theorem box12112_31_gram674_run : box12112_31_gram670_right.bind (run row12112Orientation.signs 38 0x61946430403143214391918381639382936292718690928690718690918371838163936290629271907192869183869090717063936276324251728391839062863281326132513260322130) = box12112_31_gram674_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x61946430403143214391918381639382936292718690928690718690918371838163936290629271907192869183869090717063936276324251728391839062863281326132513260322130 box12112_31_gram674_run0_eq (box12112_31_gram674_run32_eq)

def box12112_31_gram674 : Tree 12 := .close 38 0x61946430403143214391918381639382936292718690928690718690918371838163936290629271907192869183869090717063936276324251728391839062863281326132513260322130
private theorem box12112_31_gram674_checked : box12112_31_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram670_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram674_run (by decide +kernel)

def box12112_31_gram670 : Tree 12 := .split 0 0x0 2 3 (85403165503199) box12112_31_gram671 box12112_31_gram674
private theorem box12112_31_gram670_checked : box12112_31_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram666_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram670_run box12112_31_gram670_left_eq box12112_31_gram670_right_eq box12112_31_gram671_checked box12112_31_gram674_checked

def box12112_31_gram666 : Tree 12 := .split 4 0x8673936290626032 2 8 (-108857933793625) box12112_31_gram667 box12112_31_gram670
private theorem box12112_31_gram666_checked : box12112_31_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram660_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram666_run box12112_31_gram666_left_eq box12112_31_gram666_right_eq box12112_31_gram667_checked box12112_31_gram670_checked

def box12112_31_gram660 : Tree 12 := .split 13 0x9271918393625132927142107283726351626532813261322130 3 6 (10520234941155) box12112_31_gram661 box12112_31_gram666
private theorem box12112_31_gram660_checked : box12112_31_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram638_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram660_run box12112_31_gram660_left_eq box12112_31_gram660_right_eq box12112_31_gram661_checked box12112_31_gram666_checked

def box12112_31_gram638 : Tree 12 := .split 0 0x0 2 3 (77549299592455) box12112_31_gram639 box12112_31_gram660
theorem box12112_31_gram638_checked : box12112_31_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram637_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram638_run box12112_31_gram638_left_eq box12112_31_gram638_right_eq box12112_31_gram639_checked box12112_31_gram660_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
