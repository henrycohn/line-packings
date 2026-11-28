module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram379_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_28_gram473_run0 : Option (Grid 12) := box12112_28_gram473_run0Rows.map Grid.ofRows
private theorem box12112_28_gram473_run0_eq : (box12112_28_gram379_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_28_gram473_run0 := by decide +kernel

private theorem box12112_28_gram473_run : box12112_28_gram379_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_28_gram473_run0 :=
  box12112_28_gram473_run0_eq

private def box12112_28_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram473_run0 0 0 2 3 (60399702941129) false).map Grid.toRows)
private def box12112_28_gram473_left : Option (Grid 12) := box12112_28_gram473_leftRows.map Grid.ofRows
private theorem box12112_28_gram473_left_eq : splitChild? row12112Orientation.signs box12112_28_gram473_run0 0 0 2 3 (60399702941129) false = box12112_28_gram473_left := by decide +kernel

private def box12112_28_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram473_run0 0 0 2 3 (60399702941129) true).map Grid.toRows)
private def box12112_28_gram473_right : Option (Grid 12) := box12112_28_gram473_rightRows.map Grid.ofRows
private theorem box12112_28_gram473_right_eq : splitChild? row12112Orientation.signs box12112_28_gram473_run0 0 0 2 3 (60399702941129) true = box12112_28_gram473_right := by decide +kernel

private def box12112_28_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram473_left.bind (run row12112Orientation.signs 5 0x92866082863286526532))).map Grid.toRows)
private def box12112_28_gram474_run0 : Option (Grid 12) := box12112_28_gram474_run0Rows.map Grid.ofRows
private theorem box12112_28_gram474_run0_eq : (box12112_28_gram473_left.bind (run row12112Orientation.signs 5 0x92866082863286526532)) = box12112_28_gram474_run0 := by decide +kernel

private theorem box12112_28_gram474_run : box12112_28_gram473_left.bind (run row12112Orientation.signs 5 0x92866082863286526532) = box12112_28_gram474_run0 :=
  box12112_28_gram474_run0_eq

private def box12112_28_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram474_run0 0 0 3 6 (-49615230648674) false).map Grid.toRows)
private def box12112_28_gram474_left : Option (Grid 12) := box12112_28_gram474_leftRows.map Grid.ofRows
private theorem box12112_28_gram474_left_eq : splitChild? row12112Orientation.signs box12112_28_gram474_run0 0 0 3 6 (-49615230648674) false = box12112_28_gram474_left := by decide +kernel

private def box12112_28_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram474_run0 0 0 3 6 (-49615230648674) true).map Grid.toRows)
private def box12112_28_gram474_right : Option (Grid 12) := box12112_28_gram474_rightRows.map Grid.ofRows
private theorem box12112_28_gram474_right_eq : splitChild? row12112Orientation.signs box12112_28_gram474_run0 0 0 3 6 (-49615230648674) true = box12112_28_gram474_right := by decide +kernel

private def box12112_28_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram474_left.bind (run row12112Orientation.signs 3 0x936292839362))).map Grid.toRows)
private def box12112_28_gram475_run0 : Option (Grid 12) := box12112_28_gram475_run0Rows.map Grid.ofRows
private theorem box12112_28_gram475_run0_eq : (box12112_28_gram474_left.bind (run row12112Orientation.signs 3 0x936292839362)) = box12112_28_gram475_run0 := by decide +kernel

private theorem box12112_28_gram475_run : box12112_28_gram474_left.bind (run row12112Orientation.signs 3 0x936292839362) = box12112_28_gram475_run0 :=
  box12112_28_gram475_run0_eq

private def box12112_28_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram475_run0 0 0 2 8 (-51324154950002) false).map Grid.toRows)
private def box12112_28_gram475_left : Option (Grid 12) := box12112_28_gram475_leftRows.map Grid.ofRows
private theorem box12112_28_gram475_left_eq : splitChild? row12112Orientation.signs box12112_28_gram475_run0 0 0 2 8 (-51324154950002) false = box12112_28_gram475_left := by decide +kernel

private def box12112_28_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram475_run0 0 0 2 8 (-51324154950002) true).map Grid.toRows)
private def box12112_28_gram475_right : Option (Grid 12) := box12112_28_gram475_rightRows.map Grid.ofRows
private theorem box12112_28_gram475_right_eq : splitChild? row12112Orientation.signs box12112_28_gram475_run0 0 0 2 8 (-51324154950002) true = box12112_28_gram475_right := by decide +kernel

private def box12112_28_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram475_left.bind (run row12112Orientation.signs 2 0x42989283))).map Grid.toRows)
private def box12112_28_gram476_run0 : Option (Grid 12) := box12112_28_gram476_run0Rows.map Grid.ofRows
private theorem box12112_28_gram476_run0_eq : (box12112_28_gram475_left.bind (run row12112Orientation.signs 2 0x42989283)) = box12112_28_gram476_run0 := by decide +kernel

private theorem box12112_28_gram476_run : box12112_28_gram475_left.bind (run row12112Orientation.signs 2 0x42989283) = box12112_28_gram476_run0 :=
  box12112_28_gram476_run0_eq

private def box12112_28_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram476_run0 0 0 2 3 (44589032599919) false).map Grid.toRows)
private def box12112_28_gram476_left : Option (Grid 12) := box12112_28_gram476_leftRows.map Grid.ofRows
private theorem box12112_28_gram476_left_eq : splitChild? row12112Orientation.signs box12112_28_gram476_run0 0 0 2 3 (44589032599919) false = box12112_28_gram476_left := by decide +kernel

private def box12112_28_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram476_run0 0 0 2 3 (44589032599919) true).map Grid.toRows)
private def box12112_28_gram476_right : Option (Grid 12) := box12112_28_gram476_rightRows.map Grid.ofRows
private theorem box12112_28_gram476_right_eq : splitChild? row12112Orientation.signs box12112_28_gram476_run0 0 0 2 3 (44589032599919) true = box12112_28_gram476_right := by decide +kernel

private def box12112_28_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram476_left.bind (run row12112Orientation.signs 9 0x32b7b276768372838263863263b776838632))).map Grid.toRows)
private def box12112_28_gram477_run0 : Option (Grid 12) := box12112_28_gram477_run0Rows.map Grid.ofRows
private theorem box12112_28_gram477_run0_eq : (box12112_28_gram476_left.bind (run row12112Orientation.signs 9 0x32b7b276768372838263863263b776838632)) = box12112_28_gram477_run0 := by decide +kernel

private theorem box12112_28_gram477_run : box12112_28_gram476_left.bind (run row12112Orientation.signs 9 0x32b7b276768372838263863263b776838632) = box12112_28_gram477_run0 :=
  box12112_28_gram477_run0_eq

def box12112_28_gram477 : Tree 12 := .close 9 0x32b7b276768372838263863263b776838632
private theorem box12112_28_gram477_checked : box12112_28_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram476_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram477_run (by decide +kernel)

private def box12112_28_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram476_right.bind (run row12112Orientation.signs 5 0x81438432813243212130))).map Grid.toRows)
private def box12112_28_gram478_run0 : Option (Grid 12) := box12112_28_gram478_run0Rows.map Grid.ofRows
private theorem box12112_28_gram478_run0_eq : (box12112_28_gram476_right.bind (run row12112Orientation.signs 5 0x81438432813243212130)) = box12112_28_gram478_run0 := by decide +kernel

private theorem box12112_28_gram478_run : box12112_28_gram476_right.bind (run row12112Orientation.signs 5 0x81438432813243212130) = box12112_28_gram478_run0 :=
  box12112_28_gram478_run0_eq

def box12112_28_gram478 : Tree 12 := .close 5 0x81438432813243212130
private theorem box12112_28_gram478_checked : box12112_28_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram476_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram478_run (by decide +kernel)

def box12112_28_gram476 : Tree 12 := .split 2 0x42989283 2 3 (44589032599919) box12112_28_gram477 box12112_28_gram478
private theorem box12112_28_gram476_checked : box12112_28_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram475_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram476_run box12112_28_gram476_left_eq box12112_28_gram476_right_eq box12112_28_gram477_checked box12112_28_gram478_checked

private def box12112_28_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram475_right.bind (run row12112Orientation.signs 9 0x814384328132432121304298328642859283))).map Grid.toRows)
private def box12112_28_gram479_run0 : Option (Grid 12) := box12112_28_gram479_run0Rows.map Grid.ofRows
private theorem box12112_28_gram479_run0_eq : (box12112_28_gram475_right.bind (run row12112Orientation.signs 9 0x814384328132432121304298328642859283)) = box12112_28_gram479_run0 := by decide +kernel

private theorem box12112_28_gram479_run : box12112_28_gram475_right.bind (run row12112Orientation.signs 9 0x814384328132432121304298328642859283) = box12112_28_gram479_run0 :=
  box12112_28_gram479_run0_eq

def box12112_28_gram479 : Tree 12 := .close 9 0x814384328132432121304298328642859283
private theorem box12112_28_gram479_checked : box12112_28_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram475_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram479_run (by decide +kernel)

def box12112_28_gram475 : Tree 12 := .split 3 0x936292839362 2 8 (-51324154950002) box12112_28_gram476 box12112_28_gram479
private theorem box12112_28_gram475_checked : box12112_28_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram474_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram475_run box12112_28_gram475_left_eq box12112_28_gram475_right_eq box12112_28_gram476_checked box12112_28_gram479_checked

private def box12112_28_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram474_right.bind (run row12112Orientation.signs 15 0x814343828432813284314321213042989286328682638163863261326130))).map Grid.toRows)
private def box12112_28_gram480_run0 : Option (Grid 12) := box12112_28_gram480_run0Rows.map Grid.ofRows
private theorem box12112_28_gram480_run0_eq : (box12112_28_gram474_right.bind (run row12112Orientation.signs 15 0x814343828432813284314321213042989286328682638163863261326130)) = box12112_28_gram480_run0 := by decide +kernel

private theorem box12112_28_gram480_run : box12112_28_gram474_right.bind (run row12112Orientation.signs 15 0x814343828432813284314321213042989286328682638163863261326130) = box12112_28_gram480_run0 :=
  box12112_28_gram480_run0_eq

def box12112_28_gram480 : Tree 12 := .close 15 0x814343828432813284314321213042989286328682638163863261326130
private theorem box12112_28_gram480_checked : box12112_28_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram474_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram480_run (by decide +kernel)

def box12112_28_gram474 : Tree 12 := .split 5 0x92866082863286526532 3 6 (-49615230648674) box12112_28_gram475 box12112_28_gram480
private theorem box12112_28_gram474_checked : box12112_28_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram473_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram474_run box12112_28_gram474_left_eq box12112_28_gram474_right_eq box12112_28_gram475_checked box12112_28_gram480_checked

private def box12112_28_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram473_right.bind (run row12112Orientation.signs 2 0x42102130))).map Grid.toRows)
private def box12112_28_gram481_run0 : Option (Grid 12) := box12112_28_gram481_run0Rows.map Grid.ofRows
private theorem box12112_28_gram481_run0_eq : (box12112_28_gram473_right.bind (run row12112Orientation.signs 2 0x42102130)) = box12112_28_gram481_run0 := by decide +kernel

private theorem box12112_28_gram481_run : box12112_28_gram473_right.bind (run row12112Orientation.signs 2 0x42102130) = box12112_28_gram481_run0 :=
  box12112_28_gram481_run0_eq

private def box12112_28_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram481_run0 0 0 3 6 (-49615230648674) false).map Grid.toRows)
private def box12112_28_gram481_left : Option (Grid 12) := box12112_28_gram481_leftRows.map Grid.ofRows
private theorem box12112_28_gram481_left_eq : splitChild? row12112Orientation.signs box12112_28_gram481_run0 0 0 3 6 (-49615230648674) false = box12112_28_gram481_left := by decide +kernel

private def box12112_28_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram481_run0 0 0 3 6 (-49615230648674) true).map Grid.toRows)
private def box12112_28_gram481_right : Option (Grid 12) := box12112_28_gram481_rightRows.map Grid.ofRows
private theorem box12112_28_gram481_right_eq : splitChild? row12112Orientation.signs box12112_28_gram481_run0 0 0 3 6 (-49615230648674) true = box12112_28_gram481_right := by decide +kernel

private theorem box12112_28_gram482_run : box12112_28_gram481_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram481_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram481_left

private def box12112_28_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram481_left 0 0 2 8 (-51324154950002) false).map Grid.toRows)
private def box12112_28_gram482_left : Option (Grid 12) := box12112_28_gram482_leftRows.map Grid.ofRows
private theorem box12112_28_gram482_left_eq : splitChild? row12112Orientation.signs box12112_28_gram481_left 0 0 2 8 (-51324154950002) false = box12112_28_gram482_left := by decide +kernel

private def box12112_28_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram481_left 0 0 2 8 (-51324154950002) true).map Grid.toRows)
private def box12112_28_gram482_right : Option (Grid 12) := box12112_28_gram482_rightRows.map Grid.ofRows
private theorem box12112_28_gram482_right_eq : splitChild? row12112Orientation.signs box12112_28_gram481_left 0 0 2 8 (-51324154950002) true = box12112_28_gram482_right := by decide +kernel

private def box12112_28_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram482_left.bind (run row12112Orientation.signs 7 0x2041423140314285438184218132))).map Grid.toRows)
private def box12112_28_gram483_run0 : Option (Grid 12) := box12112_28_gram483_run0Rows.map Grid.ofRows
private theorem box12112_28_gram483_run0_eq : (box12112_28_gram482_left.bind (run row12112Orientation.signs 7 0x2041423140314285438184218132)) = box12112_28_gram483_run0 := by decide +kernel

private theorem box12112_28_gram483_run : box12112_28_gram482_left.bind (run row12112Orientation.signs 7 0x2041423140314285438184218132) = box12112_28_gram483_run0 :=
  box12112_28_gram483_run0_eq

def box12112_28_gram483 : Tree 12 := .close 7 0x2041423140314285438184218132
private theorem box12112_28_gram483_checked : box12112_28_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram482_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram483_run (by decide +kernel)

private def box12112_28_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram482_right.bind (run row12112Orientation.signs 5 0x84318421432142858132))).map Grid.toRows)
private def box12112_28_gram484_run0 : Option (Grid 12) := box12112_28_gram484_run0Rows.map Grid.ofRows
private theorem box12112_28_gram484_run0_eq : (box12112_28_gram482_right.bind (run row12112Orientation.signs 5 0x84318421432142858132)) = box12112_28_gram484_run0 := by decide +kernel

private theorem box12112_28_gram484_run : box12112_28_gram482_right.bind (run row12112Orientation.signs 5 0x84318421432142858132) = box12112_28_gram484_run0 :=
  box12112_28_gram484_run0_eq

def box12112_28_gram484 : Tree 12 := .close 5 0x84318421432142858132
private theorem box12112_28_gram484_checked : box12112_28_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram482_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram484_run (by decide +kernel)

def box12112_28_gram482 : Tree 12 := .split 0 0x0 2 8 (-51324154950002) box12112_28_gram483 box12112_28_gram484
private theorem box12112_28_gram482_checked : box12112_28_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram481_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram482_run box12112_28_gram482_left_eq box12112_28_gram482_right_eq box12112_28_gram483_checked box12112_28_gram484_checked

private theorem box12112_28_gram485_run : box12112_28_gram481_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram481_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram481_right

private def box12112_28_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram481_right 0 0 2 8 (-51324154950002) false).map Grid.toRows)
private def box12112_28_gram485_left : Option (Grid 12) := box12112_28_gram485_leftRows.map Grid.ofRows
private theorem box12112_28_gram485_left_eq : splitChild? row12112Orientation.signs box12112_28_gram481_right 0 0 2 8 (-51324154950002) false = box12112_28_gram485_left := by decide +kernel

private def box12112_28_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram481_right 0 0 2 8 (-51324154950002) true).map Grid.toRows)
private def box12112_28_gram485_right : Option (Grid 12) := box12112_28_gram485_rightRows.map Grid.ofRows
private theorem box12112_28_gram485_right_eq : splitChild? row12112Orientation.signs box12112_28_gram481_right 0 0 2 8 (-51324154950002) true = box12112_28_gram485_right := by decide +kernel

private def box12112_28_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram485_left.bind (run row12112Orientation.signs 7 0x2041423140314285438184218132))).map Grid.toRows)
private def box12112_28_gram486_run0 : Option (Grid 12) := box12112_28_gram486_run0Rows.map Grid.ofRows
private theorem box12112_28_gram486_run0_eq : (box12112_28_gram485_left.bind (run row12112Orientation.signs 7 0x2041423140314285438184218132)) = box12112_28_gram486_run0 := by decide +kernel

private theorem box12112_28_gram486_run : box12112_28_gram485_left.bind (run row12112Orientation.signs 7 0x2041423140314285438184218132) = box12112_28_gram486_run0 :=
  box12112_28_gram486_run0_eq

def box12112_28_gram486 : Tree 12 := .close 7 0x2041423140314285438184218132
private theorem box12112_28_gram486_checked : box12112_28_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram485_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram486_run (by decide +kernel)

private def box12112_28_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram485_right.bind (run row12112Orientation.signs 5 0x84318421432142858132))).map Grid.toRows)
private def box12112_28_gram487_run0 : Option (Grid 12) := box12112_28_gram487_run0Rows.map Grid.ofRows
private theorem box12112_28_gram487_run0_eq : (box12112_28_gram485_right.bind (run row12112Orientation.signs 5 0x84318421432142858132)) = box12112_28_gram487_run0 := by decide +kernel

private theorem box12112_28_gram487_run : box12112_28_gram485_right.bind (run row12112Orientation.signs 5 0x84318421432142858132) = box12112_28_gram487_run0 :=
  box12112_28_gram487_run0_eq

def box12112_28_gram487 : Tree 12 := .close 5 0x84318421432142858132
private theorem box12112_28_gram487_checked : box12112_28_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram485_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram487_run (by decide +kernel)

def box12112_28_gram485 : Tree 12 := .split 0 0x0 2 8 (-51324154950002) box12112_28_gram486 box12112_28_gram487
private theorem box12112_28_gram485_checked : box12112_28_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram481_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram485_run box12112_28_gram485_left_eq box12112_28_gram485_right_eq box12112_28_gram486_checked box12112_28_gram487_checked

def box12112_28_gram481 : Tree 12 := .split 2 0x42102130 3 6 (-49615230648674) box12112_28_gram482 box12112_28_gram485
private theorem box12112_28_gram481_checked : box12112_28_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram473_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram481_run box12112_28_gram481_left_eq box12112_28_gram481_right_eq box12112_28_gram482_checked box12112_28_gram485_checked

def box12112_28_gram473 : Tree 12 := .split 1 0x4285 2 3 (60399702941129) box12112_28_gram474 box12112_28_gram481
theorem box12112_28_gram473_checked : box12112_28_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram379_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram473_run box12112_28_gram473_left_eq box12112_28_gram473_right_eq box12112_28_gram474_checked box12112_28_gram481_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
