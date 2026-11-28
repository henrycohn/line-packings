module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram381_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_30_gram491_run0 : Option (Grid 12) := box12112_30_gram491_run0Rows.map Grid.ofRows
private theorem box12112_30_gram491_run0_eq : (box12112_30_gram381_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_30_gram491_run0 := by decide +kernel

private theorem box12112_30_gram491_run : box12112_30_gram381_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_30_gram491_run0 :=
  box12112_30_gram491_run0_eq

private def box12112_30_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram491_run0 0 0 2 3 (61360521887359) false).map Grid.toRows)
private def box12112_30_gram491_left : Option (Grid 12) := box12112_30_gram491_leftRows.map Grid.ofRows
private theorem box12112_30_gram491_left_eq : splitChild? row12112Orientation.signs box12112_30_gram491_run0 0 0 2 3 (61360521887359) false = box12112_30_gram491_left := by decide +kernel

private def box12112_30_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram491_run0 0 0 2 3 (61360521887359) true).map Grid.toRows)
private def box12112_30_gram491_right : Option (Grid 12) := box12112_30_gram491_rightRows.map Grid.ofRows
private theorem box12112_30_gram491_right_eq : splitChild? row12112Orientation.signs box12112_30_gram491_run0 0 0 2 3 (61360521887359) true = box12112_30_gram491_right := by decide +kernel

private def box12112_30_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram491_left.bind (run row12112Orientation.signs 3 0x608286526532))).map Grid.toRows)
private def box12112_30_gram492_run0 : Option (Grid 12) := box12112_30_gram492_run0Rows.map Grid.ofRows
private theorem box12112_30_gram492_run0_eq : (box12112_30_gram491_left.bind (run row12112Orientation.signs 3 0x608286526532)) = box12112_30_gram492_run0 := by decide +kernel

private theorem box12112_30_gram492_run : box12112_30_gram491_left.bind (run row12112Orientation.signs 3 0x608286526532) = box12112_30_gram492_run0 :=
  box12112_30_gram492_run0_eq

private def box12112_30_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram492_run0 0 0 3 6 (-48581038289651) false).map Grid.toRows)
private def box12112_30_gram492_left : Option (Grid 12) := box12112_30_gram492_leftRows.map Grid.ofRows
private theorem box12112_30_gram492_left_eq : splitChild? row12112Orientation.signs box12112_30_gram492_run0 0 0 3 6 (-48581038289651) false = box12112_30_gram492_left := by decide +kernel

private def box12112_30_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram492_run0 0 0 3 6 (-48581038289651) true).map Grid.toRows)
private def box12112_30_gram492_right : Option (Grid 12) := box12112_30_gram492_rightRows.map Grid.ofRows
private theorem box12112_30_gram492_right_eq : splitChild? row12112Orientation.signs box12112_30_gram492_run0 0 0 3 6 (-48581038289651) true = box12112_30_gram492_right := by decide +kernel

private def box12112_30_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram492_left.bind (run row12112Orientation.signs 5 0x93629283936292868632))).map Grid.toRows)
private def box12112_30_gram493_run0 : Option (Grid 12) := box12112_30_gram493_run0Rows.map Grid.ofRows
private theorem box12112_30_gram493_run0_eq : (box12112_30_gram492_left.bind (run row12112Orientation.signs 5 0x93629283936292868632)) = box12112_30_gram493_run0 := by decide +kernel

private theorem box12112_30_gram493_run : box12112_30_gram492_left.bind (run row12112Orientation.signs 5 0x93629283936292868632) = box12112_30_gram493_run0 :=
  box12112_30_gram493_run0_eq

private def box12112_30_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram493_run0 0 0 2 8 (-52331092921399) false).map Grid.toRows)
private def box12112_30_gram493_left : Option (Grid 12) := box12112_30_gram493_leftRows.map Grid.ofRows
private theorem box12112_30_gram493_left_eq : splitChild? row12112Orientation.signs box12112_30_gram493_run0 0 0 2 8 (-52331092921399) false = box12112_30_gram493_left := by decide +kernel

private def box12112_30_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram493_run0 0 0 2 8 (-52331092921399) true).map Grid.toRows)
private def box12112_30_gram493_right : Option (Grid 12) := box12112_30_gram493_rightRows.map Grid.ofRows
private theorem box12112_30_gram493_right_eq : splitChild? row12112Orientation.signs box12112_30_gram493_run0 0 0 2 8 (-52331092921399) true = box12112_30_gram493_right := by decide +kernel

private def box12112_30_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram493_left.bind (run row12112Orientation.signs 2 0x42989283))).map Grid.toRows)
private def box12112_30_gram494_run0 : Option (Grid 12) := box12112_30_gram494_run0Rows.map Grid.ofRows
private theorem box12112_30_gram494_run0_eq : (box12112_30_gram493_left.bind (run row12112Orientation.signs 2 0x42989283)) = box12112_30_gram494_run0 := by decide +kernel

private theorem box12112_30_gram494_run : box12112_30_gram493_left.bind (run row12112Orientation.signs 2 0x42989283) = box12112_30_gram494_run0 :=
  box12112_30_gram494_run0_eq

private def box12112_30_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram494_run0 0 0 2 3 (45618446920480) false).map Grid.toRows)
private def box12112_30_gram494_left : Option (Grid 12) := box12112_30_gram494_leftRows.map Grid.ofRows
private theorem box12112_30_gram494_left_eq : splitChild? row12112Orientation.signs box12112_30_gram494_run0 0 0 2 3 (45618446920480) false = box12112_30_gram494_left := by decide +kernel

private def box12112_30_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram494_run0 0 0 2 3 (45618446920480) true).map Grid.toRows)
private def box12112_30_gram494_right : Option (Grid 12) := box12112_30_gram494_rightRows.map Grid.ofRows
private theorem box12112_30_gram494_right_eq : splitChild? row12112Orientation.signs box12112_30_gram494_run0 0 0 2 3 (45618446920480) true = box12112_30_gram494_right := by decide +kernel

private def box12112_30_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram494_left.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632))).map Grid.toRows)
private def box12112_30_gram495_run0 : Option (Grid 12) := box12112_30_gram495_run0Rows.map Grid.ofRows
private theorem box12112_30_gram495_run0_eq : (box12112_30_gram494_left.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632)) = box12112_30_gram495_run0 := by decide +kernel

private theorem box12112_30_gram495_run : box12112_30_gram494_left.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632) = box12112_30_gram495_run0 :=
  box12112_30_gram495_run0_eq

def box12112_30_gram495 : Tree 12 := .close 6 0x63b77683863263b776838632
private theorem box12112_30_gram495_checked : box12112_30_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram494_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram495_run (by decide +kernel)

private def box12112_30_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram494_right.bind (run row12112Orientation.signs 5 0x21838143843243212130))).map Grid.toRows)
private def box12112_30_gram496_run0 : Option (Grid 12) := box12112_30_gram496_run0Rows.map Grid.ofRows
private theorem box12112_30_gram496_run0_eq : (box12112_30_gram494_right.bind (run row12112Orientation.signs 5 0x21838143843243212130)) = box12112_30_gram496_run0 := by decide +kernel

private theorem box12112_30_gram496_run : box12112_30_gram494_right.bind (run row12112Orientation.signs 5 0x21838143843243212130) = box12112_30_gram496_run0 :=
  box12112_30_gram496_run0_eq

def box12112_30_gram496 : Tree 12 := .close 5 0x21838143843243212130
private theorem box12112_30_gram496_checked : box12112_30_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram494_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram496_run (by decide +kernel)

def box12112_30_gram494 : Tree 12 := .split 2 0x42989283 2 3 (45618446920480) box12112_30_gram495 box12112_30_gram496
private theorem box12112_30_gram494_checked : box12112_30_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram493_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram494_run box12112_30_gram494_left_eq box12112_30_gram494_right_eq box12112_30_gram495_checked box12112_30_gram496_checked

private def box12112_30_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram493_right.bind (run row12112Orientation.signs 9 0x814384328132432121304298328642859283))).map Grid.toRows)
private def box12112_30_gram497_run0 : Option (Grid 12) := box12112_30_gram497_run0Rows.map Grid.ofRows
private theorem box12112_30_gram497_run0_eq : (box12112_30_gram493_right.bind (run row12112Orientation.signs 9 0x814384328132432121304298328642859283)) = box12112_30_gram497_run0 := by decide +kernel

private theorem box12112_30_gram497_run : box12112_30_gram493_right.bind (run row12112Orientation.signs 9 0x814384328132432121304298328642859283) = box12112_30_gram497_run0 :=
  box12112_30_gram497_run0_eq

def box12112_30_gram497 : Tree 12 := .close 9 0x814384328132432121304298328642859283
private theorem box12112_30_gram497_checked : box12112_30_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram493_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram497_run (by decide +kernel)

def box12112_30_gram493 : Tree 12 := .split 5 0x93629283936292868632 2 8 (-52331092921399) box12112_30_gram494 box12112_30_gram497
private theorem box12112_30_gram493_checked : box12112_30_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram492_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram493_run box12112_30_gram493_left_eq box12112_30_gram493_right_eq box12112_30_gram494_checked box12112_30_gram497_checked

private def box12112_30_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram492_right.bind (run row12112Orientation.signs 13 0x8643843143212130429863b79286328676838163863261326130))).map Grid.toRows)
private def box12112_30_gram498_run0 : Option (Grid 12) := box12112_30_gram498_run0Rows.map Grid.ofRows
private theorem box12112_30_gram498_run0_eq : (box12112_30_gram492_right.bind (run row12112Orientation.signs 13 0x8643843143212130429863b79286328676838163863261326130)) = box12112_30_gram498_run0 := by decide +kernel

private theorem box12112_30_gram498_run : box12112_30_gram492_right.bind (run row12112Orientation.signs 13 0x8643843143212130429863b79286328676838163863261326130) = box12112_30_gram498_run0 :=
  box12112_30_gram498_run0_eq

def box12112_30_gram498 : Tree 12 := .close 13 0x8643843143212130429863b79286328676838163863261326130
private theorem box12112_30_gram498_checked : box12112_30_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram492_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram498_run (by decide +kernel)

def box12112_30_gram492 : Tree 12 := .split 3 0x608286526532 3 6 (-48581038289651) box12112_30_gram493 box12112_30_gram498
private theorem box12112_30_gram492_checked : box12112_30_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram491_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram492_run box12112_30_gram492_left_eq box12112_30_gram492_right_eq box12112_30_gram493_checked box12112_30_gram498_checked

private def box12112_30_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram491_right.bind (run row12112Orientation.signs 2 0x42102130))).map Grid.toRows)
private def box12112_30_gram499_run0 : Option (Grid 12) := box12112_30_gram499_run0Rows.map Grid.ofRows
private theorem box12112_30_gram499_run0_eq : (box12112_30_gram491_right.bind (run row12112Orientation.signs 2 0x42102130)) = box12112_30_gram499_run0 := by decide +kernel

private theorem box12112_30_gram499_run : box12112_30_gram491_right.bind (run row12112Orientation.signs 2 0x42102130) = box12112_30_gram499_run0 :=
  box12112_30_gram499_run0_eq

private def box12112_30_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram499_run0 0 0 3 6 (-48581038289651) false).map Grid.toRows)
private def box12112_30_gram499_left : Option (Grid 12) := box12112_30_gram499_leftRows.map Grid.ofRows
private theorem box12112_30_gram499_left_eq : splitChild? row12112Orientation.signs box12112_30_gram499_run0 0 0 3 6 (-48581038289651) false = box12112_30_gram499_left := by decide +kernel

private def box12112_30_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram499_run0 0 0 3 6 (-48581038289651) true).map Grid.toRows)
private def box12112_30_gram499_right : Option (Grid 12) := box12112_30_gram499_rightRows.map Grid.ofRows
private theorem box12112_30_gram499_right_eq : splitChild? row12112Orientation.signs box12112_30_gram499_run0 0 0 3 6 (-48581038289651) true = box12112_30_gram499_right := by decide +kernel

private theorem box12112_30_gram500_run : box12112_30_gram499_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram499_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram499_left

private def box12112_30_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram499_left 0 0 2 8 (-52331092921399) false).map Grid.toRows)
private def box12112_30_gram500_left : Option (Grid 12) := box12112_30_gram500_leftRows.map Grid.ofRows
private theorem box12112_30_gram500_left_eq : splitChild? row12112Orientation.signs box12112_30_gram499_left 0 0 2 8 (-52331092921399) false = box12112_30_gram500_left := by decide +kernel

private def box12112_30_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram499_left 0 0 2 8 (-52331092921399) true).map Grid.toRows)
private def box12112_30_gram500_right : Option (Grid 12) := box12112_30_gram500_rightRows.map Grid.ofRows
private theorem box12112_30_gram500_right_eq : splitChild? row12112Orientation.signs box12112_30_gram499_left 0 0 2 8 (-52331092921399) true = box12112_30_gram500_right := by decide +kernel

private def box12112_30_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram500_left.bind (run row12112Orientation.signs 7 0x2041423140314285438184218132))).map Grid.toRows)
private def box12112_30_gram501_run0 : Option (Grid 12) := box12112_30_gram501_run0Rows.map Grid.ofRows
private theorem box12112_30_gram501_run0_eq : (box12112_30_gram500_left.bind (run row12112Orientation.signs 7 0x2041423140314285438184218132)) = box12112_30_gram501_run0 := by decide +kernel

private theorem box12112_30_gram501_run : box12112_30_gram500_left.bind (run row12112Orientation.signs 7 0x2041423140314285438184218132) = box12112_30_gram501_run0 :=
  box12112_30_gram501_run0_eq

def box12112_30_gram501 : Tree 12 := .close 7 0x2041423140314285438184218132
private theorem box12112_30_gram501_checked : box12112_30_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram500_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram501_run (by decide +kernel)

private def box12112_30_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram500_right.bind (run row12112Orientation.signs 5 0x84318421432142858132))).map Grid.toRows)
private def box12112_30_gram502_run0 : Option (Grid 12) := box12112_30_gram502_run0Rows.map Grid.ofRows
private theorem box12112_30_gram502_run0_eq : (box12112_30_gram500_right.bind (run row12112Orientation.signs 5 0x84318421432142858132)) = box12112_30_gram502_run0 := by decide +kernel

private theorem box12112_30_gram502_run : box12112_30_gram500_right.bind (run row12112Orientation.signs 5 0x84318421432142858132) = box12112_30_gram502_run0 :=
  box12112_30_gram502_run0_eq

def box12112_30_gram502 : Tree 12 := .close 5 0x84318421432142858132
private theorem box12112_30_gram502_checked : box12112_30_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram500_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram502_run (by decide +kernel)

def box12112_30_gram500 : Tree 12 := .split 0 0x0 2 8 (-52331092921399) box12112_30_gram501 box12112_30_gram502
private theorem box12112_30_gram500_checked : box12112_30_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram499_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram500_run box12112_30_gram500_left_eq box12112_30_gram500_right_eq box12112_30_gram501_checked box12112_30_gram502_checked

private theorem box12112_30_gram503_run : box12112_30_gram499_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram499_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram499_right

private def box12112_30_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram499_right 0 0 2 8 (-52331092921399) false).map Grid.toRows)
private def box12112_30_gram503_left : Option (Grid 12) := box12112_30_gram503_leftRows.map Grid.ofRows
private theorem box12112_30_gram503_left_eq : splitChild? row12112Orientation.signs box12112_30_gram499_right 0 0 2 8 (-52331092921399) false = box12112_30_gram503_left := by decide +kernel

private def box12112_30_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram499_right 0 0 2 8 (-52331092921399) true).map Grid.toRows)
private def box12112_30_gram503_right : Option (Grid 12) := box12112_30_gram503_rightRows.map Grid.ofRows
private theorem box12112_30_gram503_right_eq : splitChild? row12112Orientation.signs box12112_30_gram499_right 0 0 2 8 (-52331092921399) true = box12112_30_gram503_right := by decide +kernel

private def box12112_30_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram503_left.bind (run row12112Orientation.signs 7 0x2041423140314285438184218132))).map Grid.toRows)
private def box12112_30_gram504_run0 : Option (Grid 12) := box12112_30_gram504_run0Rows.map Grid.ofRows
private theorem box12112_30_gram504_run0_eq : (box12112_30_gram503_left.bind (run row12112Orientation.signs 7 0x2041423140314285438184218132)) = box12112_30_gram504_run0 := by decide +kernel

private theorem box12112_30_gram504_run : box12112_30_gram503_left.bind (run row12112Orientation.signs 7 0x2041423140314285438184218132) = box12112_30_gram504_run0 :=
  box12112_30_gram504_run0_eq

def box12112_30_gram504 : Tree 12 := .close 7 0x2041423140314285438184218132
private theorem box12112_30_gram504_checked : box12112_30_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram503_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram504_run (by decide +kernel)

private def box12112_30_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram503_right.bind (run row12112Orientation.signs 5 0x84318421432142858132))).map Grid.toRows)
private def box12112_30_gram505_run0 : Option (Grid 12) := box12112_30_gram505_run0Rows.map Grid.ofRows
private theorem box12112_30_gram505_run0_eq : (box12112_30_gram503_right.bind (run row12112Orientation.signs 5 0x84318421432142858132)) = box12112_30_gram505_run0 := by decide +kernel

private theorem box12112_30_gram505_run : box12112_30_gram503_right.bind (run row12112Orientation.signs 5 0x84318421432142858132) = box12112_30_gram505_run0 :=
  box12112_30_gram505_run0_eq

def box12112_30_gram505 : Tree 12 := .close 5 0x84318421432142858132
private theorem box12112_30_gram505_checked : box12112_30_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram503_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram505_run (by decide +kernel)

def box12112_30_gram503 : Tree 12 := .split 0 0x0 2 8 (-52331092921399) box12112_30_gram504 box12112_30_gram505
private theorem box12112_30_gram503_checked : box12112_30_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram499_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram503_run box12112_30_gram503_left_eq box12112_30_gram503_right_eq box12112_30_gram504_checked box12112_30_gram505_checked

def box12112_30_gram499 : Tree 12 := .split 2 0x42102130 3 6 (-48581038289651) box12112_30_gram500 box12112_30_gram503
private theorem box12112_30_gram499_checked : box12112_30_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram491_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram499_run box12112_30_gram499_left_eq box12112_30_gram499_right_eq box12112_30_gram500_checked box12112_30_gram503_checked

def box12112_30_gram491 : Tree 12 := .split 1 0x4285 2 3 (61360521887359) box12112_30_gram492 box12112_30_gram499
theorem box12112_30_gram491_checked : box12112_30_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram381_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram491_run box12112_30_gram491_left_eq box12112_30_gram491_right_eq box12112_30_gram492_checked box12112_30_gram499_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
