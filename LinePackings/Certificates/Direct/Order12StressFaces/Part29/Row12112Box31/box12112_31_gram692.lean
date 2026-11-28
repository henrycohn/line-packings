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
private def box12112_31_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram548_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_31_gram692_run0 : Option (Grid 12) := box12112_31_gram692_run0Rows.map Grid.ofRows
private theorem box12112_31_gram692_run0_eq : (box12112_31_gram548_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_31_gram692_run0 := by decide +kernel

private theorem box12112_31_gram692_run : box12112_31_gram548_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_31_gram692_run0 :=
  box12112_31_gram692_run0_eq

private def box12112_31_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram692_run0 0 0 2 3 (61841567770967) false).map Grid.toRows)
private def box12112_31_gram692_left : Option (Grid 12) := box12112_31_gram692_leftRows.map Grid.ofRows
private theorem box12112_31_gram692_left_eq : splitChild? row12112Orientation.signs box12112_31_gram692_run0 0 0 2 3 (61841567770967) false = box12112_31_gram692_left := by decide +kernel

private def box12112_31_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram692_run0 0 0 2 3 (61841567770967) true).map Grid.toRows)
private def box12112_31_gram692_right : Option (Grid 12) := box12112_31_gram692_rightRows.map Grid.ofRows
private theorem box12112_31_gram692_right_eq : splitChild? row12112Orientation.signs box12112_31_gram692_run0 0 0 2 3 (61841567770967) true = box12112_31_gram692_right := by decide +kernel

private def box12112_31_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram692_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_31_gram693_run0 : Option (Grid 12) := box12112_31_gram693_run0Rows.map Grid.ofRows
private theorem box12112_31_gram693_run0_eq : (box12112_31_gram692_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_31_gram693_run0 := by decide +kernel

private theorem box12112_31_gram693_run : box12112_31_gram692_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_31_gram693_run0 :=
  box12112_31_gram693_run0_eq

def box12112_31_gram693 : Tree 12 := .close 3 0x865286326532
private theorem box12112_31_gram693_checked : box12112_31_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram692_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram693_run (by decide +kernel)

private def box12112_31_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram692_right.bind (run row12112Orientation.signs 6 0x612042109286865265322130))).map Grid.toRows)
private def box12112_31_gram694_run0 : Option (Grid 12) := box12112_31_gram694_run0Rows.map Grid.ofRows
private theorem box12112_31_gram694_run0_eq : (box12112_31_gram692_right.bind (run row12112Orientation.signs 6 0x612042109286865265322130)) = box12112_31_gram694_run0 := by decide +kernel

private theorem box12112_31_gram694_run : box12112_31_gram692_right.bind (run row12112Orientation.signs 6 0x612042109286865265322130) = box12112_31_gram694_run0 :=
  box12112_31_gram694_run0_eq

private def box12112_31_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram694_run0 0 0 3 6 (-1196154629920) false).map Grid.toRows)
private def box12112_31_gram694_left : Option (Grid 12) := box12112_31_gram694_leftRows.map Grid.ofRows
private theorem box12112_31_gram694_left_eq : splitChild? row12112Orientation.signs box12112_31_gram694_run0 0 0 3 6 (-1196154629920) false = box12112_31_gram694_left := by decide +kernel

private def box12112_31_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram694_run0 0 0 3 6 (-1196154629920) true).map Grid.toRows)
private def box12112_31_gram694_right : Option (Grid 12) := box12112_31_gram694_rightRows.map Grid.ofRows
private theorem box12112_31_gram694_right_eq : splitChild? row12112Orientation.signs box12112_31_gram694_run0 0 0 3 6 (-1196154629920) true = box12112_31_gram694_right := by decide +kernel

private theorem box12112_31_gram695_run : box12112_31_gram694_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram694_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram694_left

private def box12112_31_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram694_left 0 0 2 8 (-52835198318172) false).map Grid.toRows)
private def box12112_31_gram695_left : Option (Grid 12) := box12112_31_gram695_leftRows.map Grid.ofRows
private theorem box12112_31_gram695_left_eq : splitChild? row12112Orientation.signs box12112_31_gram694_left 0 0 2 8 (-52835198318172) false = box12112_31_gram695_left := by decide +kernel

private def box12112_31_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram694_left 0 0 2 8 (-52835198318172) true).map Grid.toRows)
private def box12112_31_gram695_right : Option (Grid 12) := box12112_31_gram695_rightRows.map Grid.ofRows
private theorem box12112_31_gram695_right_eq : splitChild? row12112Orientation.signs box12112_31_gram694_left 0 0 2 8 (-52835198318172) true = box12112_31_gram695_right := by decide +kernel

private theorem box12112_31_gram696_run : box12112_31_gram695_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram695_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram695_left

private def box12112_31_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram695_left 0 0 2 3 (77549299592455) false).map Grid.toRows)
private def box12112_31_gram696_left : Option (Grid 12) := box12112_31_gram696_leftRows.map Grid.ofRows
private theorem box12112_31_gram696_left_eq : splitChild? row12112Orientation.signs box12112_31_gram695_left 0 0 2 3 (77549299592455) false = box12112_31_gram696_left := by decide +kernel

private def box12112_31_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram695_left 0 0 2 3 (77549299592455) true).map Grid.toRows)
private def box12112_31_gram696_right : Option (Grid 12) := box12112_31_gram696_rightRows.map Grid.ofRows
private theorem box12112_31_gram696_right_eq : splitChild? row12112Orientation.signs box12112_31_gram695_left 0 0 2 3 (77549299592455) true = box12112_31_gram696_right := by decide +kernel

private def box12112_31_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram696_left.bind (run row12112Orientation.signs 5 0x41838463863281324321))).map Grid.toRows)
private def box12112_31_gram697_run0 : Option (Grid 12) := box12112_31_gram697_run0Rows.map Grid.ofRows
private theorem box12112_31_gram697_run0_eq : (box12112_31_gram696_left.bind (run row12112Orientation.signs 5 0x41838463863281324321)) = box12112_31_gram697_run0 := by decide +kernel

private theorem box12112_31_gram697_run : box12112_31_gram696_left.bind (run row12112Orientation.signs 5 0x41838463863281324321) = box12112_31_gram697_run0 :=
  box12112_31_gram697_run0_eq

def box12112_31_gram697 : Tree 12 := .close 5 0x41838463863281324321
private theorem box12112_31_gram697_checked : box12112_31_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram696_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram697_run (by decide +kernel)

private def box12112_31_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram696_right.bind (run row12112Orientation.signs 10 0x6321619464838453918286328132613243212130))).map Grid.toRows)
private def box12112_31_gram698_run0 : Option (Grid 12) := box12112_31_gram698_run0Rows.map Grid.ofRows
private theorem box12112_31_gram698_run0_eq : (box12112_31_gram696_right.bind (run row12112Orientation.signs 10 0x6321619464838453918286328132613243212130)) = box12112_31_gram698_run0 := by decide +kernel

private theorem box12112_31_gram698_run : box12112_31_gram696_right.bind (run row12112Orientation.signs 10 0x6321619464838453918286328132613243212130) = box12112_31_gram698_run0 :=
  box12112_31_gram698_run0_eq

def box12112_31_gram698 : Tree 12 := .close 10 0x6321619464838453918286328132613243212130
private theorem box12112_31_gram698_checked : box12112_31_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram696_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram698_run (by decide +kernel)

def box12112_31_gram696 : Tree 12 := .split 0 0x0 2 3 (77549299592455) box12112_31_gram697 box12112_31_gram698
private theorem box12112_31_gram696_checked : box12112_31_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram695_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram696_run box12112_31_gram696_left_eq box12112_31_gram696_right_eq box12112_31_gram697_checked box12112_31_gram698_checked

private def box12112_31_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram695_right.bind (run row12112Orientation.signs 5 0x84318421432142858132))).map Grid.toRows)
private def box12112_31_gram699_run0 : Option (Grid 12) := box12112_31_gram699_run0Rows.map Grid.ofRows
private theorem box12112_31_gram699_run0_eq : (box12112_31_gram695_right.bind (run row12112Orientation.signs 5 0x84318421432142858132)) = box12112_31_gram699_run0 := by decide +kernel

private theorem box12112_31_gram699_run : box12112_31_gram695_right.bind (run row12112Orientation.signs 5 0x84318421432142858132) = box12112_31_gram699_run0 :=
  box12112_31_gram699_run0_eq

def box12112_31_gram699 : Tree 12 := .close 5 0x84318421432142858132
private theorem box12112_31_gram699_checked : box12112_31_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram695_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram699_run (by decide +kernel)

def box12112_31_gram695 : Tree 12 := .split 0 0x0 2 8 (-52835198318172) box12112_31_gram696 box12112_31_gram699
private theorem box12112_31_gram695_checked : box12112_31_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram694_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram695_run box12112_31_gram695_left_eq box12112_31_gram695_right_eq box12112_31_gram696_checked box12112_31_gram699_checked

private def box12112_31_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram694_right.bind (run row12112Orientation.signs 3 0x928686526532))).map Grid.toRows)
private def box12112_31_gram700_run0 : Option (Grid 12) := box12112_31_gram700_run0Rows.map Grid.ofRows
private theorem box12112_31_gram700_run0_eq : (box12112_31_gram694_right.bind (run row12112Orientation.signs 3 0x928686526532)) = box12112_31_gram700_run0 := by decide +kernel

private theorem box12112_31_gram700_run : box12112_31_gram694_right.bind (run row12112Orientation.signs 3 0x928686526532) = box12112_31_gram700_run0 :=
  box12112_31_gram700_run0_eq

private def box12112_31_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram700_run0 0 0 2 8 (-52835198318172) false).map Grid.toRows)
private def box12112_31_gram700_left : Option (Grid 12) := box12112_31_gram700_leftRows.map Grid.ofRows
private theorem box12112_31_gram700_left_eq : splitChild? row12112Orientation.signs box12112_31_gram700_run0 0 0 2 8 (-52835198318172) false = box12112_31_gram700_left := by decide +kernel

private def box12112_31_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram700_run0 0 0 2 8 (-52835198318172) true).map Grid.toRows)
private def box12112_31_gram700_right : Option (Grid 12) := box12112_31_gram700_rightRows.map Grid.ofRows
private theorem box12112_31_gram700_right_eq : splitChild? row12112Orientation.signs box12112_31_gram700_run0 0 0 2 8 (-52835198318172) true = box12112_31_gram700_right := by decide +kernel

private theorem box12112_31_gram701_run : box12112_31_gram700_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram700_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram700_left

private def box12112_31_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram700_left 0 0 2 3 (77549299592455) false).map Grid.toRows)
private def box12112_31_gram701_left : Option (Grid 12) := box12112_31_gram701_leftRows.map Grid.ofRows
private theorem box12112_31_gram701_left_eq : splitChild? row12112Orientation.signs box12112_31_gram700_left 0 0 2 3 (77549299592455) false = box12112_31_gram701_left := by decide +kernel

private def box12112_31_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram700_left 0 0 2 3 (77549299592455) true).map Grid.toRows)
private def box12112_31_gram701_right : Option (Grid 12) := box12112_31_gram701_rightRows.map Grid.ofRows
private theorem box12112_31_gram701_right_eq : splitChild? row12112Orientation.signs box12112_31_gram700_left 0 0 2 3 (77549299592455) true = box12112_31_gram701_right := by decide +kernel

private def box12112_31_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram701_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_31_gram702_run0 : Option (Grid 12) := box12112_31_gram702_run0Rows.map Grid.ofRows
private theorem box12112_31_gram702_run0_eq : (box12112_31_gram701_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_31_gram702_run0 := by decide +kernel

private theorem box12112_31_gram702_run : box12112_31_gram701_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_31_gram702_run0 :=
  box12112_31_gram702_run0_eq

def box12112_31_gram702 : Tree 12 := .close 1 0x8632
private theorem box12112_31_gram702_checked : box12112_31_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram701_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram702_run (by decide +kernel)

private def box12112_31_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram701_right.bind (run row12112Orientation.signs 10 0x6194648384535382918261828632813243212130))).map Grid.toRows)
private def box12112_31_gram703_run0 : Option (Grid 12) := box12112_31_gram703_run0Rows.map Grid.ofRows
private theorem box12112_31_gram703_run0_eq : (box12112_31_gram701_right.bind (run row12112Orientation.signs 10 0x6194648384535382918261828632813243212130)) = box12112_31_gram703_run0 := by decide +kernel

private theorem box12112_31_gram703_run : box12112_31_gram701_right.bind (run row12112Orientation.signs 10 0x6194648384535382918261828632813243212130) = box12112_31_gram703_run0 :=
  box12112_31_gram703_run0_eq

def box12112_31_gram703 : Tree 12 := .close 10 0x6194648384535382918261828632813243212130
private theorem box12112_31_gram703_checked : box12112_31_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram701_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram703_run (by decide +kernel)

def box12112_31_gram701 : Tree 12 := .split 0 0x0 2 3 (77549299592455) box12112_31_gram702 box12112_31_gram703
private theorem box12112_31_gram701_checked : box12112_31_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram700_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram701_run box12112_31_gram701_left_eq box12112_31_gram701_right_eq box12112_31_gram702_checked box12112_31_gram703_checked

private def box12112_31_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram700_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_31_gram704_run0 : Option (Grid 12) := box12112_31_gram704_run0Rows.map Grid.ofRows
private theorem box12112_31_gram704_run0_eq : (box12112_31_gram700_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_31_gram704_run0 := by decide +kernel

private theorem box12112_31_gram704_run : box12112_31_gram700_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_31_gram704_run0 :=
  box12112_31_gram704_run0_eq

def box12112_31_gram704 : Tree 12 := .close 2 0x86528632
private theorem box12112_31_gram704_checked : box12112_31_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram700_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram704_run (by decide +kernel)

def box12112_31_gram700 : Tree 12 := .split 3 0x928686526532 2 8 (-52835198318172) box12112_31_gram701 box12112_31_gram704
private theorem box12112_31_gram700_checked : box12112_31_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram694_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram700_run box12112_31_gram700_left_eq box12112_31_gram700_right_eq box12112_31_gram701_checked box12112_31_gram704_checked

def box12112_31_gram694 : Tree 12 := .split 6 0x612042109286865265322130 3 6 (-1196154629920) box12112_31_gram695 box12112_31_gram700
private theorem box12112_31_gram694_checked : box12112_31_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram692_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram694_run box12112_31_gram694_left_eq box12112_31_gram694_right_eq box12112_31_gram695_checked box12112_31_gram700_checked

def box12112_31_gram692 : Tree 12 := .split 1 0x4285 2 3 (61841567770967) box12112_31_gram693 box12112_31_gram694
theorem box12112_31_gram692_checked : box12112_31_gram692.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram548_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram692_run box12112_31_gram692_left_eq box12112_31_gram692_right_eq box12112_31_gram693_checked box12112_31_gram694_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
