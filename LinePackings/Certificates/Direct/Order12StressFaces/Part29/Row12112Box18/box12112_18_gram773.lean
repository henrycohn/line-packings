module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_18_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram731_right.bind (run row12112Orientation.signs 2 0x86736132))).map Grid.toRows)
private def box12112_18_gram773_run0 : Option (Grid 12) := box12112_18_gram773_run0Rows.map Grid.ofRows
private theorem box12112_18_gram773_run0_eq : (box12112_18_gram731_right.bind (run row12112Orientation.signs 2 0x86736132)) = box12112_18_gram773_run0 := by decide +kernel

private theorem box12112_18_gram773_run : box12112_18_gram731_right.bind (run row12112Orientation.signs 2 0x86736132) = box12112_18_gram773_run0 :=
  box12112_18_gram773_run0_eq

private def box12112_18_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram773_run0 0 0 2 8 (-69312436210029) false).map Grid.toRows)
private def box12112_18_gram773_left : Option (Grid 12) := box12112_18_gram773_leftRows.map Grid.ofRows
private theorem box12112_18_gram773_left_eq : splitChild? row12112Orientation.signs box12112_18_gram773_run0 0 0 2 8 (-69312436210029) false = box12112_18_gram773_left := by decide +kernel

private def box12112_18_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram773_run0 0 0 2 8 (-69312436210029) true).map Grid.toRows)
private def box12112_18_gram773_right : Option (Grid 12) := box12112_18_gram773_rightRows.map Grid.ofRows
private theorem box12112_18_gram773_right_eq : splitChild? row12112Orientation.signs box12112_18_gram773_run0 0 0 2 8 (-69312436210029) true = box12112_18_gram773_right := by decide +kernel

private def box12112_18_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram773_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_18_gram774_run0 : Option (Grid 12) := box12112_18_gram774_run0Rows.map Grid.ofRows
private theorem box12112_18_gram774_run0_eq : (box12112_18_gram773_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_18_gram774_run0 := by decide +kernel

private theorem box12112_18_gram774_run : box12112_18_gram773_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_18_gram774_run0 :=
  box12112_18_gram774_run0_eq

private def box12112_18_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram774_run0 0 0 3 6 (88208937866328) false).map Grid.toRows)
private def box12112_18_gram774_left : Option (Grid 12) := box12112_18_gram774_leftRows.map Grid.ofRows
private theorem box12112_18_gram774_left_eq : splitChild? row12112Orientation.signs box12112_18_gram774_run0 0 0 3 6 (88208937866328) false = box12112_18_gram774_left := by decide +kernel

private def box12112_18_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram774_run0 0 0 3 6 (88208937866328) true).map Grid.toRows)
private def box12112_18_gram774_right : Option (Grid 12) := box12112_18_gram774_rightRows.map Grid.ofRows
private theorem box12112_18_gram774_right_eq : splitChild? row12112Orientation.signs box12112_18_gram774_run0 0 0 3 6 (88208937866328) true = box12112_18_gram774_right := by decide +kernel

private def box12112_18_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram774_left.bind (run row12112Orientation.signs 12 0x42104031439191629271b16086739163b063936261326032))).map Grid.toRows)
private def box12112_18_gram775_run0 : Option (Grid 12) := box12112_18_gram775_run0Rows.map Grid.ofRows
private theorem box12112_18_gram775_run0_eq : (box12112_18_gram774_left.bind (run row12112Orientation.signs 12 0x42104031439191629271b16086739163b063936261326032)) = box12112_18_gram775_run0 := by decide +kernel

private theorem box12112_18_gram775_run : box12112_18_gram774_left.bind (run row12112Orientation.signs 12 0x42104031439191629271b16086739163b063936261326032) = box12112_18_gram775_run0 :=
  box12112_18_gram775_run0_eq

private def box12112_18_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram775_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram775_left : Option (Grid 12) := box12112_18_gram775_leftRows.map Grid.ofRows
private theorem box12112_18_gram775_left_eq : splitChild? row12112Orientation.signs box12112_18_gram775_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram775_left := by decide +kernel

private def box12112_18_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram775_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram775_right : Option (Grid 12) := box12112_18_gram775_rightRows.map Grid.ofRows
private theorem box12112_18_gram775_right_eq : splitChild? row12112Orientation.signs box12112_18_gram775_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram775_right := by decide +kernel

private def box12112_18_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram775_left.bind (run row12112Orientation.signs 27 0xb172b142b432b2614261b1a4a1946194b172a142b4326432432142304296b26340634031432164304230403143214391936292717283))).map Grid.toRows)
private def box12112_18_gram776_run0 : Option (Grid 12) := box12112_18_gram776_run0Rows.map Grid.ofRows
private theorem box12112_18_gram776_run0_eq : (box12112_18_gram775_left.bind (run row12112Orientation.signs 27 0xb172b142b432b2614261b1a4a1946194b172a142b4326432432142304296b26340634031432164304230403143214391936292717283)) = box12112_18_gram776_run0 := by decide +kernel

private theorem box12112_18_gram776_run : box12112_18_gram775_left.bind (run row12112Orientation.signs 27 0xb172b142b432b2614261b1a4a1946194b172a142b4326432432142304296b26340634031432164304230403143214391936292717283) = box12112_18_gram776_run0 :=
  box12112_18_gram776_run0_eq

def box12112_18_gram776 : Tree 12 := .close 27 0xb172b142b432b2614261b1a4a1946194b172a142b4326432432142304296b26340634031432164304230403143214391936292717283
private theorem box12112_18_gram776_checked : box12112_18_gram776.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram775_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram776_run (by decide +kernel)

private def box12112_18_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram775_right.bind (run row12112Orientation.signs 11 0x61946182648184318621432142858163618281328620))).map Grid.toRows)
private def box12112_18_gram777_run0 : Option (Grid 12) := box12112_18_gram777_run0Rows.map Grid.ofRows
private theorem box12112_18_gram777_run0_eq : (box12112_18_gram775_right.bind (run row12112Orientation.signs 11 0x61946182648184318621432142858163618281328620)) = box12112_18_gram777_run0 := by decide +kernel

private theorem box12112_18_gram777_run : box12112_18_gram775_right.bind (run row12112Orientation.signs 11 0x61946182648184318621432142858163618281328620) = box12112_18_gram777_run0 :=
  box12112_18_gram777_run0_eq

def box12112_18_gram777 : Tree 12 := .close 11 0x61946182648184318621432142858163618281328620
private theorem box12112_18_gram777_checked : box12112_18_gram777.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram775_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram777_run (by decide +kernel)

def box12112_18_gram775 : Tree 12 := .split 12 0x42104031439191629271b16086739163b063936261326032 2 8 (-92309950884087) box12112_18_gram776 box12112_18_gram777
private theorem box12112_18_gram775_checked : box12112_18_gram775.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram774_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram775_run box12112_18_gram775_left_eq box12112_18_gram775_right_eq box12112_18_gram776_checked box12112_18_gram777_checked

private def box12112_18_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram774_right.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b172a1426432b2614031b421432142304296b1a46194a142b43264324031432142304296b1724031432164304230b263403143214210b387439140317263936243919271b120a1947683b8637263b0639362916261326032))).map Grid.toRows)
private def box12112_18_gram778_run0 : Option (Grid 12) := box12112_18_gram778_run0Rows.map Grid.ofRows
private theorem box12112_18_gram778_run0_eq : (box12112_18_gram774_right.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b172a1426432b2614031b421432142304296b1a46194a142b43264324031432142304296b1724031432164304230b263403143214210b387439140317263936243919271b120a1947683b8637263b0639362916261326032)) = box12112_18_gram778_run0 := by decide +kernel

private def box12112_18_gram778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram778_run0.bind (run row12112Orientation.signs 19 0xb172b142b241b42142304296b1a4b172a1426432b2614031b421432142304296b1a46194a142))).map Grid.toRows)
private def box12112_18_gram778_run32 : Option (Grid 12) := box12112_18_gram778_run32Rows.map Grid.ofRows
private theorem box12112_18_gram778_run32_eq : (box12112_18_gram778_run0.bind (run row12112Orientation.signs 19 0xb172b142b241b42142304296b1a4b172a1426432b2614031b421432142304296b1a46194a142)) = box12112_18_gram778_run32 := by decide +kernel

private theorem box12112_18_gram778_run : box12112_18_gram774_right.bind (run row12112Orientation.signs 51 0xb172b142b241b42142304296b1a4b172a1426432b2614031b421432142304296b1a46194a142b43264324031432142304296b1724031432164304230b263403143214210b387439140317263936243919271b120a1947683b8637263b0639362916261326032) = box12112_18_gram778_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb172b142b241b42142304296b1a4b172a1426432b2614031b421432142304296b1a46194a142b43264324031432142304296b1724031432164304230b263403143214210b387439140317263936243919271b120a1947683b8637263b0639362916261326032 box12112_18_gram778_run0_eq (box12112_18_gram778_run32_eq)

def box12112_18_gram778 : Tree 12 := .close 51 0xb172b142b241b42142304296b1a4b172a1426432b2614031b421432142304296b1a46194a142b43264324031432142304296b1724031432164304230b263403143214210b387439140317263936243919271b120a1947683b8637263b0639362916261326032
private theorem box12112_18_gram778_checked : box12112_18_gram778.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram774_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram778_run (by decide +kernel)

def box12112_18_gram774 : Tree 12 := .split 2 0x92717283 3 6 (88208937866328) box12112_18_gram775 box12112_18_gram778
private theorem box12112_18_gram774_checked : box12112_18_gram774.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram773_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram774_run box12112_18_gram774_left_eq box12112_18_gram774_right_eq box12112_18_gram775_checked box12112_18_gram778_checked

private def box12112_18_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram773_right.bind (run row12112Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12112_18_gram779_run0 : Option (Grid 12) := box12112_18_gram779_run0Rows.map Grid.ofRows
private theorem box12112_18_gram779_run0_eq : (box12112_18_gram773_right.bind (run row12112Orientation.signs 3 0x816286328132)) = box12112_18_gram779_run0 := by decide +kernel

private theorem box12112_18_gram779_run : box12112_18_gram773_right.bind (run row12112Orientation.signs 3 0x816286328132) = box12112_18_gram779_run0 :=
  box12112_18_gram779_run0_eq

def box12112_18_gram779 : Tree 12 := .close 3 0x816286328132
private theorem box12112_18_gram779_checked : box12112_18_gram779.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram773_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram779_run (by decide +kernel)

def box12112_18_gram773 : Tree 12 := .split 2 0x86736132 2 8 (-69312436210029) box12112_18_gram774 box12112_18_gram779
theorem box12112_18_gram773_checked : box12112_18_gram773.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram731_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram773_run box12112_18_gram773_left_eq box12112_18_gram773_right_eq box12112_18_gram774_checked box12112_18_gram779_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
