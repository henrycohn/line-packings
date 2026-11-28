module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

/-! # Gram checks for row 18909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram19_right.bind (run row18909Orientation.signs 4 0x9051917493519531))).map Grid.toRows)
private def box18909_5_gram83_run0 : Option (Grid 12) := box18909_5_gram83_run0Rows.map Grid.ofRows
private theorem box18909_5_gram83_run0_eq : (box18909_5_gram19_right.bind (run row18909Orientation.signs 4 0x9051917493519531)) = box18909_5_gram83_run0 := by decide +kernel

private theorem box18909_5_gram83_run : box18909_5_gram19_right.bind (run row18909Orientation.signs 4 0x9051917493519531) = box18909_5_gram83_run0 :=
  box18909_5_gram83_run0_eq

private def box18909_5_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram83_run0 0 0 5 9 (17919958923393) false).map Grid.toRows)
private def box18909_5_gram83_left : Option (Grid 12) := box18909_5_gram83_leftRows.map Grid.ofRows
private theorem box18909_5_gram83_left_eq : splitChild? row18909Orientation.signs box18909_5_gram83_run0 0 0 5 9 (17919958923393) false = box18909_5_gram83_left := by decide +kernel

private def box18909_5_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram83_run0 0 0 5 9 (17919958923393) true).map Grid.toRows)
private def box18909_5_gram83_right : Option (Grid 12) := box18909_5_gram83_rightRows.map Grid.ofRows
private theorem box18909_5_gram83_right_eq : splitChild? row18909Orientation.signs box18909_5_gram83_run0 0 0 5 9 (17919958923393) true = box18909_5_gram83_right := by decide +kernel

private def box18909_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram83_left.bind (run row18909Orientation.signs 25 0x3120329621966193926363526391659461946493915363926390321043959054925321536092549153919031925391539351))).map Grid.toRows)
private def box18909_5_gram84_run0 : Option (Grid 12) := box18909_5_gram84_run0Rows.map Grid.ofRows
private theorem box18909_5_gram84_run0_eq : (box18909_5_gram83_left.bind (run row18909Orientation.signs 25 0x3120329621966193926363526391659461946493915363926390321043959054925321536092549153919031925391539351)) = box18909_5_gram84_run0 := by decide +kernel

private theorem box18909_5_gram84_run : box18909_5_gram83_left.bind (run row18909Orientation.signs 25 0x3120329621966193926363526391659461946493915363926390321043959054925321536092549153919031925391539351) = box18909_5_gram84_run0 :=
  box18909_5_gram84_run0_eq

def box18909_5_gram84 : Tree 12 := .close 25 0x3120329621966193926363526391659461946493915363926390321043959054925321536092549153919031925391539351
private theorem box18909_5_gram84_checked : box18909_5_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram83_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram84_run (by decide +kernel)

private theorem box18909_5_gram85_run : box18909_5_gram83_right.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram83_right :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram83_right

private def box18909_5_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram83_right 0 0 3 9 (-49906591110240) false).map Grid.toRows)
private def box18909_5_gram85_left : Option (Grid 12) := box18909_5_gram85_leftRows.map Grid.ofRows
private theorem box18909_5_gram85_left_eq : splitChild? row18909Orientation.signs box18909_5_gram83_right 0 0 3 9 (-49906591110240) false = box18909_5_gram85_left := by decide +kernel

private def box18909_5_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram83_right 0 0 3 9 (-49906591110240) true).map Grid.toRows)
private def box18909_5_gram85_right : Option (Grid 12) := box18909_5_gram85_rightRows.map Grid.ofRows
private theorem box18909_5_gram85_right_eq : splitChild? row18909Orientation.signs box18909_5_gram83_right 0 0 3 9 (-49906591110240) true = box18909_5_gram85_right := by decide +kernel

private theorem box18909_5_gram86_run : box18909_5_gram85_left.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram85_left :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram85_left

private def box18909_5_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram85_left 0 0 1 9 (104728697409110) false).map Grid.toRows)
private def box18909_5_gram86_left : Option (Grid 12) := box18909_5_gram86_leftRows.map Grid.ofRows
private theorem box18909_5_gram86_left_eq : splitChild? row18909Orientation.signs box18909_5_gram85_left 0 0 1 9 (104728697409110) false = box18909_5_gram86_left := by decide +kernel

private def box18909_5_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram85_left 0 0 1 9 (104728697409110) true).map Grid.toRows)
private def box18909_5_gram86_right : Option (Grid 12) := box18909_5_gram86_rightRows.map Grid.ofRows
private theorem box18909_5_gram86_right_eq : splitChild? row18909Orientation.signs box18909_5_gram85_left 0 0 1 9 (104728697409110) true = box18909_5_gram86_right := by decide +kernel

private def box18909_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram86_left.bind (run row18909Orientation.signs 22 0x1063635261526052653265916391619464936193639263909253609243519051503132109253215354915391))).map Grid.toRows)
private def box18909_5_gram87_run0 : Option (Grid 12) := box18909_5_gram87_run0Rows.map Grid.ofRows
private theorem box18909_5_gram87_run0_eq : (box18909_5_gram86_left.bind (run row18909Orientation.signs 22 0x1063635261526052653265916391619464936193639263909253609243519051503132109253215354915391)) = box18909_5_gram87_run0 := by decide +kernel

private theorem box18909_5_gram87_run : box18909_5_gram86_left.bind (run row18909Orientation.signs 22 0x1063635261526052653265916391619464936193639263909253609243519051503132109253215354915391) = box18909_5_gram87_run0 :=
  box18909_5_gram87_run0_eq

def box18909_5_gram87 : Tree 12 := .close 22 0x1063635261526052653265916391619464936193639263909253609243519051503132109253215354915391
private theorem box18909_5_gram87_checked : box18909_5_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram86_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram87_run (by decide +kernel)

private def box18909_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram86_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_5_gram88_run0 : Option (Grid 12) := box18909_5_gram88_run0Rows.map Grid.ofRows
private theorem box18909_5_gram88_run0_eq : (box18909_5_gram86_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_5_gram88_run0 := by decide +kernel

private theorem box18909_5_gram88_run : box18909_5_gram86_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_5_gram88_run0 :=
  box18909_5_gram88_run0_eq

def box18909_5_gram88 : Tree 12 := .close 1 0x9531
private theorem box18909_5_gram88_checked : box18909_5_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram86_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram88_run (by decide +kernel)

def box18909_5_gram86 : Tree 12 := .split 0 0x0 1 9 (104728697409110) box18909_5_gram87 box18909_5_gram88
private theorem box18909_5_gram86_checked : box18909_5_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram85_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram86_run box18909_5_gram86_left_eq box18909_5_gram86_right_eq box18909_5_gram87_checked box18909_5_gram88_checked

private def box18909_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram85_right.bind (run row18909Orientation.signs 3 0x905492535491))).map Grid.toRows)
private def box18909_5_gram89_run0 : Option (Grid 12) := box18909_5_gram89_run0Rows.map Grid.ofRows
private theorem box18909_5_gram89_run0_eq : (box18909_5_gram85_right.bind (run row18909Orientation.signs 3 0x905492535491)) = box18909_5_gram89_run0 := by decide +kernel

private theorem box18909_5_gram89_run : box18909_5_gram85_right.bind (run row18909Orientation.signs 3 0x905492535491) = box18909_5_gram89_run0 :=
  box18909_5_gram89_run0_eq

private def box18909_5_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram89_run0 0 0 1 9 (108543420228476) false).map Grid.toRows)
private def box18909_5_gram89_left : Option (Grid 12) := box18909_5_gram89_leftRows.map Grid.ofRows
private theorem box18909_5_gram89_left_eq : splitChild? row18909Orientation.signs box18909_5_gram89_run0 0 0 1 9 (108543420228476) false = box18909_5_gram89_left := by decide +kernel

private def box18909_5_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram89_run0 0 0 1 9 (108543420228476) true).map Grid.toRows)
private def box18909_5_gram89_right : Option (Grid 12) := box18909_5_gram89_rightRows.map Grid.ofRows
private theorem box18909_5_gram89_right_eq : splitChild? row18909Orientation.signs box18909_5_gram89_run0 0 0 1 9 (108543420228476) true = box18909_5_gram89_right := by decide +kernel

private def box18909_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram89_left.bind (run row18909Orientation.signs 2 0x53919031))).map Grid.toRows)
private def box18909_5_gram90_run0 : Option (Grid 12) := box18909_5_gram90_run0Rows.map Grid.ofRows
private theorem box18909_5_gram90_run0_eq : (box18909_5_gram89_left.bind (run row18909Orientation.signs 2 0x53919031)) = box18909_5_gram90_run0 := by decide +kernel

private theorem box18909_5_gram90_run : box18909_5_gram89_left.bind (run row18909Orientation.signs 2 0x53919031) = box18909_5_gram90_run0 :=
  box18909_5_gram90_run0_eq

private def box18909_5_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram90_run0 0 0 5 9 (36732897758716) false).map Grid.toRows)
private def box18909_5_gram90_left : Option (Grid 12) := box18909_5_gram90_leftRows.map Grid.ofRows
private theorem box18909_5_gram90_left_eq : splitChild? row18909Orientation.signs box18909_5_gram90_run0 0 0 5 9 (36732897758716) false = box18909_5_gram90_left := by decide +kernel

private def box18909_5_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram90_run0 0 0 5 9 (36732897758716) true).map Grid.toRows)
private def box18909_5_gram90_right : Option (Grid 12) := box18909_5_gram90_rightRows.map Grid.ofRows
private theorem box18909_5_gram90_right_eq : splitChild? row18909Orientation.signs box18909_5_gram90_run0 0 0 5 9 (36732897758716) true = box18909_5_gram90_right := by decide +kernel

private def box18909_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram90_left.bind (run row18909Orientation.signs 16 0x1063635261526052653263916594619465936493639263904395925360925491))).map Grid.toRows)
private def box18909_5_gram91_run0 : Option (Grid 12) := box18909_5_gram91_run0Rows.map Grid.ofRows
private theorem box18909_5_gram91_run0_eq : (box18909_5_gram90_left.bind (run row18909Orientation.signs 16 0x1063635261526052653263916594619465936493639263904395925360925491)) = box18909_5_gram91_run0 := by decide +kernel

private theorem box18909_5_gram91_run : box18909_5_gram90_left.bind (run row18909Orientation.signs 16 0x1063635261526052653263916594619465936493639263904395925360925491) = box18909_5_gram91_run0 :=
  box18909_5_gram91_run0_eq

def box18909_5_gram91 : Tree 12 := .close 16 0x1063635261526052653263916594619465936493639263904395925360925491
private theorem box18909_5_gram91_checked : box18909_5_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram90_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram91_run (by decide +kernel)

private def box18909_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram90_right.bind (run row18909Orientation.signs 21 0x216565942163645363526152653265916391321021966194659364936193639263904395925360925491))).map Grid.toRows)
private def box18909_5_gram92_run0 : Option (Grid 12) := box18909_5_gram92_run0Rows.map Grid.ofRows
private theorem box18909_5_gram92_run0_eq : (box18909_5_gram90_right.bind (run row18909Orientation.signs 21 0x216565942163645363526152653265916391321021966194659364936193639263904395925360925491)) = box18909_5_gram92_run0 := by decide +kernel

private theorem box18909_5_gram92_run : box18909_5_gram90_right.bind (run row18909Orientation.signs 21 0x216565942163645363526152653265916391321021966194659364936193639263904395925360925491) = box18909_5_gram92_run0 :=
  box18909_5_gram92_run0_eq

def box18909_5_gram92 : Tree 12 := .close 21 0x216565942163645363526152653265916391321021966194659364936193639263904395925360925491
private theorem box18909_5_gram92_checked : box18909_5_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram90_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram92_run (by decide +kernel)

def box18909_5_gram90 : Tree 12 := .split 2 0x53919031 5 9 (36732897758716) box18909_5_gram91 box18909_5_gram92
private theorem box18909_5_gram90_checked : box18909_5_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram89_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram90_run box18909_5_gram90_left_eq box18909_5_gram90_right_eq box18909_5_gram91_checked box18909_5_gram92_checked

private def box18909_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram89_right.bind (run row18909Orientation.signs 28 0x7631762163212130321021966194917464937293619363926390321074954395719490549253725321536092759154915391935195319031))).map Grid.toRows)
private def box18909_5_gram93_run0 : Option (Grid 12) := box18909_5_gram93_run0Rows.map Grid.ofRows
private theorem box18909_5_gram93_run0_eq : (box18909_5_gram89_right.bind (run row18909Orientation.signs 28 0x7631762163212130321021966194917464937293619363926390321074954395719490549253725321536092759154915391935195319031)) = box18909_5_gram93_run0 := by decide +kernel

private theorem box18909_5_gram93_run : box18909_5_gram89_right.bind (run row18909Orientation.signs 28 0x7631762163212130321021966194917464937293619363926390321074954395719490549253725321536092759154915391935195319031) = box18909_5_gram93_run0 :=
  box18909_5_gram93_run0_eq

def box18909_5_gram93 : Tree 12 := .close 28 0x7631762163212130321021966194917464937293619363926390321074954395719490549253725321536092759154915391935195319031
private theorem box18909_5_gram93_checked : box18909_5_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram89_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram93_run (by decide +kernel)

def box18909_5_gram89 : Tree 12 := .split 3 0x905492535491 1 9 (108543420228476) box18909_5_gram90 box18909_5_gram93
private theorem box18909_5_gram89_checked : box18909_5_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram85_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram89_run box18909_5_gram89_left_eq box18909_5_gram89_right_eq box18909_5_gram90_checked box18909_5_gram93_checked

def box18909_5_gram85 : Tree 12 := .split 0 0x0 3 9 (-49906591110240) box18909_5_gram86 box18909_5_gram89
private theorem box18909_5_gram85_checked : box18909_5_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram83_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram85_run box18909_5_gram85_left_eq box18909_5_gram85_right_eq box18909_5_gram86_checked box18909_5_gram89_checked

def box18909_5_gram83 : Tree 12 := .split 4 0x9051917493519531 5 9 (17919958923393) box18909_5_gram84 box18909_5_gram85
theorem box18909_5_gram83_checked : box18909_5_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram19_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram83_run box18909_5_gram83_left_eq box18909_5_gram83_right_eq box18909_5_gram84_checked box18909_5_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
