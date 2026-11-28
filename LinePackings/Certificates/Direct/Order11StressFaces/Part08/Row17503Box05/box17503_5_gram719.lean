module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram663_right.bind (run row17503Orientation.signs 5 0x91a4a941a31091a8a081))).map Grid.toRows)
private def box17503_5_gram719_run0 : Option (Grid 11) := box17503_5_gram719_run0Rows.map Grid.ofRows
private theorem box17503_5_gram719_run0_eq : (box17503_5_gram663_right.bind (run row17503Orientation.signs 5 0x91a4a941a31091a8a081)) = box17503_5_gram719_run0 := by decide +kernel

private theorem box17503_5_gram719_run : box17503_5_gram663_right.bind (run row17503Orientation.signs 5 0x91a4a941a31091a8a081) = box17503_5_gram719_run0 :=
  box17503_5_gram719_run0_eq

private def box17503_5_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram719_run0 0 0 8 10 (-120189499548354) false).map Grid.toRows)
private def box17503_5_gram719_left : Option (Grid 11) := box17503_5_gram719_leftRows.map Grid.ofRows
private theorem box17503_5_gram719_left_eq : splitChild? row17503Orientation.signs box17503_5_gram719_run0 0 0 8 10 (-120189499548354) false = box17503_5_gram719_left := by decide +kernel

private def box17503_5_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram719_run0 0 0 8 10 (-120189499548354) true).map Grid.toRows)
private def box17503_5_gram719_right : Option (Grid 11) := box17503_5_gram719_rightRows.map Grid.ofRows
private theorem box17503_5_gram719_right_eq : splitChild? row17503Orientation.signs box17503_5_gram719_run0 0 0 8 10 (-120189499548354) true = box17503_5_gram719_right := by decide +kernel

private def box17503_5_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram719_left.bind (run row17503Orientation.signs 8 0x321021a92198928682a532a5a293a3919381a94181a953a891a8a19886a7a387a28591a487a1a981))).map Grid.toRows)
private def box17503_5_gram720_run0 : Option (Grid 11) := box17503_5_gram720_run0Rows.map Grid.ofRows
private theorem box17503_5_gram720_run0_eq : (box17503_5_gram719_left.bind (run row17503Orientation.signs 8 0x321021a92198928682a532a5a293a3919381a94181a953a891a8a19886a7a387a28591a487a1a981)) = box17503_5_gram720_run0 := by decide +kernel

private def box17503_5_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram720_run0.bind (run row17503Orientation.signs 8 0x321021a92198928682a532a5a293a3919381a94181a953a8))).map Grid.toRows)
private def box17503_5_gram720_run8 : Option (Grid 11) := box17503_5_gram720_run8Rows.map Grid.ofRows
private theorem box17503_5_gram720_run8_eq : (box17503_5_gram720_run0.bind (run row17503Orientation.signs 8 0x321021a92198928682a532a5a293a3919381a94181a953a8)) = box17503_5_gram720_run8 := by decide +kernel

private def box17503_5_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram720_run8.bind (run row17503Orientation.signs 4 0x321021a921989286))).map Grid.toRows)
private def box17503_5_gram720_run16 : Option (Grid 11) := box17503_5_gram720_run16Rows.map Grid.ofRows
private theorem box17503_5_gram720_run16_eq : (box17503_5_gram720_run8.bind (run row17503Orientation.signs 4 0x321021a921989286)) = box17503_5_gram720_run16 := by decide +kernel

private theorem box17503_5_gram720_run : box17503_5_gram719_left.bind (run row17503Orientation.signs 20 0x321021a92198928682a532a5a293a3919381a94181a953a891a8a19886a7a387a28591a487a1a981) = box17503_5_gram720_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321021a92198928682a532a5a293a3919381a94181a953a891a8a19886a7a387a28591a487a1a981 box17503_5_gram720_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a92198928682a532a5a293a3919381a94181a953a8 box17503_5_gram720_run8_eq (box17503_5_gram720_run16_eq))

def box17503_5_gram720 : Tree 11 := .close 20 0x321021a92198928682a532a5a293a3919381a94181a953a891a8a19886a7a387a28591a487a1a981
private theorem box17503_5_gram720_checked : box17503_5_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram719_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram720_run (by decide +kernel)

private def box17503_5_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram719_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_5_gram721_run0 : Option (Grid 11) := box17503_5_gram721_run0Rows.map Grid.ofRows
private theorem box17503_5_gram721_run0_eq : (box17503_5_gram719_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_5_gram721_run0 := by decide +kernel

private theorem box17503_5_gram721_run : box17503_5_gram719_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_5_gram721_run0 :=
  box17503_5_gram721_run0_eq

private def box17503_5_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram721_run0 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram721_left : Option (Grid 11) := box17503_5_gram721_leftRows.map Grid.ofRows
private theorem box17503_5_gram721_left_eq : splitChild? row17503Orientation.signs box17503_5_gram721_run0 0 0 1 8 (172069478299726) false = box17503_5_gram721_left := by decide +kernel

private def box17503_5_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram721_run0 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram721_right : Option (Grid 11) := box17503_5_gram721_rightRows.map Grid.ofRows
private theorem box17503_5_gram721_right_eq : splitChild? row17503Orientation.signs box17503_5_gram721_run0 0 0 1 8 (172069478299726) true = box17503_5_gram721_right := by decide +kernel

private def box17503_5_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram721_left.bind (run row17503Orientation.signs 8 0x503153a851a4a31051989381a0818031))).map Grid.toRows)
private def box17503_5_gram722_run0 : Option (Grid 11) := box17503_5_gram722_run0Rows.map Grid.ofRows
private theorem box17503_5_gram722_run0_eq : (box17503_5_gram721_left.bind (run row17503Orientation.signs 8 0x503153a851a4a31051989381a0818031)) = box17503_5_gram722_run0 := by decide +kernel

private theorem box17503_5_gram722_run : box17503_5_gram721_left.bind (run row17503Orientation.signs 8 0x503153a851a4a31051989381a0818031) = box17503_5_gram722_run0 :=
  box17503_5_gram722_run0_eq

private def box17503_5_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram722_run0 0 0 1 10 (169885519882509) false).map Grid.toRows)
private def box17503_5_gram722_left : Option (Grid 11) := box17503_5_gram722_leftRows.map Grid.ofRows
private theorem box17503_5_gram722_left_eq : splitChild? row17503Orientation.signs box17503_5_gram722_run0 0 0 1 10 (169885519882509) false = box17503_5_gram722_left := by decide +kernel

private def box17503_5_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram722_run0 0 0 1 10 (169885519882509) true).map Grid.toRows)
private def box17503_5_gram722_right : Option (Grid 11) := box17503_5_gram722_rightRows.map Grid.ofRows
private theorem box17503_5_gram722_right_eq : splitChild? row17503Orientation.signs box17503_5_gram722_run0 0 0 1 10 (169885519882509) true = box17503_5_gram722_right := by decide +kernel

private def box17503_5_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram722_left.bind (run row17503Orientation.signs 4 0x91a495a895a3a941))).map Grid.toRows)
private def box17503_5_gram723_run0 : Option (Grid 11) := box17503_5_gram723_run0Rows.map Grid.ofRows
private theorem box17503_5_gram723_run0_eq : (box17503_5_gram722_left.bind (run row17503Orientation.signs 4 0x91a495a895a3a941)) = box17503_5_gram723_run0 := by decide +kernel

private theorem box17503_5_gram723_run : box17503_5_gram722_left.bind (run row17503Orientation.signs 4 0x91a495a895a3a941) = box17503_5_gram723_run0 :=
  box17503_5_gram723_run0_eq

private def box17503_5_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram723_run0 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram723_left : Option (Grid 11) := box17503_5_gram723_leftRows.map Grid.ofRows
private theorem box17503_5_gram723_left_eq : splitChild? row17503Orientation.signs box17503_5_gram723_run0 0 0 8 10 (-107421595418692) false = box17503_5_gram723_left := by decide +kernel

private def box17503_5_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram723_run0 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram723_right : Option (Grid 11) := box17503_5_gram723_rightRows.map Grid.ofRows
private theorem box17503_5_gram723_right_eq : splitChild? row17503Orientation.signs box17503_5_gram723_run0 0 0 8 10 (-107421595418692) true = box17503_5_gram723_right := by decide +kernel

private def box17503_5_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram723_left.bind (run row17503Orientation.signs 8 0x905295a192a1a251a9419031215051a8519891a4a1949381a94191a850a8a985))).map Grid.toRows)
private def box17503_5_gram724_run0 : Option (Grid 11) := box17503_5_gram724_run0Rows.map Grid.ofRows
private theorem box17503_5_gram724_run0_eq : (box17503_5_gram723_left.bind (run row17503Orientation.signs 8 0x905295a192a1a251a9419031215051a8519891a4a1949381a94191a850a8a985)) = box17503_5_gram724_run0 := by decide +kernel

private def box17503_5_gram724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram724_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a9419031215051a8))).map Grid.toRows)
private def box17503_5_gram724_run8 : Option (Grid 11) := box17503_5_gram724_run8Rows.map Grid.ofRows
private theorem box17503_5_gram724_run8_eq : (box17503_5_gram724_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a9419031215051a8)) = box17503_5_gram724_run8 := by decide +kernel

private theorem box17503_5_gram724_run : box17503_5_gram723_left.bind (run row17503Orientation.signs 16 0x905295a192a1a251a9419031215051a8519891a4a1949381a94191a850a8a985) = box17503_5_gram724_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x905295a192a1a251a9419031215051a8519891a4a1949381a94191a850a8a985 box17503_5_gram724_run0_eq (box17503_5_gram724_run8_eq)

def box17503_5_gram724 : Tree 11 := .close 16 0x905295a192a1a251a9419031215051a8519891a4a1949381a94191a850a8a985
private theorem box17503_5_gram724_checked : box17503_5_gram724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram723_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram724_run (by decide +kernel)

private def box17503_5_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram723_right.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a9419031215095a8a198519891a4a94195a891a850a8a985))).map Grid.toRows)
private def box17503_5_gram725_run0 : Option (Grid 11) := box17503_5_gram725_run0Rows.map Grid.ofRows
private theorem box17503_5_gram725_run0_eq : (box17503_5_gram723_right.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a9419031215095a8a198519891a4a94195a891a850a8a985)) = box17503_5_gram725_run0 := by decide +kernel

private def box17503_5_gram725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram725_run0.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a9419031215095a8))).map Grid.toRows)
private def box17503_5_gram725_run8 : Option (Grid 11) := box17503_5_gram725_run8Rows.map Grid.ofRows
private theorem box17503_5_gram725_run8_eq : (box17503_5_gram725_run0.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251a9419031215095a8)) = box17503_5_gram725_run8 := by decide +kernel

private def box17503_5_gram725_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram725_run8.bind (run row17503Orientation.signs 2 0x931091a4))).map Grid.toRows)
private def box17503_5_gram725_run16 : Option (Grid 11) := box17503_5_gram725_run16Rows.map Grid.ofRows
private theorem box17503_5_gram725_run16_eq : (box17503_5_gram725_run8.bind (run row17503Orientation.signs 2 0x931091a4)) = box17503_5_gram725_run16 := by decide +kernel

private theorem box17503_5_gram725_run : box17503_5_gram723_right.bind (run row17503Orientation.signs 18 0x931091a4905292a19381a251a9419031215095a8a198519891a4a94195a891a850a8a985) = box17503_5_gram725_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x931091a4905292a19381a251a9419031215095a8a198519891a4a94195a891a850a8a985 box17503_5_gram725_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x931091a4905292a19381a251a9419031215095a8 box17503_5_gram725_run8_eq (box17503_5_gram725_run16_eq))

def box17503_5_gram725 : Tree 11 := .close 18 0x931091a4905292a19381a251a9419031215095a8a198519891a4a94195a891a850a8a985
private theorem box17503_5_gram725_checked : box17503_5_gram725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram723_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram725_run (by decide +kernel)

def box17503_5_gram723 : Tree 11 := .split 4 0x91a495a895a3a941 8 10 (-107421595418692) box17503_5_gram724 box17503_5_gram725
private theorem box17503_5_gram723_checked : box17503_5_gram723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram722_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram723_run box17503_5_gram723_left_eq box17503_5_gram723_right_eq box17503_5_gram724_checked box17503_5_gram725_checked

private def box17503_5_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram722_right.bind (run row17503Orientation.signs 5 0x91a8a98591a495a3a981))).map Grid.toRows)
private def box17503_5_gram726_run0 : Option (Grid 11) := box17503_5_gram726_run0Rows.map Grid.ofRows
private theorem box17503_5_gram726_run0_eq : (box17503_5_gram722_right.bind (run row17503Orientation.signs 5 0x91a8a98591a495a3a981)) = box17503_5_gram726_run0 := by decide +kernel

private theorem box17503_5_gram726_run : box17503_5_gram722_right.bind (run row17503Orientation.signs 5 0x91a8a98591a495a3a981) = box17503_5_gram726_run0 :=
  box17503_5_gram726_run0_eq

def box17503_5_gram726 : Tree 11 := .close 5 0x91a8a98591a495a3a981
private theorem box17503_5_gram726_checked : box17503_5_gram726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram722_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram726_run (by decide +kernel)

def box17503_5_gram722 : Tree 11 := .split 8 0x503153a851a4a31051989381a0818031 1 10 (169885519882509) box17503_5_gram723 box17503_5_gram726
private theorem box17503_5_gram722_checked : box17503_5_gram722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram721_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram722_run box17503_5_gram722_left_eq box17503_5_gram722_right_eq box17503_5_gram723_checked box17503_5_gram726_checked

private def box17503_5_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram721_right.bind (run row17503Orientation.signs 7 0x91a8a98591a495a3a981a3819381))).map Grid.toRows)
private def box17503_5_gram727_run0 : Option (Grid 11) := box17503_5_gram727_run0Rows.map Grid.ofRows
private theorem box17503_5_gram727_run0_eq : (box17503_5_gram721_right.bind (run row17503Orientation.signs 7 0x91a8a98591a495a3a981a3819381)) = box17503_5_gram727_run0 := by decide +kernel

private theorem box17503_5_gram727_run : box17503_5_gram721_right.bind (run row17503Orientation.signs 7 0x91a8a98591a495a3a981a3819381) = box17503_5_gram727_run0 :=
  box17503_5_gram727_run0_eq

def box17503_5_gram727 : Tree 11 := .close 7 0x91a8a98591a495a3a981a3819381
private theorem box17503_5_gram727_checked : box17503_5_gram727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram721_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram727_run (by decide +kernel)

def box17503_5_gram721 : Tree 11 := .split 1 0x53a8 1 8 (172069478299726) box17503_5_gram722 box17503_5_gram727
private theorem box17503_5_gram721_checked : box17503_5_gram721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram719_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram721_run box17503_5_gram721_left_eq box17503_5_gram721_right_eq box17503_5_gram722_checked box17503_5_gram727_checked

def box17503_5_gram719 : Tree 11 := .split 5 0x91a4a941a31091a8a081 8 10 (-120189499548354) box17503_5_gram720 box17503_5_gram721
theorem box17503_5_gram719_checked : box17503_5_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram663_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram719_run box17503_5_gram719_left_eq box17503_5_gram719_right_eq box17503_5_gram720_checked box17503_5_gram721_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
