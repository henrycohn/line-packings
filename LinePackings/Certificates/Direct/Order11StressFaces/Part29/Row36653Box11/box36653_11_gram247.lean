module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_11_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram246_left.bind (run row36653Orientation.signs 5 0x60526520605265a854a8))).map Grid.toRows)
private def box36653_11_gram247_run0 : Option (Grid 11) := box36653_11_gram247_run0Rows.map Grid.ofRows
private theorem box36653_11_gram247_run0_eq : (box36653_11_gram246_left.bind (run row36653Orientation.signs 5 0x60526520605265a854a8)) = box36653_11_gram247_run0 := by decide +kernel

private theorem box36653_11_gram247_run : box36653_11_gram246_left.bind (run row36653Orientation.signs 5 0x60526520605265a854a8) = box36653_11_gram247_run0 :=
  box36653_11_gram247_run0_eq

private def box36653_11_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram247_run0 0 0 0 5 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram247_left : Option (Grid 11) := box36653_11_gram247_leftRows.map Grid.ofRows
private theorem box36653_11_gram247_left_eq : splitChild? row36653Orientation.signs box36653_11_gram247_run0 0 0 0 5 (174423483979417) false = box36653_11_gram247_left := by decide +kernel

private def box36653_11_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram247_run0 0 0 0 5 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram247_right : Option (Grid 11) := box36653_11_gram247_rightRows.map Grid.ofRows
private theorem box36653_11_gram247_right_eq : splitChild? row36653Orientation.signs box36653_11_gram247_run0 0 0 0 5 (174423483979417) true = box36653_11_gram247_right := by decide +kernel

private def box36653_11_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram247_left.bind (run row36653Orientation.signs 8 0x6450652061206052652040856184605281502150))).map Grid.toRows)
private def box36653_11_gram248_run0 : Option (Grid 11) := box36653_11_gram248_run0Rows.map Grid.ofRows
private theorem box36653_11_gram248_run0_eq : (box36653_11_gram247_left.bind (run row36653Orientation.signs 8 0x6450652061206052652040856184605281502150)) = box36653_11_gram248_run0 := by decide +kernel

private def box36653_11_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram248_run0.bind (run row36653Orientation.signs 2 0x64506520))).map Grid.toRows)
private def box36653_11_gram248_run8 : Option (Grid 11) := box36653_11_gram248_run8Rows.map Grid.ofRows
private theorem box36653_11_gram248_run8_eq : (box36653_11_gram248_run0.bind (run row36653Orientation.signs 2 0x64506520)) = box36653_11_gram248_run8 := by decide +kernel

private theorem box36653_11_gram248_run : box36653_11_gram247_left.bind (run row36653Orientation.signs 10 0x6450652061206052652040856184605281502150) = box36653_11_gram248_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6450652061206052652040856184605281502150 box36653_11_gram248_run0_eq (box36653_11_gram248_run8_eq)

private def box36653_11_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram248_run8 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram248_left : Option (Grid 11) := box36653_11_gram248_leftRows.map Grid.ofRows
private theorem box36653_11_gram248_left_eq : splitChild? row36653Orientation.signs box36653_11_gram248_run8 0 0 0 8 (74612961007904) false = box36653_11_gram248_left := by decide +kernel

private def box36653_11_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram248_run8 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram248_right : Option (Grid 11) := box36653_11_gram248_rightRows.map Grid.ofRows
private theorem box36653_11_gram248_right_eq : splitChild? row36653Orientation.signs box36653_11_gram248_run8 0 0 0 8 (74612961007904) true = box36653_11_gram248_right := by decide +kernel

private def box36653_11_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram248_left.bind (run row36653Orientation.signs 4 0x8064648064304086))).map Grid.toRows)
private def box36653_11_gram249_run0 : Option (Grid 11) := box36653_11_gram249_run0Rows.map Grid.ofRows
private theorem box36653_11_gram249_run0_eq : (box36653_11_gram248_left.bind (run row36653Orientation.signs 4 0x8064648064304086)) = box36653_11_gram249_run0 := by decide +kernel

private theorem box36653_11_gram249_run : box36653_11_gram248_left.bind (run row36653Orientation.signs 4 0x8064648064304086) = box36653_11_gram249_run0 :=
  box36653_11_gram249_run0_eq

def box36653_11_gram249 : Tree 11 := .close 4 0x8064648064304086
private theorem box36653_11_gram249_checked : box36653_11_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram248_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram249_run (by decide +kernel)

private def box36653_11_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram248_right.bind (run row36653Orientation.signs 8 0x50414086605264316580438031808150))).map Grid.toRows)
private def box36653_11_gram250_run0 : Option (Grid 11) := box36653_11_gram250_run0Rows.map Grid.ofRows
private theorem box36653_11_gram250_run0_eq : (box36653_11_gram248_right.bind (run row36653Orientation.signs 8 0x50414086605264316580438031808150)) = box36653_11_gram250_run0 := by decide +kernel

private theorem box36653_11_gram250_run : box36653_11_gram248_right.bind (run row36653Orientation.signs 8 0x50414086605264316580438031808150) = box36653_11_gram250_run0 :=
  box36653_11_gram250_run0_eq

def box36653_11_gram250 : Tree 11 := .close 8 0x50414086605264316580438031808150
private theorem box36653_11_gram250_checked : box36653_11_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram248_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram250_run (by decide +kernel)

def box36653_11_gram248 : Tree 11 := .split 10 0x6450652061206052652040856184605281502150 0 8 (74612961007904) box36653_11_gram249 box36653_11_gram250
private theorem box36653_11_gram248_checked : box36653_11_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram247_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram248_run box36653_11_gram248_left_eq box36653_11_gram248_right_eq box36653_11_gram249_checked box36653_11_gram250_checked

private def box36653_11_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram247_right.bind (run row36653Orientation.signs 8 0x5041408664536052438053606520532054104085605240516520))).map Grid.toRows)
private def box36653_11_gram251_run0 : Option (Grid 11) := box36653_11_gram251_run0Rows.map Grid.ofRows
private theorem box36653_11_gram251_run0_eq : (box36653_11_gram247_right.bind (run row36653Orientation.signs 8 0x5041408664536052438053606520532054104085605240516520)) = box36653_11_gram251_run0 := by decide +kernel

private def box36653_11_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram251_run0.bind (run row36653Orientation.signs 5 0x50414086645360524380))).map Grid.toRows)
private def box36653_11_gram251_run8 : Option (Grid 11) := box36653_11_gram251_run8Rows.map Grid.ofRows
private theorem box36653_11_gram251_run8_eq : (box36653_11_gram251_run0.bind (run row36653Orientation.signs 5 0x50414086645360524380)) = box36653_11_gram251_run8 := by decide +kernel

private theorem box36653_11_gram251_run : box36653_11_gram247_right.bind (run row36653Orientation.signs 13 0x5041408664536052438053606520532054104085605240516520) = box36653_11_gram251_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x5041408664536052438053606520532054104085605240516520 box36653_11_gram251_run0_eq (box36653_11_gram251_run8_eq)

def box36653_11_gram251 : Tree 11 := .close 13 0x5041408664536052438053606520532054104085605240516520
private theorem box36653_11_gram251_checked : box36653_11_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram247_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram251_run (by decide +kernel)

def box36653_11_gram247 : Tree 11 := .split 5 0x60526520605265a854a8 0 5 (174423483979417) box36653_11_gram248 box36653_11_gram251
theorem box36653_11_gram247_checked : box36653_11_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram246_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram247_run box36653_11_gram247_left_eq box36653_11_gram247_right_eq box36653_11_gram248_checked box36653_11_gram251_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
