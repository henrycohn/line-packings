module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

/-! # Gram checks for row 27658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_6_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram122_right.bind (run row27658Orientation.signs 8 0x71545471715454717154547171545471))).map Grid.toRows)
private def box27658_6_gram164_run0 : Option (Grid 12) := box27658_6_gram164_run0Rows.map Grid.ofRows
private theorem box27658_6_gram164_run0_eq : (box27658_6_gram122_right.bind (run row27658Orientation.signs 8 0x71545471715454717154547171545471)) = box27658_6_gram164_run0 := by decide +kernel

private theorem box27658_6_gram164_run : box27658_6_gram122_right.bind (run row27658Orientation.signs 8 0x71545471715454717154547171545471) = box27658_6_gram164_run0 :=
  box27658_6_gram164_run0_eq

private def box27658_6_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram164_run0 0 0 0 7 (141517213606996) false).map Grid.toRows)
private def box27658_6_gram164_left : Option (Grid 12) := box27658_6_gram164_leftRows.map Grid.ofRows
private theorem box27658_6_gram164_left_eq : splitChild? row27658Orientation.signs box27658_6_gram164_run0 0 0 0 7 (141517213606996) false = box27658_6_gram164_left := by decide +kernel

private def box27658_6_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram164_run0 0 0 0 7 (141517213606996) true).map Grid.toRows)
private def box27658_6_gram164_right : Option (Grid 12) := box27658_6_gram164_rightRows.map Grid.ofRows
private theorem box27658_6_gram164_right_eq : splitChild? row27658Orientation.signs box27658_6_gram164_run0 0 0 0 7 (141517213606996) true = box27658_6_gram164_right := by decide +kernel

private def box27658_6_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram164_left.bind (run row27658Orientation.signs 21 0x715484715471807150719540b38471549053547150715341403143509540715454717154547143715071))).map Grid.toRows)
private def box27658_6_gram165_run0 : Option (Grid 12) := box27658_6_gram165_run0Rows.map Grid.ofRows
private theorem box27658_6_gram165_run0_eq : (box27658_6_gram164_left.bind (run row27658Orientation.signs 21 0x715484715471807150719540b38471549053547150715341403143509540715454717154547143715071)) = box27658_6_gram165_run0 := by decide +kernel

private theorem box27658_6_gram165_run : box27658_6_gram164_left.bind (run row27658Orientation.signs 21 0x715484715471807150719540b38471549053547150715341403143509540715454717154547143715071) = box27658_6_gram165_run0 :=
  box27658_6_gram165_run0_eq

private def box27658_6_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram165_run0 0 0 0 7 (127291571181910) false).map Grid.toRows)
private def box27658_6_gram165_left : Option (Grid 12) := box27658_6_gram165_leftRows.map Grid.ofRows
private theorem box27658_6_gram165_left_eq : splitChild? row27658Orientation.signs box27658_6_gram165_run0 0 0 0 7 (127291571181910) false = box27658_6_gram165_left := by decide +kernel

private def box27658_6_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram165_run0 0 0 0 7 (127291571181910) true).map Grid.toRows)
private def box27658_6_gram165_right : Option (Grid 12) := box27658_6_gram165_rightRows.map Grid.ofRows
private theorem box27658_6_gram165_right_eq : splitChild? row27658Orientation.signs box27658_6_gram165_run0 0 0 0 7 (127291571181910) true = box27658_6_gram165_right := by decide +kernel

private def box27658_6_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram165_left.bind (run row27658Orientation.signs 32 0x21b8b2969265b17481938271b721b6219840954065ba6197b296b1849174b193819392539053b6425341435098409740b5409540b296b6959175b384b28491746493645392539053b28182715271427150715341b290b170217043509740b54095402130b0845074b08380739753925342539053653253714371407132707310))).map Grid.toRows)
private def box27658_6_gram166_run0 : Option (Grid 12) := box27658_6_gram166_run0Rows.map Grid.ofRows
private theorem box27658_6_gram166_run0_eq : (box27658_6_gram165_left.bind (run row27658Orientation.signs 32 0x21b8b2969265b17481938271b721b6219840954065ba6197b296b1849174b193819392539053b6425341435098409740b5409540b296b6959175b384b28491746493645392539053b28182715271427150715341b290b170217043509740b54095402130b0845074b08380739753925342539053653253714371407132707310)) = box27658_6_gram166_run0 := by decide +kernel

private def box27658_6_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram166_run0.bind (run row27658Orientation.signs 32 0x21b8b2969265b17481938271b721b6219840954065ba6197b296b1849174b193819392539053b6425341435098409740b5409540b296b6959175b384b2849174))).map Grid.toRows)
private def box27658_6_gram166_run32 : Option (Grid 12) := box27658_6_gram166_run32Rows.map Grid.ofRows
private theorem box27658_6_gram166_run32_eq : (box27658_6_gram166_run0.bind (run row27658Orientation.signs 32 0x21b8b2969265b17481938271b721b6219840954065ba6197b296b1849174b193819392539053b6425341435098409740b5409540b296b6959175b384b2849174)) = box27658_6_gram166_run32 := by decide +kernel

private theorem box27658_6_gram166_run : box27658_6_gram165_left.bind (run row27658Orientation.signs 64 0x21b8b2969265b17481938271b721b6219840954065ba6197b296b1849174b193819392539053b6425341435098409740b5409540b296b6959175b384b28491746493645392539053b28182715271427150715341b290b170217043509740b54095402130b0845074b08380739753925342539053653253714371407132707310) = box27658_6_gram166_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0x21b8b2969265b17481938271b721b6219840954065ba6197b296b1849174b193819392539053b6425341435098409740b5409540b296b6959175b384b28491746493645392539053b28182715271427150715341b290b170217043509740b54095402130b0845074b08380739753925342539053653253714371407132707310 box27658_6_gram166_run0_eq (box27658_6_gram166_run32_eq)

def box27658_6_gram166 : Tree 12 := .close 64 0x21b8b2969265b17481938271b721b6219840954065ba6197b296b1849174b193819392539053b6425341435098409740b5409540b296b6959175b384b28491746493645392539053b28182715271427150715341b290b170217043509740b54095402130b0845074b08380739753925342539053653253714371407132707310
private theorem box27658_6_gram166_checked : box27658_6_gram166.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram165_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram166_run (by decide +kernel)

private def box27658_6_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram165_right.bind (run row27658Orientation.signs 27 0xb781b590b7409540b384b184b084b193905353414031435095409140b3849174905353414031435097409540b0839053437180715071))).map Grid.toRows)
private def box27658_6_gram167_run0 : Option (Grid 12) := box27658_6_gram167_run0Rows.map Grid.ofRows
private theorem box27658_6_gram167_run0_eq : (box27658_6_gram165_right.bind (run row27658Orientation.signs 27 0xb781b590b7409540b384b184b084b193905353414031435095409140b3849174905353414031435097409540b0839053437180715071)) = box27658_6_gram167_run0 := by decide +kernel

private theorem box27658_6_gram167_run : box27658_6_gram165_right.bind (run row27658Orientation.signs 27 0xb781b590b7409540b384b184b084b193905353414031435095409140b3849174905353414031435097409540b0839053437180715071) = box27658_6_gram167_run0 :=
  box27658_6_gram167_run0_eq

private def box27658_6_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram167_run0 0 0 0 7 (134404392394453) false).map Grid.toRows)
private def box27658_6_gram167_left : Option (Grid 12) := box27658_6_gram167_leftRows.map Grid.ofRows
private theorem box27658_6_gram167_left_eq : splitChild? row27658Orientation.signs box27658_6_gram167_run0 0 0 0 7 (134404392394453) false = box27658_6_gram167_left := by decide +kernel

private def box27658_6_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram167_run0 0 0 0 7 (134404392394453) true).map Grid.toRows)
private def box27658_6_gram167_right : Option (Grid 12) := box27658_6_gram167_rightRows.map Grid.ofRows
private theorem box27658_6_gram167_right_eq : splitChild? row27658Orientation.signs box27658_6_gram167_run0 0 0 0 7 (134404392394453) true = box27658_6_gram167_right := by decide +kernel

private def box27658_6_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram167_left.bind (run row27658Orientation.signs 32 0x60b2b072607276b1b781b281b296b176b6a56175b084925360536532407153414031b5908270954065bab084b673617321738073905376325371437132707310))).map Grid.toRows)
private def box27658_6_gram168_run0 : Option (Grid 12) := box27658_6_gram168_run0Rows.map Grid.ofRows
private theorem box27658_6_gram168_run0_eq : (box27658_6_gram167_left.bind (run row27658Orientation.signs 32 0x60b2b072607276b1b781b281b296b176b6a56175b084925360536532407153414031b5908270954065bab084b673617321738073905376325371437132707310)) = box27658_6_gram168_run0 := by decide +kernel

private theorem box27658_6_gram168_run : box27658_6_gram167_left.bind (run row27658Orientation.signs 32 0x60b2b072607276b1b781b281b296b176b6a56175b084925360536532407153414031b5908270954065bab084b673617321738073905376325371437132707310) = box27658_6_gram168_run0 :=
  box27658_6_gram168_run0_eq

def box27658_6_gram168 : Tree 12 := .close 32 0x60b2b072607276b1b781b281b296b176b6a56175b084925360536532407153414031b5908270954065bab084b673617321738073905376325371437132707310
private theorem box27658_6_gram168_checked : box27658_6_gram168.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram167_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram168_run (by decide +kernel)

private def box27658_6_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram167_right.bind (run row27658Orientation.signs 22 0x536265ba63b9b5a6b376b6a5b695527365325341b590954065bab084b6739053763243718071507132707310))).map Grid.toRows)
private def box27658_6_gram169_run0 : Option (Grid 12) := box27658_6_gram169_run0Rows.map Grid.ofRows
private theorem box27658_6_gram169_run0_eq : (box27658_6_gram167_right.bind (run row27658Orientation.signs 22 0x536265ba63b9b5a6b376b6a5b695527365325341b590954065bab084b6739053763243718071507132707310)) = box27658_6_gram169_run0 := by decide +kernel

private theorem box27658_6_gram169_run : box27658_6_gram167_right.bind (run row27658Orientation.signs 22 0x536265ba63b9b5a6b376b6a5b695527365325341b590954065bab084b6739053763243718071507132707310) = box27658_6_gram169_run0 :=
  box27658_6_gram169_run0_eq

def box27658_6_gram169 : Tree 12 := .close 22 0x536265ba63b9b5a6b376b6a5b695527365325341b590954065bab084b6739053763243718071507132707310
private theorem box27658_6_gram169_checked : box27658_6_gram169.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram167_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram169_run (by decide +kernel)

def box27658_6_gram167 : Tree 12 := .split 27 0xb781b590b7409540b384b184b084b193905353414031435095409140b3849174905353414031435097409540b0839053437180715071 0 7 (134404392394453) box27658_6_gram168 box27658_6_gram169
private theorem box27658_6_gram167_checked : box27658_6_gram167.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram165_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram167_run box27658_6_gram167_left_eq box27658_6_gram167_right_eq box27658_6_gram168_checked box27658_6_gram169_checked

def box27658_6_gram165 : Tree 12 := .split 21 0x715484715471807150719540b38471549053547150715341403143509540715454717154547143715071 0 7 (127291571181910) box27658_6_gram166 box27658_6_gram167
private theorem box27658_6_gram165_checked : box27658_6_gram165.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram164_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram165_run box27658_6_gram165_left_eq box27658_6_gram165_right_eq box27658_6_gram166_checked box27658_6_gram167_checked

private def box27658_6_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram164_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_6_gram170_run0 : Option (Grid 12) := box27658_6_gram170_run0Rows.map Grid.ofRows
private theorem box27658_6_gram170_run0_eq : (box27658_6_gram164_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_6_gram170_run0 := by decide +kernel

private theorem box27658_6_gram170_run : box27658_6_gram164_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_6_gram170_run0 :=
  box27658_6_gram170_run0_eq

def box27658_6_gram170 : Tree 12 := .close 1 0x7210
private theorem box27658_6_gram170_checked : box27658_6_gram170.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram164_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram170_run (by decide +kernel)

def box27658_6_gram164 : Tree 12 := .split 8 0x71545471715454717154547171545471 0 7 (141517213606996) box27658_6_gram165 box27658_6_gram170
theorem box27658_6_gram164_checked : box27658_6_gram164.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram122_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram164_run box27658_6_gram164_left_eq box27658_6_gram164_right_eq box27658_6_gram165_checked box27658_6_gram170_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
