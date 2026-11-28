module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box11.Bounds

/-! # Gram checks for row 12134 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_11_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram134_right.bind (run row12134Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12134_11_gram200_run0 : Option (Grid 12) := box12134_11_gram200_run0Rows.map Grid.ofRows
private theorem box12134_11_gram200_run0_eq : (box12134_11_gram134_right.bind (run row12134Orientation.signs 1 0x91a4)) = box12134_11_gram200_run0 := by decide +kernel

private theorem box12134_11_gram200_run : box12134_11_gram134_right.bind (run row12134Orientation.signs 1 0x91a4) = box12134_11_gram200_run0 :=
  box12134_11_gram200_run0_eq

private def box12134_11_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram200_run0 0 0 3 9 (162539828117554) false).map Grid.toRows)
private def box12134_11_gram200_left : Option (Grid 12) := box12134_11_gram200_leftRows.map Grid.ofRows
private theorem box12134_11_gram200_left_eq : splitChild? row12134Orientation.signs box12134_11_gram200_run0 0 0 3 9 (162539828117554) false = box12134_11_gram200_left := by decide +kernel

private def box12134_11_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram200_run0 0 0 3 9 (162539828117554) true).map Grid.toRows)
private def box12134_11_gram200_right : Option (Grid 12) := box12134_11_gram200_rightRows.map Grid.ofRows
private theorem box12134_11_gram200_right_eq : splitChild? row12134Orientation.signs box12134_11_gram200_run0 0 0 3 9 (162539828117554) true = box12134_11_gram200_right := by decide +kernel

private theorem box12134_11_gram201_run : box12134_11_gram200_left.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram200_left :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram200_left

private def box12134_11_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram200_left 0 0 3 10 (-71177256309251) false).map Grid.toRows)
private def box12134_11_gram201_left : Option (Grid 12) := box12134_11_gram201_leftRows.map Grid.ofRows
private theorem box12134_11_gram201_left_eq : splitChild? row12134Orientation.signs box12134_11_gram200_left 0 0 3 10 (-71177256309251) false = box12134_11_gram201_left := by decide +kernel

private def box12134_11_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram200_left 0 0 3 10 (-71177256309251) true).map Grid.toRows)
private def box12134_11_gram201_right : Option (Grid 12) := box12134_11_gram201_rightRows.map Grid.ofRows
private theorem box12134_11_gram201_right_eq : splitChild? row12134Orientation.signs box12134_11_gram200_left 0 0 3 10 (-71177256309251) true = box12134_11_gram201_right := by decide +kernel

private theorem box12134_11_gram202_run : box12134_11_gram201_left.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram201_left :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram201_left

private def box12134_11_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram201_left 0 0 9 10 (162539828117554) false).map Grid.toRows)
private def box12134_11_gram202_left : Option (Grid 12) := box12134_11_gram202_leftRows.map Grid.ofRows
private theorem box12134_11_gram202_left_eq : splitChild? row12134Orientation.signs box12134_11_gram201_left 0 0 9 10 (162539828117554) false = box12134_11_gram202_left := by decide +kernel

private def box12134_11_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram201_left 0 0 9 10 (162539828117554) true).map Grid.toRows)
private def box12134_11_gram202_right : Option (Grid 12) := box12134_11_gram202_rightRows.map Grid.ofRows
private theorem box12134_11_gram202_right_eq : splitChild? row12134Orientation.signs box12134_11_gram201_left 0 0 9 10 (162539828117554) true = box12134_11_gram202_right := by decide +kernel

private def box12134_11_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram202_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_11_gram203_run0 : Option (Grid 12) := box12134_11_gram203_run0Rows.map Grid.ofRows
private theorem box12134_11_gram203_run0_eq : (box12134_11_gram202_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_11_gram203_run0 := by decide +kernel

private theorem box12134_11_gram203_run : box12134_11_gram202_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_11_gram203_run0 :=
  box12134_11_gram203_run0_eq

private def box12134_11_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram203_run0 0 0 3 9 (139699185165478) false).map Grid.toRows)
private def box12134_11_gram203_left : Option (Grid 12) := box12134_11_gram203_leftRows.map Grid.ofRows
private theorem box12134_11_gram203_left_eq : splitChild? row12134Orientation.signs box12134_11_gram203_run0 0 0 3 9 (139699185165478) false = box12134_11_gram203_left := by decide +kernel

private def box12134_11_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram203_run0 0 0 3 9 (139699185165478) true).map Grid.toRows)
private def box12134_11_gram203_right : Option (Grid 12) := box12134_11_gram203_rightRows.map Grid.ofRows
private theorem box12134_11_gram203_right_eq : splitChild? row12134Orientation.signs box12134_11_gram203_run0 0 0 3 9 (139699185165478) true = box12134_11_gram203_right := by decide +kernel

private def box12134_11_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram203_left.bind (run row12134Orientation.signs 5 0x8173b39887a3a8938193))).map Grid.toRows)
private def box12134_11_gram204_run0 : Option (Grid 12) := box12134_11_gram204_run0Rows.map Grid.ofRows
private theorem box12134_11_gram204_run0_eq : (box12134_11_gram203_left.bind (run row12134Orientation.signs 5 0x8173b39887a3a8938193)) = box12134_11_gram204_run0 := by decide +kernel

private theorem box12134_11_gram204_run : box12134_11_gram203_left.bind (run row12134Orientation.signs 5 0x8173b39887a3a8938193) = box12134_11_gram204_run0 :=
  box12134_11_gram204_run0_eq

private def box12134_11_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram204_run0 0 0 3 10 (-94017899261327) false).map Grid.toRows)
private def box12134_11_gram204_left : Option (Grid 12) := box12134_11_gram204_leftRows.map Grid.ofRows
private theorem box12134_11_gram204_left_eq : splitChild? row12134Orientation.signs box12134_11_gram204_run0 0 0 3 10 (-94017899261327) false = box12134_11_gram204_left := by decide +kernel

private def box12134_11_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram204_run0 0 0 3 10 (-94017899261327) true).map Grid.toRows)
private def box12134_11_gram204_right : Option (Grid 12) := box12134_11_gram204_rightRows.map Grid.ofRows
private theorem box12134_11_gram204_right_eq : splitChild? row12134Orientation.signs box12134_11_gram204_run0 0 0 3 10 (-94017899261327) true = box12134_11_gram204_right := by decide +kernel

private def box12134_11_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram204_left.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847143a787a3))).map Grid.toRows)
private def box12134_11_gram205_run0 : Option (Grid 12) := box12134_11_gram205_run0Rows.map Grid.ofRows
private theorem box12134_11_gram205_run0_eq : (box12134_11_gram204_left.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847143a787a3)) = box12134_11_gram205_run0 := by decide +kernel

private theorem box12134_11_gram205_run : box12134_11_gram204_left.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847143a787a3) = box12134_11_gram205_run0 :=
  box12134_11_gram205_run0_eq

def box12134_11_gram205 : Tree 12 := .close 12 0xa041a03140314398a19491838173a0737081847143a787a3
private theorem box12134_11_gram205_checked : box12134_11_gram205.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram204_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram205_run (by decide +kernel)

private def box12134_11_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram204_right.bind (run row12134Orientation.signs 15 0xa081a041a03140314398a19491838173a0737081847143bab3a787a3a893))).map Grid.toRows)
private def box12134_11_gram206_run0 : Option (Grid 12) := box12134_11_gram206_run0Rows.map Grid.ofRows
private theorem box12134_11_gram206_run0_eq : (box12134_11_gram204_right.bind (run row12134Orientation.signs 15 0xa081a041a03140314398a19491838173a0737081847143bab3a787a3a893)) = box12134_11_gram206_run0 := by decide +kernel

private theorem box12134_11_gram206_run : box12134_11_gram204_right.bind (run row12134Orientation.signs 15 0xa081a041a03140314398a19491838173a0737081847143bab3a787a3a893) = box12134_11_gram206_run0 :=
  box12134_11_gram206_run0_eq

def box12134_11_gram206 : Tree 12 := .close 15 0xa081a041a03140314398a19491838173a0737081847143bab3a787a3a893
private theorem box12134_11_gram206_checked : box12134_11_gram206.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram204_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram206_run (by decide +kernel)

def box12134_11_gram204 : Tree 12 := .split 5 0x8173b39887a3a8938193 3 10 (-94017899261327) box12134_11_gram205 box12134_11_gram206
private theorem box12134_11_gram204_checked : box12134_11_gram204.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram203_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram204_run box12134_11_gram204_left_eq box12134_11_gram204_right_eq box12134_11_gram205_checked box12134_11_gram206_checked

private def box12134_11_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram203_right.bind (run row12134Orientation.signs 32 0xa09490a3a0734031a390a940431090a490a3a07370814031431043988471403143988173847187a3a89090a3a093a07370818731903181939183817387a3a893))).map Grid.toRows)
private def box12134_11_gram207_run0 : Option (Grid 12) := box12134_11_gram207_run0Rows.map Grid.ofRows
private theorem box12134_11_gram207_run0_eq : (box12134_11_gram203_right.bind (run row12134Orientation.signs 32 0xa09490a3a0734031a390a940431090a490a3a07370814031431043988471403143988173847187a3a89090a3a093a07370818731903181939183817387a3a893)) = box12134_11_gram207_run0 := by decide +kernel

private theorem box12134_11_gram207_run : box12134_11_gram203_right.bind (run row12134Orientation.signs 32 0xa09490a3a0734031a390a940431090a490a3a07370814031431043988471403143988173847187a3a89090a3a093a07370818731903181939183817387a3a893) = box12134_11_gram207_run0 :=
  box12134_11_gram207_run0_eq

def box12134_11_gram207 : Tree 12 := .close 32 0xa09490a3a0734031a390a940431090a490a3a07370814031431043988471403143988173847187a3a89090a3a093a07370818731903181939183817387a3a893
private theorem box12134_11_gram207_checked : box12134_11_gram207.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram203_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram207_run (by decide +kernel)

def box12134_11_gram203 : Tree 12 := .split 1 0xb4a9 3 9 (139699185165478) box12134_11_gram204 box12134_11_gram207
private theorem box12134_11_gram203_checked : box12134_11_gram203.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram202_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram203_run box12134_11_gram203_left_eq box12134_11_gram203_right_eq box12134_11_gram204_checked box12134_11_gram207_checked

private def box12134_11_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram202_right.bind (run row12134Orientation.signs 17 0x319881a7a895a194917487a3819391838173973195ba97a891a4a894a19487a3a893))).map Grid.toRows)
private def box12134_11_gram208_run0 : Option (Grid 12) := box12134_11_gram208_run0Rows.map Grid.ofRows
private theorem box12134_11_gram208_run0_eq : (box12134_11_gram202_right.bind (run row12134Orientation.signs 17 0x319881a7a895a194917487a3819391838173973195ba97a891a4a894a19487a3a893)) = box12134_11_gram208_run0 := by decide +kernel

private theorem box12134_11_gram208_run : box12134_11_gram202_right.bind (run row12134Orientation.signs 17 0x319881a7a895a194917487a3819391838173973195ba97a891a4a894a19487a3a893) = box12134_11_gram208_run0 :=
  box12134_11_gram208_run0_eq

def box12134_11_gram208 : Tree 12 := .close 17 0x319881a7a895a194917487a3819391838173973195ba97a891a4a894a19487a3a893
private theorem box12134_11_gram208_checked : box12134_11_gram208.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram202_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram208_run (by decide +kernel)

def box12134_11_gram202 : Tree 12 := .split 0 0x0 9 10 (162539828117554) box12134_11_gram203 box12134_11_gram208
private theorem box12134_11_gram202_checked : box12134_11_gram202.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram201_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram202_run box12134_11_gram202_left_eq box12134_11_gram202_right_eq box12134_11_gram203_checked box12134_11_gram208_checked

private def box12134_11_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram201_right.bind (run row12134Orientation.signs 1 0xa983))).map Grid.toRows)
private def box12134_11_gram209_run0 : Option (Grid 12) := box12134_11_gram209_run0Rows.map Grid.ofRows
private theorem box12134_11_gram209_run0_eq : (box12134_11_gram201_right.bind (run row12134Orientation.signs 1 0xa983)) = box12134_11_gram209_run0 := by decide +kernel

private theorem box12134_11_gram209_run : box12134_11_gram201_right.bind (run row12134Orientation.signs 1 0xa983) = box12134_11_gram209_run0 :=
  box12134_11_gram209_run0_eq

private def box12134_11_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram209_run0 0 0 9 10 (161045082422171) false).map Grid.toRows)
private def box12134_11_gram209_left : Option (Grid 12) := box12134_11_gram209_leftRows.map Grid.ofRows
private theorem box12134_11_gram209_left_eq : splitChild? row12134Orientation.signs box12134_11_gram209_run0 0 0 9 10 (161045082422171) false = box12134_11_gram209_left := by decide +kernel

private def box12134_11_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram209_run0 0 0 9 10 (161045082422171) true).map Grid.toRows)
private def box12134_11_gram209_right : Option (Grid 12) := box12134_11_gram209_rightRows.map Grid.ofRows
private theorem box12134_11_gram209_right_eq : splitChild? row12134Orientation.signs box12134_11_gram209_run0 0 0 9 10 (161045082422171) true = box12134_11_gram209_right := by decide +kernel

private def box12134_11_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram209_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_11_gram210_run0 : Option (Grid 12) := box12134_11_gram210_run0Rows.map Grid.ofRows
private theorem box12134_11_gram210_run0_eq : (box12134_11_gram209_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_11_gram210_run0 := by decide +kernel

private theorem box12134_11_gram210_run : box12134_11_gram209_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_11_gram210_run0 :=
  box12134_11_gram210_run0_eq

private def box12134_11_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram210_run0 0 0 3 10 (-48336613357175) false).map Grid.toRows)
private def box12134_11_gram210_left : Option (Grid 12) := box12134_11_gram210_leftRows.map Grid.ofRows
private theorem box12134_11_gram210_left_eq : splitChild? row12134Orientation.signs box12134_11_gram210_run0 0 0 3 10 (-48336613357175) false = box12134_11_gram210_left := by decide +kernel

private def box12134_11_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram210_run0 0 0 3 10 (-48336613357175) true).map Grid.toRows)
private def box12134_11_gram210_right : Option (Grid 12) := box12134_11_gram210_rightRows.map Grid.ofRows
private theorem box12134_11_gram210_right_eq : splitChild? row12134Orientation.signs box12134_11_gram210_run0 0 0 3 10 (-48336613357175) true = box12134_11_gram210_right := by decide +kernel

private theorem box12134_11_gram211_run : box12134_11_gram210_left.bind (run row12134Orientation.signs 0 0x0) = box12134_11_gram210_left :=
  run_from_zero row12134Orientation.signs 0 box12134_11_gram210_left

private def box12134_11_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram210_left 0 0 3 9 (139699185165478) false).map Grid.toRows)
private def box12134_11_gram211_left : Option (Grid 12) := box12134_11_gram211_leftRows.map Grid.ofRows
private theorem box12134_11_gram211_left_eq : splitChild? row12134Orientation.signs box12134_11_gram210_left 0 0 3 9 (139699185165478) false = box12134_11_gram211_left := by decide +kernel

private def box12134_11_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram210_left 0 0 3 9 (139699185165478) true).map Grid.toRows)
private def box12134_11_gram211_right : Option (Grid 12) := box12134_11_gram211_rightRows.map Grid.ofRows
private theorem box12134_11_gram211_right_eq : splitChild? row12134Orientation.signs box12134_11_gram210_left 0 0 3 9 (139699185165478) true = box12134_11_gram211_right := by decide +kernel

private def box12134_11_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram211_left.bind (run row12134Orientation.signs 32 0x30a7a09490a370a3a09370939783a073879197817081904197314031431091a48193914343914031a130431097ba91a4a09490a3a0734031a1304310a09470848493a09340318490431090a490a3a093a0737081403143108173403143a987a3a89381939031))).map Grid.toRows)
private def box12134_11_gram212_run0 : Option (Grid 12) := box12134_11_gram212_run0Rows.map Grid.ofRows
private theorem box12134_11_gram212_run0_eq : (box12134_11_gram211_left.bind (run row12134Orientation.signs 32 0x30a7a09490a370a3a09370939783a073879197817081904197314031431091a48193914343914031a130431097ba91a4a09490a3a0734031a1304310a09470848493a09340318490431090a490a3a093a0737081403143108173403143a987a3a89381939031)) = box12134_11_gram212_run0 := by decide +kernel

private def box12134_11_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram212_run0.bind (run row12134Orientation.signs 19 0x30a7a09490a370a3a09370939783a073879197817081904197314031431091a4819391434391))).map Grid.toRows)
private def box12134_11_gram212_run32 : Option (Grid 12) := box12134_11_gram212_run32Rows.map Grid.ofRows
private theorem box12134_11_gram212_run32_eq : (box12134_11_gram212_run0.bind (run row12134Orientation.signs 19 0x30a7a09490a370a3a09370939783a073879197817081904197314031431091a4819391434391)) = box12134_11_gram212_run32 := by decide +kernel

private theorem box12134_11_gram212_run : box12134_11_gram211_left.bind (run row12134Orientation.signs 51 0x30a7a09490a370a3a09370939783a073879197817081904197314031431091a48193914343914031a130431097ba91a4a09490a3a0734031a1304310a09470848493a09340318490431090a490a3a093a0737081403143108173403143a987a3a89381939031) = box12134_11_gram212_run32 :=
  run_from_eq row12134Orientation.signs 32 19 0x30a7a09490a370a3a09370939783a073879197817081904197314031431091a48193914343914031a130431097ba91a4a09490a3a0734031a1304310a09470848493a09340318490431090a490a3a093a0737081403143108173403143a987a3a89381939031 box12134_11_gram212_run0_eq (box12134_11_gram212_run32_eq)

def box12134_11_gram212 : Tree 12 := .close 51 0x30a7a09490a370a3a09370939783a073879197817081904197314031431091a48193914343914031a130431097ba91a4a09490a3a0734031a1304310a09470848493a09340318490431090a490a3a093a0737081403143108173403143a987a3a89381939031
private theorem box12134_11_gram212_checked : box12134_11_gram212.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram211_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram212_run (by decide +kernel)

private def box12134_11_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram211_right.bind (run row12134Orientation.signs 7 0xb3a7a0737081903187a3a8938193))).map Grid.toRows)
private def box12134_11_gram213_run0 : Option (Grid 12) := box12134_11_gram213_run0Rows.map Grid.ofRows
private theorem box12134_11_gram213_run0_eq : (box12134_11_gram211_right.bind (run row12134Orientation.signs 7 0xb3a7a0737081903187a3a8938193)) = box12134_11_gram213_run0 := by decide +kernel

private theorem box12134_11_gram213_run : box12134_11_gram211_right.bind (run row12134Orientation.signs 7 0xb3a7a0737081903187a3a8938193) = box12134_11_gram213_run0 :=
  box12134_11_gram213_run0_eq

private def box12134_11_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram213_run0 0 0 9 10 (138951812317786) false).map Grid.toRows)
private def box12134_11_gram213_left : Option (Grid 12) := box12134_11_gram213_leftRows.map Grid.ofRows
private theorem box12134_11_gram213_left_eq : splitChild? row12134Orientation.signs box12134_11_gram213_run0 0 0 9 10 (138951812317786) false = box12134_11_gram213_left := by decide +kernel

private def box12134_11_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram213_run0 0 0 9 10 (138951812317786) true).map Grid.toRows)
private def box12134_11_gram213_right : Option (Grid 12) := box12134_11_gram213_rightRows.map Grid.ofRows
private theorem box12134_11_gram213_right_eq : splitChild? row12134Orientation.signs box12134_11_gram213_run0 0 0 9 10 (138951812317786) true = box12134_11_gram213_right := by decide +kernel

private def box12134_11_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram213_left.bind (run row12134Orientation.signs 13 0x431043bab3a940a990a4b394a094a074403143bab4a943a990a3))).map Grid.toRows)
private def box12134_11_gram214_run0 : Option (Grid 12) := box12134_11_gram214_run0Rows.map Grid.ofRows
private theorem box12134_11_gram214_run0_eq : (box12134_11_gram213_left.bind (run row12134Orientation.signs 13 0x431043bab3a940a990a4b394a094a074403143bab4a943a990a3)) = box12134_11_gram214_run0 := by decide +kernel

private theorem box12134_11_gram214_run : box12134_11_gram213_left.bind (run row12134Orientation.signs 13 0x431043bab3a940a990a4b394a094a074403143bab4a943a990a3) = box12134_11_gram214_run0 :=
  box12134_11_gram214_run0_eq

def box12134_11_gram214 : Tree 12 := .close 13 0x431043bab3a940a990a4b394a094a074403143bab4a943a990a3
private theorem box12134_11_gram214_checked : box12134_11_gram214.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram213_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram214_run (by decide +kernel)

private def box12134_11_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram213_right.bind (run row12134Orientation.signs 11 0xa09490a3a093a0737081403143bab4a943a987a3a893))).map Grid.toRows)
private def box12134_11_gram215_run0 : Option (Grid 12) := box12134_11_gram215_run0Rows.map Grid.ofRows
private theorem box12134_11_gram215_run0_eq : (box12134_11_gram213_right.bind (run row12134Orientation.signs 11 0xa09490a3a093a0737081403143bab4a943a987a3a893)) = box12134_11_gram215_run0 := by decide +kernel

private theorem box12134_11_gram215_run : box12134_11_gram213_right.bind (run row12134Orientation.signs 11 0xa09490a3a093a0737081403143bab4a943a987a3a893) = box12134_11_gram215_run0 :=
  box12134_11_gram215_run0_eq

def box12134_11_gram215 : Tree 12 := .close 11 0xa09490a3a093a0737081403143bab4a943a987a3a893
private theorem box12134_11_gram215_checked : box12134_11_gram215.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram213_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram215_run (by decide +kernel)

def box12134_11_gram213 : Tree 12 := .split 7 0xb3a7a0737081903187a3a8938193 9 10 (138951812317786) box12134_11_gram214 box12134_11_gram215
private theorem box12134_11_gram213_checked : box12134_11_gram213.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram211_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram213_run box12134_11_gram213_left_eq box12134_11_gram213_right_eq box12134_11_gram214_checked box12134_11_gram215_checked

def box12134_11_gram211 : Tree 12 := .split 0 0x0 3 9 (139699185165478) box12134_11_gram212 box12134_11_gram213
private theorem box12134_11_gram211_checked : box12134_11_gram211.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram210_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram211_run box12134_11_gram211_left_eq box12134_11_gram211_right_eq box12134_11_gram212_checked box12134_11_gram213_checked

private def box12134_11_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram210_right.bind (run row12134Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box12134_11_gram216_run0 : Option (Grid 12) := box12134_11_gram216_run0Rows.map Grid.ofRows
private theorem box12134_11_gram216_run0_eq : (box12134_11_gram210_right.bind (run row12134Orientation.signs 1 0x87a3)) = box12134_11_gram216_run0 := by decide +kernel

private theorem box12134_11_gram216_run : box12134_11_gram210_right.bind (run row12134Orientation.signs 1 0x87a3) = box12134_11_gram216_run0 :=
  box12134_11_gram216_run0_eq

private def box12134_11_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram216_run0 0 0 3 9 (139699185165478) false).map Grid.toRows)
private def box12134_11_gram216_left : Option (Grid 12) := box12134_11_gram216_leftRows.map Grid.ofRows
private theorem box12134_11_gram216_left_eq : splitChild? row12134Orientation.signs box12134_11_gram216_run0 0 0 3 9 (139699185165478) false = box12134_11_gram216_left := by decide +kernel

private def box12134_11_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram216_run0 0 0 3 9 (139699185165478) true).map Grid.toRows)
private def box12134_11_gram216_right : Option (Grid 12) := box12134_11_gram216_rightRows.map Grid.ofRows
private theorem box12134_11_gram216_right_eq : splitChild? row12134Orientation.signs box12134_11_gram216_run0 0 0 3 9 (139699185165478) true = box12134_11_gram216_right := by decide +kernel

private def box12134_11_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram216_left.bind (run row12134Orientation.signs 13 0xa943431043bab3a9b3a7b394a39440314310b76575a3403143a9))).map Grid.toRows)
private def box12134_11_gram217_run0 : Option (Grid 12) := box12134_11_gram217_run0Rows.map Grid.ofRows
private theorem box12134_11_gram217_run0_eq : (box12134_11_gram216_left.bind (run row12134Orientation.signs 13 0xa943431043bab3a9b3a7b394a39440314310b76575a3403143a9)) = box12134_11_gram217_run0 := by decide +kernel

private theorem box12134_11_gram217_run : box12134_11_gram216_left.bind (run row12134Orientation.signs 13 0xa943431043bab3a9b3a7b394a39440314310b76575a3403143a9) = box12134_11_gram217_run0 :=
  box12134_11_gram217_run0_eq

def box12134_11_gram217 : Tree 12 := .close 13 0xa943431043bab3a9b3a7b394a39440314310b76575a3403143a9
private theorem box12134_11_gram217_checked : box12134_11_gram217.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram216_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram217_run (by decide +kernel)

private def box12134_11_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram216_right.bind (run row12134Orientation.signs 20 0xa320a210a09490a3a073a94340314310a39440314310a09370819041403143a98193439191749783))).map Grid.toRows)
private def box12134_11_gram218_run0 : Option (Grid 12) := box12134_11_gram218_run0Rows.map Grid.ofRows
private theorem box12134_11_gram218_run0_eq : (box12134_11_gram216_right.bind (run row12134Orientation.signs 20 0xa320a210a09490a3a073a94340314310a39440314310a09370819041403143a98193439191749783)) = box12134_11_gram218_run0 := by decide +kernel

private theorem box12134_11_gram218_run : box12134_11_gram216_right.bind (run row12134Orientation.signs 20 0xa320a210a09490a3a073a94340314310a39440314310a09370819041403143a98193439191749783) = box12134_11_gram218_run0 :=
  box12134_11_gram218_run0_eq

def box12134_11_gram218 : Tree 12 := .close 20 0xa320a210a09490a3a073a94340314310a39440314310a09370819041403143a98193439191749783
private theorem box12134_11_gram218_checked : box12134_11_gram218.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram216_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram218_run (by decide +kernel)

def box12134_11_gram216 : Tree 12 := .split 1 0x87a3 3 9 (139699185165478) box12134_11_gram217 box12134_11_gram218
private theorem box12134_11_gram216_checked : box12134_11_gram216.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram210_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram216_run box12134_11_gram216_left_eq box12134_11_gram216_right_eq box12134_11_gram217_checked box12134_11_gram218_checked

def box12134_11_gram210 : Tree 12 := .split 1 0xb4a9 3 10 (-48336613357175) box12134_11_gram211 box12134_11_gram216
private theorem box12134_11_gram210_checked : box12134_11_gram210.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram209_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram210_run box12134_11_gram210_left_eq box12134_11_gram210_right_eq box12134_11_gram211_checked box12134_11_gram216_checked

private def box12134_11_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram209_right.bind (run row12134Orientation.signs 32 0x70527291927197312130321075a9219797a572a591a497319580a18075a9a08590a4917480a3a081958097a5a89590a4403195804310509890a4a08140314310a093904140314310403143108193439197314031a194917443919731a085917497ba97a5a895b76575a395ba53a991a492a3))).map Grid.toRows)
private def box12134_11_gram219_run0 : Option (Grid 12) := box12134_11_gram219_run0Rows.map Grid.ofRows
private theorem box12134_11_gram219_run0_eq : (box12134_11_gram209_right.bind (run row12134Orientation.signs 32 0x70527291927197312130321075a9219797a572a591a497319580a18075a9a08590a4917480a3a081958097a5a89590a4403195804310509890a4a08140314310a093904140314310403143108193439197314031a194917443919731a085917497ba97a5a895b76575a395ba53a991a492a3)) = box12134_11_gram219_run0 := by decide +kernel

private def box12134_11_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram219_run0.bind (run row12134Orientation.signs 25 0x70527291927197312130321075a9219797a572a591a497319580a18075a9a08590a4917480a3a081958097a5a89590a44031))).map Grid.toRows)
private def box12134_11_gram219_run32 : Option (Grid 12) := box12134_11_gram219_run32Rows.map Grid.ofRows
private theorem box12134_11_gram219_run32_eq : (box12134_11_gram219_run0.bind (run row12134Orientation.signs 25 0x70527291927197312130321075a9219797a572a591a497319580a18075a9a08590a4917480a3a081958097a5a89590a44031)) = box12134_11_gram219_run32 := by decide +kernel

private theorem box12134_11_gram219_run : box12134_11_gram209_right.bind (run row12134Orientation.signs 57 0x70527291927197312130321075a9219797a572a591a497319580a18075a9a08590a4917480a3a081958097a5a89590a4403195804310509890a4a08140314310a093904140314310403143108193439197314031a194917443919731a085917497ba97a5a895b76575a395ba53a991a492a3) = box12134_11_gram219_run32 :=
  run_from_eq row12134Orientation.signs 32 25 0x70527291927197312130321075a9219797a572a591a497319580a18075a9a08590a4917480a3a081958097a5a89590a4403195804310509890a4a08140314310a093904140314310403143108193439197314031a194917443919731a085917497ba97a5a895b76575a395ba53a991a492a3 box12134_11_gram219_run0_eq (box12134_11_gram219_run32_eq)

def box12134_11_gram219 : Tree 12 := .close 57 0x70527291927197312130321075a9219797a572a591a497319580a18075a9a08590a4917480a3a081958097a5a89590a4403195804310509890a4a08140314310a093904140314310403143108193439197314031a194917443919731a085917497ba97a5a895b76575a395ba53a991a492a3
private theorem box12134_11_gram219_checked : box12134_11_gram219.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram209_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram219_run (by decide +kernel)

def box12134_11_gram209 : Tree 12 := .split 1 0xa983 9 10 (161045082422171) box12134_11_gram210 box12134_11_gram219
private theorem box12134_11_gram209_checked : box12134_11_gram209.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram201_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram209_run box12134_11_gram209_left_eq box12134_11_gram209_right_eq box12134_11_gram210_checked box12134_11_gram219_checked

def box12134_11_gram201 : Tree 12 := .split 0 0x0 3 10 (-71177256309251) box12134_11_gram202 box12134_11_gram209
private theorem box12134_11_gram201_checked : box12134_11_gram201.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram200_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram201_run box12134_11_gram201_left_eq box12134_11_gram201_right_eq box12134_11_gram202_checked box12134_11_gram209_checked

private def box12134_11_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram200_right.bind (run row12134Orientation.signs 2 0x53989183))).map Grid.toRows)
private def box12134_11_gram220_run0 : Option (Grid 12) := box12134_11_gram220_run0Rows.map Grid.ofRows
private theorem box12134_11_gram220_run0_eq : (box12134_11_gram200_right.bind (run row12134Orientation.signs 2 0x53989183)) = box12134_11_gram220_run0 := by decide +kernel

private theorem box12134_11_gram220_run : box12134_11_gram200_right.bind (run row12134Orientation.signs 2 0x53989183) = box12134_11_gram220_run0 :=
  box12134_11_gram220_run0_eq

private def box12134_11_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram220_run0 0 0 3 10 (-71177256309251) false).map Grid.toRows)
private def box12134_11_gram220_left : Option (Grid 12) := box12134_11_gram220_leftRows.map Grid.ofRows
private theorem box12134_11_gram220_left_eq : splitChild? row12134Orientation.signs box12134_11_gram220_run0 0 0 3 10 (-71177256309251) false = box12134_11_gram220_left := by decide +kernel

private def box12134_11_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram220_run0 0 0 3 10 (-71177256309251) true).map Grid.toRows)
private def box12134_11_gram220_right : Option (Grid 12) := box12134_11_gram220_rightRows.map Grid.ofRows
private theorem box12134_11_gram220_right_eq : splitChild? row12134Orientation.signs box12134_11_gram220_run0 0 0 3 10 (-71177256309251) true = box12134_11_gram220_right := by decide +kernel

private def box12134_11_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram220_left.bind (run row12134Orientation.signs 5 0x81939031b3a7a194a983))).map Grid.toRows)
private def box12134_11_gram221_run0 : Option (Grid 12) := box12134_11_gram221_run0Rows.map Grid.ofRows
private theorem box12134_11_gram221_run0_eq : (box12134_11_gram220_left.bind (run row12134Orientation.signs 5 0x81939031b3a7a194a983)) = box12134_11_gram221_run0 := by decide +kernel

private theorem box12134_11_gram221_run : box12134_11_gram220_left.bind (run row12134Orientation.signs 5 0x81939031b3a7a194a983) = box12134_11_gram221_run0 :=
  box12134_11_gram221_run0_eq

private def box12134_11_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram221_run0 0 0 9 10 (150975721997183) false).map Grid.toRows)
private def box12134_11_gram221_left : Option (Grid 12) := box12134_11_gram221_leftRows.map Grid.ofRows
private theorem box12134_11_gram221_left_eq : splitChild? row12134Orientation.signs box12134_11_gram221_run0 0 0 9 10 (150975721997183) false = box12134_11_gram221_left := by decide +kernel

private def box12134_11_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram221_run0 0 0 9 10 (150975721997183) true).map Grid.toRows)
private def box12134_11_gram221_right : Option (Grid 12) := box12134_11_gram221_rightRows.map Grid.ofRows
private theorem box12134_11_gram221_right_eq : splitChild? row12134Orientation.signs box12134_11_gram221_run0 0 0 9 10 (150975721997183) true = box12134_11_gram221_right := by decide +kernel

private def box12134_11_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram221_left.bind (run row12134Orientation.signs 9 0x403143baa073b3a17081b19487a3b4a9a894))).map Grid.toRows)
private def box12134_11_gram222_run0 : Option (Grid 12) := box12134_11_gram222_run0Rows.map Grid.ofRows
private theorem box12134_11_gram222_run0_eq : (box12134_11_gram221_left.bind (run row12134Orientation.signs 9 0x403143baa073b3a17081b19487a3b4a9a894)) = box12134_11_gram222_run0 := by decide +kernel

private theorem box12134_11_gram222_run : box12134_11_gram221_left.bind (run row12134Orientation.signs 9 0x403143baa073b3a17081b19487a3b4a9a894) = box12134_11_gram222_run0 :=
  box12134_11_gram222_run0_eq

private def box12134_11_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram222_run0 0 0 3 9 (185380471069630) false).map Grid.toRows)
private def box12134_11_gram222_left : Option (Grid 12) := box12134_11_gram222_leftRows.map Grid.ofRows
private theorem box12134_11_gram222_left_eq : splitChild? row12134Orientation.signs box12134_11_gram222_run0 0 0 3 9 (185380471069630) false = box12134_11_gram222_left := by decide +kernel

private def box12134_11_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram222_run0 0 0 3 9 (185380471069630) true).map Grid.toRows)
private def box12134_11_gram222_right : Option (Grid 12) := box12134_11_gram222_rightRows.map Grid.ofRows
private theorem box12134_11_gram222_right_eq : splitChild? row12134Orientation.signs box12134_11_gram222_run0 0 0 3 9 (185380471069630) true = box12134_11_gram222_right := by decide +kernel

private def box12134_11_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram222_left.bind (run row12134Orientation.signs 25 0x319881a7a194917487a397839183873181a0a890a194a09490a3819391838173a0737081408187a3a89384938193a0939031))).map Grid.toRows)
private def box12134_11_gram223_run0 : Option (Grid 12) := box12134_11_gram223_run0Rows.map Grid.ofRows
private theorem box12134_11_gram223_run0_eq : (box12134_11_gram222_left.bind (run row12134Orientation.signs 25 0x319881a7a194917487a397839183873181a0a890a194a09490a3819391838173a0737081408187a3a89384938193a0939031)) = box12134_11_gram223_run0 := by decide +kernel

private theorem box12134_11_gram223_run : box12134_11_gram222_left.bind (run row12134Orientation.signs 25 0x319881a7a194917487a397839183873181a0a890a194a09490a3819391838173a0737081408187a3a89384938193a0939031) = box12134_11_gram223_run0 :=
  box12134_11_gram223_run0_eq

def box12134_11_gram223 : Tree 12 := .close 25 0x319881a7a194917487a397839183873181a0a890a194a09490a3819391838173a0737081408187a3a89384938193a0939031
private theorem box12134_11_gram223_checked : box12134_11_gram223.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram222_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram223_run (by decide +kernel)

private def box12134_11_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram222_right.bind (run row12134Orientation.signs 7 0x30a1a081a19491a38193a0939183))).map Grid.toRows)
private def box12134_11_gram224_run0 : Option (Grid 12) := box12134_11_gram224_run0Rows.map Grid.ofRows
private theorem box12134_11_gram224_run0_eq : (box12134_11_gram222_right.bind (run row12134Orientation.signs 7 0x30a1a081a19491a38193a0939183)) = box12134_11_gram224_run0 := by decide +kernel

private theorem box12134_11_gram224_run : box12134_11_gram222_right.bind (run row12134Orientation.signs 7 0x30a1a081a19491a38193a0939183) = box12134_11_gram224_run0 :=
  box12134_11_gram224_run0_eq

def box12134_11_gram224 : Tree 12 := .close 7 0x30a1a081a19491a38193a0939183
private theorem box12134_11_gram224_checked : box12134_11_gram224.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram222_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram224_run (by decide +kernel)

def box12134_11_gram222 : Tree 12 := .split 9 0x403143baa073b3a17081b19487a3b4a9a894 3 9 (185380471069630) box12134_11_gram223 box12134_11_gram224
private theorem box12134_11_gram222_checked : box12134_11_gram222.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram221_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram222_run box12134_11_gram222_left_eq box12134_11_gram222_right_eq box12134_11_gram223_checked box12134_11_gram224_checked

private def box12134_11_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram221_right.bind (run row12134Orientation.signs 13 0xa8718741a83184bab4a981a7a895a395a19487a395a391a3a893))).map Grid.toRows)
private def box12134_11_gram225_run0 : Option (Grid 12) := box12134_11_gram225_run0Rows.map Grid.ofRows
private theorem box12134_11_gram225_run0_eq : (box12134_11_gram221_right.bind (run row12134Orientation.signs 13 0xa8718741a83184bab4a981a7a895a395a19487a395a391a3a893)) = box12134_11_gram225_run0 := by decide +kernel

private theorem box12134_11_gram225_run : box12134_11_gram221_right.bind (run row12134Orientation.signs 13 0xa8718741a83184bab4a981a7a895a395a19487a395a391a3a893) = box12134_11_gram225_run0 :=
  box12134_11_gram225_run0_eq

def box12134_11_gram225 : Tree 12 := .close 13 0xa8718741a83184bab4a981a7a895a395a19487a395a391a3a893
private theorem box12134_11_gram225_checked : box12134_11_gram225.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram221_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram225_run (by decide +kernel)

def box12134_11_gram221 : Tree 12 := .split 5 0x81939031b3a7a194a983 9 10 (150975721997183) box12134_11_gram222 box12134_11_gram225
private theorem box12134_11_gram221_checked : box12134_11_gram221.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram220_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram221_run box12134_11_gram221_left_eq box12134_11_gram221_right_eq box12134_11_gram222_checked box12134_11_gram225_checked

private def box12134_11_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram220_right.bind (run row12134Orientation.signs 2 0xa983a073))).map Grid.toRows)
private def box12134_11_gram226_run0 : Option (Grid 12) := box12134_11_gram226_run0Rows.map Grid.ofRows
private theorem box12134_11_gram226_run0_eq : (box12134_11_gram220_right.bind (run row12134Orientation.signs 2 0xa983a073)) = box12134_11_gram226_run0 := by decide +kernel

private theorem box12134_11_gram226_run : box12134_11_gram220_right.bind (run row12134Orientation.signs 2 0xa983a073) = box12134_11_gram226_run0 :=
  box12134_11_gram226_run0_eq

private def box12134_11_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram226_run0 0 0 9 10 (155172100409804) false).map Grid.toRows)
private def box12134_11_gram226_left : Option (Grid 12) := box12134_11_gram226_leftRows.map Grid.ofRows
private theorem box12134_11_gram226_left_eq : splitChild? row12134Orientation.signs box12134_11_gram226_run0 0 0 9 10 (155172100409804) false = box12134_11_gram226_left := by decide +kernel

private def box12134_11_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram226_run0 0 0 9 10 (155172100409804) true).map Grid.toRows)
private def box12134_11_gram226_right : Option (Grid 12) := box12134_11_gram226_rightRows.map Grid.ofRows
private theorem box12134_11_gram226_right_eq : splitChild? row12134Orientation.signs box12134_11_gram226_run0 0 0 9 10 (155172100409804) true = box12134_11_gram226_right := by decide +kernel

private def box12134_11_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram226_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_11_gram227_run0 : Option (Grid 12) := box12134_11_gram227_run0Rows.map Grid.ofRows
private theorem box12134_11_gram227_run0_eq : (box12134_11_gram226_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_11_gram227_run0 := by decide +kernel

private theorem box12134_11_gram227_run : box12134_11_gram226_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_11_gram227_run0 :=
  box12134_11_gram227_run0_eq

private def box12134_11_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram227_run0 0 0 3 9 (185380471069630) false).map Grid.toRows)
private def box12134_11_gram227_left : Option (Grid 12) := box12134_11_gram227_leftRows.map Grid.ofRows
private theorem box12134_11_gram227_left_eq : splitChild? row12134Orientation.signs box12134_11_gram227_run0 0 0 3 9 (185380471069630) false = box12134_11_gram227_left := by decide +kernel

private def box12134_11_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram227_run0 0 0 3 9 (185380471069630) true).map Grid.toRows)
private def box12134_11_gram227_right : Option (Grid 12) := box12134_11_gram227_rightRows.map Grid.ofRows
private theorem box12134_11_gram227_right_eq : splitChild? row12134Orientation.signs box12134_11_gram227_run0 0 0 3 9 (185380471069630) true = box12134_11_gram227_right := by decide +kernel

private def box12134_11_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram227_left.bind (run row12134Orientation.signs 5 0xb194a194819391839031))).map Grid.toRows)
private def box12134_11_gram228_run0 : Option (Grid 12) := box12134_11_gram228_run0Rows.map Grid.ofRows
private theorem box12134_11_gram228_run0_eq : (box12134_11_gram227_left.bind (run row12134Orientation.signs 5 0xb194a194819391839031)) = box12134_11_gram228_run0 := by decide +kernel

private theorem box12134_11_gram228_run : box12134_11_gram227_left.bind (run row12134Orientation.signs 5 0xb194a194819391839031) = box12134_11_gram228_run0 :=
  box12134_11_gram228_run0_eq

private def box12134_11_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram228_run0 0 0 3 10 (-48336613357175) false).map Grid.toRows)
private def box12134_11_gram228_left : Option (Grid 12) := box12134_11_gram228_leftRows.map Grid.ofRows
private theorem box12134_11_gram228_left_eq : splitChild? row12134Orientation.signs box12134_11_gram228_run0 0 0 3 10 (-48336613357175) false = box12134_11_gram228_left := by decide +kernel

private def box12134_11_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram228_run0 0 0 3 10 (-48336613357175) true).map Grid.toRows)
private def box12134_11_gram228_right : Option (Grid 12) := box12134_11_gram228_rightRows.map Grid.ofRows
private theorem box12134_11_gram228_right_eq : splitChild? row12134Orientation.signs box12134_11_gram228_run0 0 0 3 10 (-48336613357175) true = box12134_11_gram228_right := by decide +kernel

private def box12134_11_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram228_left.bind (run row12134Orientation.signs 7 0x9783a073708187a381a3a893b3a1))).map Grid.toRows)
private def box12134_11_gram229_run0 : Option (Grid 12) := box12134_11_gram229_run0Rows.map Grid.ofRows
private theorem box12134_11_gram229_run0_eq : (box12134_11_gram228_left.bind (run row12134Orientation.signs 7 0x9783a073708187a381a3a893b3a1)) = box12134_11_gram229_run0 := by decide +kernel

private theorem box12134_11_gram229_run : box12134_11_gram228_left.bind (run row12134Orientation.signs 7 0x9783a073708187a381a3a893b3a1) = box12134_11_gram229_run0 :=
  box12134_11_gram229_run0_eq

private def box12134_11_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram229_run0 0 0 9 10 (136015321311603) false).map Grid.toRows)
private def box12134_11_gram229_left : Option (Grid 12) := box12134_11_gram229_leftRows.map Grid.ofRows
private theorem box12134_11_gram229_left_eq : splitChild? row12134Orientation.signs box12134_11_gram229_run0 0 0 9 10 (136015321311603) false = box12134_11_gram229_left := by decide +kernel

private def box12134_11_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_11_gram229_run0 0 0 9 10 (136015321311603) true).map Grid.toRows)
private def box12134_11_gram229_right : Option (Grid 12) := box12134_11_gram229_rightRows.map Grid.ofRows
private theorem box12134_11_gram229_right_eq : splitChild? row12134Orientation.signs box12134_11_gram229_run0 0 0 9 10 (136015321311603) true = box12134_11_gram229_right := by decide +kernel

private def box12134_11_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram229_left.bind (run row12134Orientation.signs 14 0x30a1a031a094a09340819031403143bab4a984a9b3a9917497a390a3))).map Grid.toRows)
private def box12134_11_gram230_run0 : Option (Grid 12) := box12134_11_gram230_run0Rows.map Grid.ofRows
private theorem box12134_11_gram230_run0_eq : (box12134_11_gram229_left.bind (run row12134Orientation.signs 14 0x30a1a031a094a09340819031403143bab4a984a9b3a9917497a390a3)) = box12134_11_gram230_run0 := by decide +kernel

private theorem box12134_11_gram230_run : box12134_11_gram229_left.bind (run row12134Orientation.signs 14 0x30a1a031a094a09340819031403143bab4a984a9b3a9917497a390a3) = box12134_11_gram230_run0 :=
  box12134_11_gram230_run0_eq

def box12134_11_gram230 : Tree 12 := .close 14 0x30a1a031a094a09340819031403143bab4a984a9b3a9917497a390a3
private theorem box12134_11_gram230_checked : box12134_11_gram230.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram229_left = true :=
  Tree.checkToFrom_close_eq box12134_11_gram230_run (by decide +kernel)

private def box12134_11_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram229_right.bind (run row12134Orientation.signs 4 0xa081a031a194a093))).map Grid.toRows)
private def box12134_11_gram231_run0 : Option (Grid 12) := box12134_11_gram231_run0Rows.map Grid.ofRows
private theorem box12134_11_gram231_run0_eq : (box12134_11_gram229_right.bind (run row12134Orientation.signs 4 0xa081a031a194a093)) = box12134_11_gram231_run0 := by decide +kernel

private theorem box12134_11_gram231_run : box12134_11_gram229_right.bind (run row12134Orientation.signs 4 0xa081a031a194a093) = box12134_11_gram231_run0 :=
  box12134_11_gram231_run0_eq

def box12134_11_gram231 : Tree 12 := .close 4 0xa081a031a194a093
private theorem box12134_11_gram231_checked : box12134_11_gram231.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram229_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram231_run (by decide +kernel)

def box12134_11_gram229 : Tree 12 := .split 7 0x9783a073708187a381a3a893b3a1 9 10 (136015321311603) box12134_11_gram230 box12134_11_gram231
private theorem box12134_11_gram229_checked : box12134_11_gram229.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram228_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram229_run box12134_11_gram229_left_eq box12134_11_gram229_right_eq box12134_11_gram230_checked box12134_11_gram231_checked

private def box12134_11_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram228_right.bind (run row12134Orientation.signs 21 0x803282a132a1a23121a0a130a320a21081a3a031a850a130a081a09390319174978387a381a3a893a073))).map Grid.toRows)
private def box12134_11_gram232_run0 : Option (Grid 12) := box12134_11_gram232_run0Rows.map Grid.ofRows
private theorem box12134_11_gram232_run0_eq : (box12134_11_gram228_right.bind (run row12134Orientation.signs 21 0x803282a132a1a23121a0a130a320a21081a3a031a850a130a081a09390319174978387a381a3a893a073)) = box12134_11_gram232_run0 := by decide +kernel

private theorem box12134_11_gram232_run : box12134_11_gram228_right.bind (run row12134Orientation.signs 21 0x803282a132a1a23121a0a130a320a21081a3a031a850a130a081a09390319174978387a381a3a893a073) = box12134_11_gram232_run0 :=
  box12134_11_gram232_run0_eq

def box12134_11_gram232 : Tree 12 := .close 21 0x803282a132a1a23121a0a130a320a21081a3a031a850a130a081a09390319174978387a381a3a893a073
private theorem box12134_11_gram232_checked : box12134_11_gram232.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram228_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram232_run (by decide +kernel)

def box12134_11_gram228 : Tree 12 := .split 5 0xb194a194819391839031 3 10 (-48336613357175) box12134_11_gram229 box12134_11_gram232
private theorem box12134_11_gram228_checked : box12134_11_gram228.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram227_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram228_run box12134_11_gram228_left_eq box12134_11_gram228_right_eq box12134_11_gram229_checked box12134_11_gram232_checked

private def box12134_11_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram227_right.bind (run row12134Orientation.signs 17 0xa23132a021a0a130a210a031a094a04190314031439884a143a1a194819391839083))).map Grid.toRows)
private def box12134_11_gram233_run0 : Option (Grid 12) := box12134_11_gram233_run0Rows.map Grid.ofRows
private theorem box12134_11_gram233_run0_eq : (box12134_11_gram227_right.bind (run row12134Orientation.signs 17 0xa23132a021a0a130a210a031a094a04190314031439884a143a1a194819391839083)) = box12134_11_gram233_run0 := by decide +kernel

private theorem box12134_11_gram233_run : box12134_11_gram227_right.bind (run row12134Orientation.signs 17 0xa23132a021a0a130a210a031a094a04190314031439884a143a1a194819391839083) = box12134_11_gram233_run0 :=
  box12134_11_gram233_run0_eq

def box12134_11_gram233 : Tree 12 := .close 17 0xa23132a021a0a130a210a031a094a04190314031439884a143a1a194819391839083
private theorem box12134_11_gram233_checked : box12134_11_gram233.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram227_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram233_run (by decide +kernel)

def box12134_11_gram227 : Tree 12 := .split 1 0xb4a9 3 9 (185380471069630) box12134_11_gram228 box12134_11_gram233
private theorem box12134_11_gram227_checked : box12134_11_gram227.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram226_left = true :=
  Tree.checkToFrom_split_eq box12134_11_gram227_run box12134_11_gram227_left_eq box12134_11_gram227_right_eq box12134_11_gram228_checked box12134_11_gram233_checked

private def box12134_11_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_11_gram226_right.bind (run row12134Orientation.signs 27 0xa251a2312130321051a75197219772959174978387a1873175a997a551a4a19481a38193973195ba54baa8b954b9b4a991a4a19492a3))).map Grid.toRows)
private def box12134_11_gram234_run0 : Option (Grid 12) := box12134_11_gram234_run0Rows.map Grid.ofRows
private theorem box12134_11_gram234_run0_eq : (box12134_11_gram226_right.bind (run row12134Orientation.signs 27 0xa251a2312130321051a75197219772959174978387a1873175a997a551a4a19481a38193973195ba54baa8b954b9b4a991a4a19492a3)) = box12134_11_gram234_run0 := by decide +kernel

private theorem box12134_11_gram234_run : box12134_11_gram226_right.bind (run row12134Orientation.signs 27 0xa251a2312130321051a75197219772959174978387a1873175a997a551a4a19481a38193973195ba54baa8b954b9b4a991a4a19492a3) = box12134_11_gram234_run0 :=
  box12134_11_gram234_run0_eq

def box12134_11_gram234 : Tree 12 := .close 27 0xa251a2312130321051a75197219772959174978387a1873175a997a551a4a19481a38193973195ba54baa8b954b9b4a991a4a19492a3
private theorem box12134_11_gram234_checked : box12134_11_gram234.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram226_right = true :=
  Tree.checkToFrom_close_eq box12134_11_gram234_run (by decide +kernel)

def box12134_11_gram226 : Tree 12 := .split 2 0xa983a073 9 10 (155172100409804) box12134_11_gram227 box12134_11_gram234
private theorem box12134_11_gram226_checked : box12134_11_gram226.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram220_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram226_run box12134_11_gram226_left_eq box12134_11_gram226_right_eq box12134_11_gram227_checked box12134_11_gram234_checked

def box12134_11_gram220 : Tree 12 := .split 2 0x53989183 3 10 (-71177256309251) box12134_11_gram221 box12134_11_gram226
private theorem box12134_11_gram220_checked : box12134_11_gram220.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram200_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram220_run box12134_11_gram220_left_eq box12134_11_gram220_right_eq box12134_11_gram221_checked box12134_11_gram226_checked

def box12134_11_gram200 : Tree 12 := .split 1 0x91a4 3 9 (162539828117554) box12134_11_gram201 box12134_11_gram220
theorem box12134_11_gram200_checked : box12134_11_gram200.checkToFrom row12134Orientation.signs (fun _ => false) box12134_11_gram134_right = true :=
  Tree.checkToFrom_split_eq box12134_11_gram200_run box12134_11_gram200_left_eq box12134_11_gram200_right_eq box12134_11_gram201_checked box12134_11_gram220_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
