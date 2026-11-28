module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box14.Bounds

/-! # Gram checks for row 12134 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_14_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram152_right.bind (run row12134Orientation.signs 3 0xb89595ba91a4))).map Grid.toRows)
private def box12134_14_gram244_run0 : Option (Grid 12) := box12134_14_gram244_run0Rows.map Grid.ofRows
private theorem box12134_14_gram244_run0_eq : (box12134_14_gram152_right.bind (run row12134Orientation.signs 3 0xb89595ba91a4)) = box12134_14_gram244_run0 := by decide +kernel

private theorem box12134_14_gram244_run : box12134_14_gram152_right.bind (run row12134Orientation.signs 3 0xb89595ba91a4) = box12134_14_gram244_run0 :=
  box12134_14_gram244_run0_eq

private def box12134_14_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram244_run0 0 0 3 9 (164191656871557) false).map Grid.toRows)
private def box12134_14_gram244_left : Option (Grid 12) := box12134_14_gram244_leftRows.map Grid.ofRows
private theorem box12134_14_gram244_left_eq : splitChild? row12134Orientation.signs box12134_14_gram244_run0 0 0 3 9 (164191656871557) false = box12134_14_gram244_left := by decide +kernel

private def box12134_14_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram244_run0 0 0 3 9 (164191656871557) true).map Grid.toRows)
private def box12134_14_gram244_right : Option (Grid 12) := box12134_14_gram244_rightRows.map Grid.ofRows
private theorem box12134_14_gram244_right_eq : splitChild? row12134Orientation.signs box12134_14_gram244_run0 0 0 3 9 (164191656871557) true = box12134_14_gram244_right := by decide +kernel

private def box12134_14_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram244_left.bind (run row12134Orientation.signs 1 0xb398))).map Grid.toRows)
private def box12134_14_gram245_run0 : Option (Grid 12) := box12134_14_gram245_run0Rows.map Grid.ofRows
private theorem box12134_14_gram245_run0_eq : (box12134_14_gram244_left.bind (run row12134Orientation.signs 1 0xb398)) = box12134_14_gram245_run0 := by decide +kernel

private theorem box12134_14_gram245_run : box12134_14_gram244_left.bind (run row12134Orientation.signs 1 0xb398) = box12134_14_gram245_run0 :=
  box12134_14_gram245_run0_eq

private def box12134_14_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram245_run0 0 0 3 10 (-73916127129659) false).map Grid.toRows)
private def box12134_14_gram245_left : Option (Grid 12) := box12134_14_gram245_leftRows.map Grid.ofRows
private theorem box12134_14_gram245_left_eq : splitChild? row12134Orientation.signs box12134_14_gram245_run0 0 0 3 10 (-73916127129659) false = box12134_14_gram245_left := by decide +kernel

private def box12134_14_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram245_run0 0 0 3 10 (-73916127129659) true).map Grid.toRows)
private def box12134_14_gram245_right : Option (Grid 12) := box12134_14_gram245_rightRows.map Grid.ofRows
private theorem box12134_14_gram245_right_eq : splitChild? row12134Orientation.signs box12134_14_gram245_run0 0 0 3 10 (-73916127129659) true = box12134_14_gram245_right := by decide +kernel

private def box12134_14_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram245_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_14_gram246_run0 : Option (Grid 12) := box12134_14_gram246_run0Rows.map Grid.ofRows
private theorem box12134_14_gram246_run0_eq : (box12134_14_gram245_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_14_gram246_run0 := by decide +kernel

private theorem box12134_14_gram246_run : box12134_14_gram245_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_14_gram246_run0 :=
  box12134_14_gram246_run0_eq

private def box12134_14_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram246_run0 0 0 9 10 (164002421263123) false).map Grid.toRows)
private def box12134_14_gram246_left : Option (Grid 12) := box12134_14_gram246_leftRows.map Grid.ofRows
private theorem box12134_14_gram246_left_eq : splitChild? row12134Orientation.signs box12134_14_gram246_run0 0 0 9 10 (164002421263123) false = box12134_14_gram246_left := by decide +kernel

private def box12134_14_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram246_run0 0 0 9 10 (164002421263123) true).map Grid.toRows)
private def box12134_14_gram246_right : Option (Grid 12) := box12134_14_gram246_rightRows.map Grid.ofRows
private theorem box12134_14_gram246_right_eq : splitChild? row12134Orientation.signs box12134_14_gram246_run0 0 0 9 10 (164002421263123) true = box12134_14_gram246_right := by decide +kernel

private def box12134_14_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram246_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_14_gram247_run0 : Option (Grid 12) := box12134_14_gram247_run0Rows.map Grid.ofRows
private theorem box12134_14_gram247_run0_eq : (box12134_14_gram246_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_14_gram247_run0 := by decide +kernel

private theorem box12134_14_gram247_run : box12134_14_gram246_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_14_gram247_run0 :=
  box12134_14_gram247_run0_eq

private def box12134_14_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram247_run0 0 0 3 9 (141622774436082) false).map Grid.toRows)
private def box12134_14_gram247_left : Option (Grid 12) := box12134_14_gram247_leftRows.map Grid.ofRows
private theorem box12134_14_gram247_left_eq : splitChild? row12134Orientation.signs box12134_14_gram247_run0 0 0 3 9 (141622774436082) false = box12134_14_gram247_left := by decide +kernel

private def box12134_14_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram247_run0 0 0 3 9 (141622774436082) true).map Grid.toRows)
private def box12134_14_gram247_right : Option (Grid 12) := box12134_14_gram247_rightRows.map Grid.ofRows
private theorem box12134_14_gram247_right_eq : splitChild? row12134Orientation.signs box12134_14_gram247_run0 0 0 3 9 (141622774436082) true = box12134_14_gram247_right := by decide +kernel

private def box12134_14_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram247_left.bind (run row12134Orientation.signs 6 0x817387a3a8938193a0939031))).map Grid.toRows)
private def box12134_14_gram248_run0 : Option (Grid 12) := box12134_14_gram248_run0Rows.map Grid.ofRows
private theorem box12134_14_gram248_run0_eq : (box12134_14_gram247_left.bind (run row12134Orientation.signs 6 0x817387a3a8938193a0939031)) = box12134_14_gram248_run0 := by decide +kernel

private theorem box12134_14_gram248_run : box12134_14_gram247_left.bind (run row12134Orientation.signs 6 0x817387a3a8938193a0939031) = box12134_14_gram248_run0 :=
  box12134_14_gram248_run0_eq

private def box12134_14_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram248_run0 0 0 3 10 (-96485009565134) false).map Grid.toRows)
private def box12134_14_gram248_left : Option (Grid 12) := box12134_14_gram248_leftRows.map Grid.ofRows
private theorem box12134_14_gram248_left_eq : splitChild? row12134Orientation.signs box12134_14_gram248_run0 0 0 3 10 (-96485009565134) false = box12134_14_gram248_left := by decide +kernel

private def box12134_14_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram248_run0 0 0 3 10 (-96485009565134) true).map Grid.toRows)
private def box12134_14_gram248_right : Option (Grid 12) := box12134_14_gram248_rightRows.map Grid.ofRows
private theorem box12134_14_gram248_right_eq : splitChild? row12134Orientation.signs box12134_14_gram248_run0 0 0 3 10 (-96485009565134) true = box12134_14_gram248_right := by decide +kernel

private def box12134_14_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram248_left.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847187a3a893))).map Grid.toRows)
private def box12134_14_gram249_run0 : Option (Grid 12) := box12134_14_gram249_run0Rows.map Grid.ofRows
private theorem box12134_14_gram249_run0_eq : (box12134_14_gram248_left.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847187a3a893)) = box12134_14_gram249_run0 := by decide +kernel

private theorem box12134_14_gram249_run : box12134_14_gram248_left.bind (run row12134Orientation.signs 12 0xa041a03140314398a19491838173a0737081847187a3a893) = box12134_14_gram249_run0 :=
  box12134_14_gram249_run0_eq

def box12134_14_gram249 : Tree 12 := .close 12 0xa041a03140314398a19491838173a0737081847187a3a893
private theorem box12134_14_gram249_checked : box12134_14_gram249.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram248_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram249_run (by decide +kernel)

private def box12134_14_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram248_right.bind (run row12134Orientation.signs 10 0x80a1a081a031a19491838173a073708187a3a893))).map Grid.toRows)
private def box12134_14_gram250_run0 : Option (Grid 12) := box12134_14_gram250_run0Rows.map Grid.ofRows
private theorem box12134_14_gram250_run0_eq : (box12134_14_gram248_right.bind (run row12134Orientation.signs 10 0x80a1a081a031a19491838173a073708187a3a893)) = box12134_14_gram250_run0 := by decide +kernel

private theorem box12134_14_gram250_run : box12134_14_gram248_right.bind (run row12134Orientation.signs 10 0x80a1a081a031a19491838173a073708187a3a893) = box12134_14_gram250_run0 :=
  box12134_14_gram250_run0_eq

def box12134_14_gram250 : Tree 12 := .close 10 0x80a1a081a031a19491838173a073708187a3a893
private theorem box12134_14_gram250_checked : box12134_14_gram250.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram248_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram250_run (by decide +kernel)

def box12134_14_gram248 : Tree 12 := .split 6 0x817387a3a8938193a0939031 3 10 (-96485009565134) box12134_14_gram249 box12134_14_gram250
private theorem box12134_14_gram248_checked : box12134_14_gram248.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram247_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram248_run box12134_14_gram248_left_eq box12134_14_gram248_right_eq box12134_14_gram249_checked box12134_14_gram250_checked

private def box12134_14_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram247_right.bind (run row12134Orientation.signs 32 0xa130a194a09490a39183a07370818731403181a0a890a8504310439890a4a194a09487a390a391838173a073708184714031a8904310439887a38173a0818471873190314031a89043ba4398a19487a390a3a09391838173a073b3a1708184719031a890b1a4a19487a391838173a0737081a89087a3a093a073708187319031a89090a38193a09391838173a0737081903187a391a3a89381939183))).map Grid.toRows)
private def box12134_14_gram251_run0 : Option (Grid 12) := box12134_14_gram251_run0Rows.map Grid.ofRows
private theorem box12134_14_gram251_run0_eq : (box12134_14_gram247_right.bind (run row12134Orientation.signs 32 0xa130a194a09490a39183a07370818731403181a0a890a8504310439890a4a194a09487a390a391838173a073708184714031a8904310439887a38173a0818471873190314031a89043ba4398a19487a390a3a09391838173a073b3a1708184719031a890b1a4a19487a391838173a0737081a89087a3a093a073708187319031a89090a38193a09391838173a0737081903187a391a3a89381939183)) = box12134_14_gram251_run0 := by decide +kernel

private def box12134_14_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram251_run0.bind (run row12134Orientation.signs 32 0xa130a194a09490a39183a07370818731403181a0a890a8504310439890a4a194a09487a390a391838173a073708184714031a8904310439887a38173a0818471873190314031a89043ba4398a19487a390a3a09391838173a073b3a1))).map Grid.toRows)
private def box12134_14_gram251_run32 : Option (Grid 12) := box12134_14_gram251_run32Rows.map Grid.ofRows
private theorem box12134_14_gram251_run32_eq : (box12134_14_gram251_run0.bind (run row12134Orientation.signs 32 0xa130a194a09490a39183a07370818731403181a0a890a8504310439890a4a194a09487a390a391838173a073708184714031a8904310439887a38173a0818471873190314031a89043ba4398a19487a390a3a09391838173a073b3a1)) = box12134_14_gram251_run32 := by decide +kernel

private def box12134_14_gram251_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram251_run32.bind (run row12134Orientation.signs 14 0xa130a194a09490a39183a07370818731403181a0a890a85043104398))).map Grid.toRows)
private def box12134_14_gram251_run64 : Option (Grid 12) := box12134_14_gram251_run64Rows.map Grid.ofRows
private theorem box12134_14_gram251_run64_eq : (box12134_14_gram251_run32.bind (run row12134Orientation.signs 14 0xa130a194a09490a39183a07370818731403181a0a890a85043104398)) = box12134_14_gram251_run64 := by decide +kernel

private theorem box12134_14_gram251_run : box12134_14_gram247_right.bind (run row12134Orientation.signs 78 0xa130a194a09490a39183a07370818731403181a0a890a8504310439890a4a194a09487a390a391838173a073708184714031a8904310439887a38173a0818471873190314031a89043ba4398a19487a390a3a09391838173a073b3a1708184719031a890b1a4a19487a391838173a0737081a89087a3a093a073708187319031a89090a38193a09391838173a0737081903187a391a3a89381939183) = box12134_14_gram251_run64 :=
  run_from_eq row12134Orientation.signs 32 46 0xa130a194a09490a39183a07370818731403181a0a890a8504310439890a4a194a09487a390a391838173a073708184714031a8904310439887a38173a0818471873190314031a89043ba4398a19487a390a3a09391838173a073b3a1708184719031a890b1a4a19487a391838173a0737081a89087a3a093a073708187319031a89090a38193a09391838173a0737081903187a391a3a89381939183 box12134_14_gram251_run0_eq (run_from_eq row12134Orientation.signs 32 14 0xa130a194a09490a39183a07370818731403181a0a890a8504310439890a4a194a09487a390a391838173a073708184714031a8904310439887a38173a0818471873190314031a89043ba4398a19487a390a3a09391838173a073b3a1 box12134_14_gram251_run32_eq (box12134_14_gram251_run64_eq))

def box12134_14_gram251 : Tree 12 := .close 78 0xa130a194a09490a39183a07370818731403181a0a890a8504310439890a4a194a09487a390a391838173a073708184714031a8904310439887a38173a0818471873190314031a89043ba4398a19487a390a3a09391838173a073b3a1708184719031a890b1a4a19487a391838173a0737081a89087a3a093a073708187319031a89090a38193a09391838173a0737081903187a391a3a89381939183
private theorem box12134_14_gram251_checked : box12134_14_gram251.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram247_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram251_run (by decide +kernel)

def box12134_14_gram247 : Tree 12 := .split 1 0xb4a9 3 9 (141622774436082) box12134_14_gram248 box12134_14_gram251
private theorem box12134_14_gram247_checked : box12134_14_gram247.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram246_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram247_run box12134_14_gram247_left_eq box12134_14_gram247_right_eq box12134_14_gram248_checked box12134_14_gram251_checked

private def box12134_14_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram246_right.bind (run row12134Orientation.signs 8 0x9053903195ba53a9539891a4a19491a3))).map Grid.toRows)
private def box12134_14_gram252_run0 : Option (Grid 12) := box12134_14_gram252_run0Rows.map Grid.ofRows
private theorem box12134_14_gram252_run0_eq : (box12134_14_gram246_right.bind (run row12134Orientation.signs 8 0x9053903195ba53a9539891a4a19491a3)) = box12134_14_gram252_run0 := by decide +kernel

private theorem box12134_14_gram252_run : box12134_14_gram246_right.bind (run row12134Orientation.signs 8 0x9053903195ba53a9539891a4a19491a3) = box12134_14_gram252_run0 :=
  box12134_14_gram252_run0_eq

def box12134_14_gram252 : Tree 12 := .close 8 0x9053903195ba53a9539891a4a19491a3
private theorem box12134_14_gram252_checked : box12134_14_gram252.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram246_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram252_run (by decide +kernel)

def box12134_14_gram246 : Tree 12 := .split 1 0xb3a7 9 10 (164002421263123) box12134_14_gram247 box12134_14_gram252
private theorem box12134_14_gram246_checked : box12134_14_gram246.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram245_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram246_run box12134_14_gram246_left_eq box12134_14_gram246_right_eq box12134_14_gram247_checked box12134_14_gram252_checked

private def box12134_14_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram245_right.bind (run row12134Orientation.signs 1 0xa983))).map Grid.toRows)
private def box12134_14_gram253_run0 : Option (Grid 12) := box12134_14_gram253_run0Rows.map Grid.ofRows
private theorem box12134_14_gram253_run0_eq : (box12134_14_gram245_right.bind (run row12134Orientation.signs 1 0xa983)) = box12134_14_gram253_run0 := by decide +kernel

private theorem box12134_14_gram253_run : box12134_14_gram245_right.bind (run row12134Orientation.signs 1 0xa983) = box12134_14_gram253_run0 :=
  box12134_14_gram253_run0_eq

private def box12134_14_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram253_run0 0 0 9 10 (160238913652105) false).map Grid.toRows)
private def box12134_14_gram253_left : Option (Grid 12) := box12134_14_gram253_leftRows.map Grid.ofRows
private theorem box12134_14_gram253_left_eq : splitChild? row12134Orientation.signs box12134_14_gram253_run0 0 0 9 10 (160238913652105) false = box12134_14_gram253_left := by decide +kernel

private def box12134_14_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram253_run0 0 0 9 10 (160238913652105) true).map Grid.toRows)
private def box12134_14_gram253_right : Option (Grid 12) := box12134_14_gram253_rightRows.map Grid.ofRows
private theorem box12134_14_gram253_right_eq : splitChild? row12134Orientation.signs box12134_14_gram253_run0 0 0 9 10 (160238913652105) true = box12134_14_gram253_right := by decide +kernel

private def box12134_14_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram253_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
private def box12134_14_gram254_run0 : Option (Grid 12) := box12134_14_gram254_run0Rows.map Grid.ofRows
private theorem box12134_14_gram254_run0_eq : (box12134_14_gram253_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_14_gram254_run0 := by decide +kernel

private theorem box12134_14_gram254_run : box12134_14_gram253_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_14_gram254_run0 :=
  box12134_14_gram254_run0_eq

private def box12134_14_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram254_run0 0 0 3 9 (141622774436082) false).map Grid.toRows)
private def box12134_14_gram254_left : Option (Grid 12) := box12134_14_gram254_leftRows.map Grid.ofRows
private theorem box12134_14_gram254_left_eq : splitChild? row12134Orientation.signs box12134_14_gram254_run0 0 0 3 9 (141622774436082) false = box12134_14_gram254_left := by decide +kernel

private def box12134_14_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram254_run0 0 0 3 9 (141622774436082) true).map Grid.toRows)
private def box12134_14_gram254_right : Option (Grid 12) := box12134_14_gram254_rightRows.map Grid.ofRows
private theorem box12134_14_gram254_right_eq : splitChild? row12134Orientation.signs box12134_14_gram254_run0 0 0 3 9 (141622774436082) true = box12134_14_gram254_right := by decide +kernel

private def box12134_14_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram254_left.bind (run row12134Orientation.signs 8 0x403143104031431040314310403143a9))).map Grid.toRows)
private def box12134_14_gram255_run0 : Option (Grid 12) := box12134_14_gram255_run0Rows.map Grid.ofRows
private theorem box12134_14_gram255_run0_eq : (box12134_14_gram254_left.bind (run row12134Orientation.signs 8 0x403143104031431040314310403143a9)) = box12134_14_gram255_run0 := by decide +kernel

private theorem box12134_14_gram255_run : box12134_14_gram254_left.bind (run row12134Orientation.signs 8 0x403143104031431040314310403143a9) = box12134_14_gram255_run0 :=
  box12134_14_gram255_run0_eq

private def box12134_14_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram255_run0 0 0 9 10 (139646402826356) false).map Grid.toRows)
private def box12134_14_gram255_left : Option (Grid 12) := box12134_14_gram255_leftRows.map Grid.ofRows
private theorem box12134_14_gram255_left_eq : splitChild? row12134Orientation.signs box12134_14_gram255_run0 0 0 9 10 (139646402826356) false = box12134_14_gram255_left := by decide +kernel

private def box12134_14_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram255_run0 0 0 9 10 (139646402826356) true).map Grid.toRows)
private def box12134_14_gram255_right : Option (Grid 12) := box12134_14_gram255_rightRows.map Grid.ofRows
private theorem box12134_14_gram255_right_eq : splitChild? row12134Orientation.signs box12134_14_gram255_run0 0 0 9 10 (139646402826356) true = box12134_14_gram255_right := by decide +kernel

private def box12134_14_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram255_left.bind (run row12134Orientation.signs 28 0xa320a0949043403132404310421043bab3a9b3a7b76590a4a39475a342a3a04340315340431054ba43bab4a9b3a9b3a7b394a39440314310))).map Grid.toRows)
private def box12134_14_gram256_run0 : Option (Grid 12) := box12134_14_gram256_run0Rows.map Grid.ofRows
private theorem box12134_14_gram256_run0_eq : (box12134_14_gram255_left.bind (run row12134Orientation.signs 28 0xa320a0949043403132404310421043bab3a9b3a7b76590a4a39475a342a3a04340315340431054ba43bab4a9b3a9b3a7b394a39440314310)) = box12134_14_gram256_run0 := by decide +kernel

private theorem box12134_14_gram256_run : box12134_14_gram255_left.bind (run row12134Orientation.signs 28 0xa320a0949043403132404310421043bab3a9b3a7b76590a4a39475a342a3a04340315340431054ba43bab4a9b3a9b3a7b394a39440314310) = box12134_14_gram256_run0 :=
  box12134_14_gram256_run0_eq

def box12134_14_gram256 : Tree 12 := .close 28 0xa320a0949043403132404310421043bab3a9b3a7b76590a4a39475a342a3a04340315340431054ba43bab4a9b3a9b3a7b394a39440314310
private theorem box12134_14_gram256_checked : box12134_14_gram256.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram255_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram256_run (by decide +kernel)

private def box12134_14_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram255_right.bind (run row12134Orientation.signs 17 0x3041439090a4a073708140314310a39487a3a8938193a043403143a991a4a3944310))).map Grid.toRows)
private def box12134_14_gram257_run0 : Option (Grid 12) := box12134_14_gram257_run0Rows.map Grid.ofRows
private theorem box12134_14_gram257_run0_eq : (box12134_14_gram255_right.bind (run row12134Orientation.signs 17 0x3041439090a4a073708140314310a39487a3a8938193a043403143a991a4a3944310)) = box12134_14_gram257_run0 := by decide +kernel

private theorem box12134_14_gram257_run : box12134_14_gram255_right.bind (run row12134Orientation.signs 17 0x3041439090a4a073708140314310a39487a3a8938193a043403143a991a4a3944310) = box12134_14_gram257_run0 :=
  box12134_14_gram257_run0_eq

def box12134_14_gram257 : Tree 12 := .close 17 0x3041439090a4a073708140314310a39487a3a8938193a043403143a991a4a3944310
private theorem box12134_14_gram257_checked : box12134_14_gram257.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram255_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram257_run (by decide +kernel)

def box12134_14_gram255 : Tree 12 := .split 8 0x403143104031431040314310403143a9 9 10 (139646402826356) box12134_14_gram256 box12134_14_gram257
private theorem box12134_14_gram255_checked : box12134_14_gram255.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram254_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram255_run box12134_14_gram255_left_eq box12134_14_gram255_right_eq box12134_14_gram256_checked box12134_14_gram257_checked

private theorem box12134_14_gram258_run : box12134_14_gram254_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram254_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram254_right

private def box12134_14_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram254_right 0 0 3 10 (-51347244694185) false).map Grid.toRows)
private def box12134_14_gram258_left : Option (Grid 12) := box12134_14_gram258_leftRows.map Grid.ofRows
private theorem box12134_14_gram258_left_eq : splitChild? row12134Orientation.signs box12134_14_gram254_right 0 0 3 10 (-51347244694185) false = box12134_14_gram258_left := by decide +kernel

private def box12134_14_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram254_right 0 0 3 10 (-51347244694185) true).map Grid.toRows)
private def box12134_14_gram258_right : Option (Grid 12) := box12134_14_gram258_rightRows.map Grid.ofRows
private theorem box12134_14_gram258_right_eq : splitChild? row12134Orientation.signs box12134_14_gram254_right 0 0 3 10 (-51347244694185) true = box12134_14_gram258_right := by decide +kernel

private def box12134_14_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram258_left.bind (run row12134Orientation.signs 10 0xa093a07370819031819391838173b3a787a3a893))).map Grid.toRows)
private def box12134_14_gram259_run0 : Option (Grid 12) := box12134_14_gram259_run0Rows.map Grid.ofRows
private theorem box12134_14_gram259_run0_eq : (box12134_14_gram258_left.bind (run row12134Orientation.signs 10 0xa093a07370819031819391838173b3a787a3a893)) = box12134_14_gram259_run0 := by decide +kernel

private theorem box12134_14_gram259_run : box12134_14_gram258_left.bind (run row12134Orientation.signs 10 0xa093a07370819031819391838173b3a787a3a893) = box12134_14_gram259_run0 :=
  box12134_14_gram259_run0_eq

private def box12134_14_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram259_run0 0 0 9 10 (139646402826356) false).map Grid.toRows)
private def box12134_14_gram259_left : Option (Grid 12) := box12134_14_gram259_leftRows.map Grid.ofRows
private theorem box12134_14_gram259_left_eq : splitChild? row12134Orientation.signs box12134_14_gram259_run0 0 0 9 10 (139646402826356) false = box12134_14_gram259_left := by decide +kernel

private def box12134_14_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram259_run0 0 0 9 10 (139646402826356) true).map Grid.toRows)
private def box12134_14_gram259_right : Option (Grid 12) := box12134_14_gram259_rightRows.map Grid.ofRows
private theorem box12134_14_gram259_right_eq : splitChild? row12134Orientation.signs box12134_14_gram259_run0 0 0 9 10 (139646402826356) true = box12134_14_gram259_right := by decide +kernel

private def box12134_14_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram259_left.bind (run row12134Orientation.signs 10 0xa430431040a990a4a094403143bab4a943a990a3))).map Grid.toRows)
private def box12134_14_gram260_run0 : Option (Grid 12) := box12134_14_gram260_run0Rows.map Grid.ofRows
private theorem box12134_14_gram260_run0_eq : (box12134_14_gram259_left.bind (run row12134Orientation.signs 10 0xa430431040a990a4a094403143bab4a943a990a3)) = box12134_14_gram260_run0 := by decide +kernel

private theorem box12134_14_gram260_run : box12134_14_gram259_left.bind (run row12134Orientation.signs 10 0xa430431040a990a4a094403143bab4a943a990a3) = box12134_14_gram260_run0 :=
  box12134_14_gram260_run0_eq

def box12134_14_gram260 : Tree 12 := .close 10 0xa430431040a990a4a094403143bab4a943a990a3
private theorem box12134_14_gram260_checked : box12134_14_gram260.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram259_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram260_run (by decide +kernel)

private def box12134_14_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram259_right.bind (run row12134Orientation.signs 10 0x319881a7a194917497839183817391a487a3a893))).map Grid.toRows)
private def box12134_14_gram261_run0 : Option (Grid 12) := box12134_14_gram261_run0Rows.map Grid.ofRows
private theorem box12134_14_gram261_run0_eq : (box12134_14_gram259_right.bind (run row12134Orientation.signs 10 0x319881a7a194917497839183817391a487a3a893)) = box12134_14_gram261_run0 := by decide +kernel

private theorem box12134_14_gram261_run : box12134_14_gram259_right.bind (run row12134Orientation.signs 10 0x319881a7a194917497839183817391a487a3a893) = box12134_14_gram261_run0 :=
  box12134_14_gram261_run0_eq

def box12134_14_gram261 : Tree 12 := .close 10 0x319881a7a194917497839183817391a487a3a893
private theorem box12134_14_gram261_checked : box12134_14_gram261.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram259_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram261_run (by decide +kernel)

def box12134_14_gram259 : Tree 12 := .split 10 0xa093a07370819031819391838173b3a787a3a893 9 10 (139646402826356) box12134_14_gram260 box12134_14_gram261
private theorem box12134_14_gram259_checked : box12134_14_gram259.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram258_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram259_run box12134_14_gram259_left_eq box12134_14_gram259_right_eq box12134_14_gram260_checked box12134_14_gram261_checked

private def box12134_14_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram258_right.bind (run row12134Orientation.signs 1 0xa073))).map Grid.toRows)
private def box12134_14_gram262_run0 : Option (Grid 12) := box12134_14_gram262_run0Rows.map Grid.ofRows
private theorem box12134_14_gram262_run0_eq : (box12134_14_gram258_right.bind (run row12134Orientation.signs 1 0xa073)) = box12134_14_gram262_run0 := by decide +kernel

private theorem box12134_14_gram262_run : box12134_14_gram258_right.bind (run row12134Orientation.signs 1 0xa073) = box12134_14_gram262_run0 :=
  box12134_14_gram262_run0_eq

private def box12134_14_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram262_run0 0 0 9 10 (139646402826356) false).map Grid.toRows)
private def box12134_14_gram262_left : Option (Grid 12) := box12134_14_gram262_leftRows.map Grid.ofRows
private theorem box12134_14_gram262_left_eq : splitChild? row12134Orientation.signs box12134_14_gram262_run0 0 0 9 10 (139646402826356) false = box12134_14_gram262_left := by decide +kernel

private def box12134_14_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram262_run0 0 0 9 10 (139646402826356) true).map Grid.toRows)
private def box12134_14_gram262_right : Option (Grid 12) := box12134_14_gram262_rightRows.map Grid.ofRows
private theorem box12134_14_gram262_right_eq : splitChild? row12134Orientation.signs box12134_14_gram262_run0 0 0 9 10 (139646402826356) true = box12134_14_gram262_right := by decide +kernel

private def box12134_14_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram262_left.bind (run row12134Orientation.signs 2 0x304143a9))).map Grid.toRows)
private def box12134_14_gram263_run0 : Option (Grid 12) := box12134_14_gram263_run0Rows.map Grid.ofRows
private theorem box12134_14_gram263_run0_eq : (box12134_14_gram262_left.bind (run row12134Orientation.signs 2 0x304143a9)) = box12134_14_gram263_run0 := by decide +kernel

private theorem box12134_14_gram263_run : box12134_14_gram262_left.bind (run row12134Orientation.signs 2 0x304143a9) = box12134_14_gram263_run0 :=
  box12134_14_gram263_run0_eq

def box12134_14_gram263 : Tree 12 := .close 2 0x304143a9
private theorem box12134_14_gram263_checked : box12134_14_gram263.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram262_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram263_run (by decide +kernel)

private def box12134_14_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram262_right.bind (run row12134Orientation.signs 9 0xa320a09440314310a0939041403143a990a3))).map Grid.toRows)
private def box12134_14_gram264_run0 : Option (Grid 12) := box12134_14_gram264_run0Rows.map Grid.ofRows
private theorem box12134_14_gram264_run0_eq : (box12134_14_gram262_right.bind (run row12134Orientation.signs 9 0xa320a09440314310a0939041403143a990a3)) = box12134_14_gram264_run0 := by decide +kernel

private theorem box12134_14_gram264_run : box12134_14_gram262_right.bind (run row12134Orientation.signs 9 0xa320a09440314310a0939041403143a990a3) = box12134_14_gram264_run0 :=
  box12134_14_gram264_run0_eq

def box12134_14_gram264 : Tree 12 := .close 9 0xa320a09440314310a0939041403143a990a3
private theorem box12134_14_gram264_checked : box12134_14_gram264.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram262_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram264_run (by decide +kernel)

def box12134_14_gram262 : Tree 12 := .split 1 0xa073 9 10 (139646402826356) box12134_14_gram263 box12134_14_gram264
private theorem box12134_14_gram262_checked : box12134_14_gram262.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram258_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram262_run box12134_14_gram262_left_eq box12134_14_gram262_right_eq box12134_14_gram263_checked box12134_14_gram264_checked

def box12134_14_gram258 : Tree 12 := .split 0 0x0 3 10 (-51347244694185) box12134_14_gram259 box12134_14_gram262
private theorem box12134_14_gram258_checked : box12134_14_gram258.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram254_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram258_run box12134_14_gram258_left_eq box12134_14_gram258_right_eq box12134_14_gram259_checked box12134_14_gram262_checked

def box12134_14_gram254 : Tree 12 := .split 1 0xb4a9 3 9 (141622774436082) box12134_14_gram255 box12134_14_gram258
private theorem box12134_14_gram254_checked : box12134_14_gram254.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram253_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram254_run box12134_14_gram254_left_eq box12134_14_gram254_right_eq box12134_14_gram255_checked box12134_14_gram258_checked

private def box12134_14_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram253_right.bind (run row12134Orientation.signs 29 0xa095958090a440314310a09890a440314310a093439140819031a0859174819397ba97a5a895b765917475a397ba95ba84a953a997a591a4a194))).map Grid.toRows)
private def box12134_14_gram265_run0 : Option (Grid 12) := box12134_14_gram265_run0Rows.map Grid.ofRows
private theorem box12134_14_gram265_run0_eq : (box12134_14_gram253_right.bind (run row12134Orientation.signs 29 0xa095958090a440314310a09890a440314310a093439140819031a0859174819397ba97a5a895b765917475a397ba95ba84a953a997a591a4a194)) = box12134_14_gram265_run0 := by decide +kernel

private theorem box12134_14_gram265_run : box12134_14_gram253_right.bind (run row12134Orientation.signs 29 0xa095958090a440314310a09890a440314310a093439140819031a0859174819397ba97a5a895b765917475a397ba95ba84a953a997a591a4a194) = box12134_14_gram265_run0 :=
  box12134_14_gram265_run0_eq

def box12134_14_gram265 : Tree 12 := .close 29 0xa095958090a440314310a09890a440314310a093439140819031a0859174819397ba97a5a895b765917475a397ba95ba84a953a997a591a4a194
private theorem box12134_14_gram265_checked : box12134_14_gram265.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram253_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram265_run (by decide +kernel)

def box12134_14_gram253 : Tree 12 := .split 1 0xa983 9 10 (160238913652105) box12134_14_gram254 box12134_14_gram265
private theorem box12134_14_gram253_checked : box12134_14_gram253.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram245_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram253_run box12134_14_gram253_left_eq box12134_14_gram253_right_eq box12134_14_gram254_checked box12134_14_gram265_checked

def box12134_14_gram245 : Tree 12 := .split 1 0xb398 3 10 (-73916127129659) box12134_14_gram246 box12134_14_gram253
private theorem box12134_14_gram245_checked : box12134_14_gram245.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram244_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram245_run box12134_14_gram245_left_eq box12134_14_gram245_right_eq box12134_14_gram246_checked box12134_14_gram253_checked

private def box12134_14_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram244_right.bind (run row12134Orientation.signs 1 0x9183))).map Grid.toRows)
private def box12134_14_gram266_run0 : Option (Grid 12) := box12134_14_gram266_run0Rows.map Grid.ofRows
private theorem box12134_14_gram266_run0_eq : (box12134_14_gram244_right.bind (run row12134Orientation.signs 1 0x9183)) = box12134_14_gram266_run0 := by decide +kernel

private theorem box12134_14_gram266_run : box12134_14_gram244_right.bind (run row12134Orientation.signs 1 0x9183) = box12134_14_gram266_run0 :=
  box12134_14_gram266_run0_eq

private def box12134_14_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram266_run0 0 0 3 10 (-73916127129659) false).map Grid.toRows)
private def box12134_14_gram266_left : Option (Grid 12) := box12134_14_gram266_leftRows.map Grid.ofRows
private theorem box12134_14_gram266_left_eq : splitChild? row12134Orientation.signs box12134_14_gram266_run0 0 0 3 10 (-73916127129659) false = box12134_14_gram266_left := by decide +kernel

private def box12134_14_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram266_run0 0 0 3 10 (-73916127129659) true).map Grid.toRows)
private def box12134_14_gram266_right : Option (Grid 12) := box12134_14_gram266_rightRows.map Grid.ofRows
private theorem box12134_14_gram266_right_eq : splitChild? row12134Orientation.signs box12134_14_gram266_run0 0 0 3 10 (-73916127129659) true = box12134_14_gram266_right := by decide +kernel

private def box12134_14_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram266_left.bind (run row12134Orientation.signs 5 0x81939031b3a7a19491a3))).map Grid.toRows)
private def box12134_14_gram267_run0 : Option (Grid 12) := box12134_14_gram267_run0Rows.map Grid.ofRows
private theorem box12134_14_gram267_run0_eq : (box12134_14_gram266_left.bind (run row12134Orientation.signs 5 0x81939031b3a7a19491a3)) = box12134_14_gram267_run0 := by decide +kernel

private theorem box12134_14_gram267_run : box12134_14_gram266_left.bind (run row12134Orientation.signs 5 0x81939031b3a7a19491a3) = box12134_14_gram267_run0 :=
  box12134_14_gram267_run0_eq

private def box12134_14_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram267_run0 0 0 9 10 (149908765931843) false).map Grid.toRows)
private def box12134_14_gram267_left : Option (Grid 12) := box12134_14_gram267_leftRows.map Grid.ofRows
private theorem box12134_14_gram267_left_eq : splitChild? row12134Orientation.signs box12134_14_gram267_run0 0 0 9 10 (149908765931843) false = box12134_14_gram267_left := by decide +kernel

private def box12134_14_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram267_run0 0 0 9 10 (149908765931843) true).map Grid.toRows)
private def box12134_14_gram267_right : Option (Grid 12) := box12134_14_gram267_rightRows.map Grid.ofRows
private theorem box12134_14_gram267_right_eq : splitChild? row12134Orientation.signs box12134_14_gram267_run0 0 0 9 10 (149908765931843) true = box12134_14_gram267_right := by decide +kernel

private def box12134_14_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram267_left.bind (run row12134Orientation.signs 8 0x43baa073b3a17081b19487a3b4a9a894))).map Grid.toRows)
private def box12134_14_gram268_run0 : Option (Grid 12) := box12134_14_gram268_run0Rows.map Grid.ofRows
private theorem box12134_14_gram268_run0_eq : (box12134_14_gram267_left.bind (run row12134Orientation.signs 8 0x43baa073b3a17081b19487a3b4a9a894)) = box12134_14_gram268_run0 := by decide +kernel

private theorem box12134_14_gram268_run : box12134_14_gram267_left.bind (run row12134Orientation.signs 8 0x43baa073b3a17081b19487a3b4a9a894) = box12134_14_gram268_run0 :=
  box12134_14_gram268_run0_eq

private def box12134_14_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram268_run0 0 0 3 9 (186760539307031) false).map Grid.toRows)
private def box12134_14_gram268_left : Option (Grid 12) := box12134_14_gram268_leftRows.map Grid.ofRows
private theorem box12134_14_gram268_left_eq : splitChild? row12134Orientation.signs box12134_14_gram268_run0 0 0 3 9 (186760539307031) false = box12134_14_gram268_left := by decide +kernel

private def box12134_14_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram268_run0 0 0 3 9 (186760539307031) true).map Grid.toRows)
private def box12134_14_gram268_right : Option (Grid 12) := box12134_14_gram268_rightRows.map Grid.ofRows
private theorem box12134_14_gram268_right_eq : splitChild? row12134Orientation.signs box12134_14_gram268_run0 0 0 3 9 (186760539307031) true = box12134_14_gram268_right := by decide +kernel

private def box12134_14_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram268_left.bind (run row12134Orientation.signs 27 0x817387a1a871874181a0a8908490a130a810a194a09487a390a391838173a073708140818731a89087a390a3a89384938193a0939031))).map Grid.toRows)
private def box12134_14_gram269_run0 : Option (Grid 12) := box12134_14_gram269_run0Rows.map Grid.ofRows
private theorem box12134_14_gram269_run0_eq : (box12134_14_gram268_left.bind (run row12134Orientation.signs 27 0x817387a1a871874181a0a8908490a130a810a194a09487a390a391838173a073708140818731a89087a390a3a89384938193a0939031)) = box12134_14_gram269_run0 := by decide +kernel

private theorem box12134_14_gram269_run : box12134_14_gram268_left.bind (run row12134Orientation.signs 27 0x817387a1a871874181a0a8908490a130a810a194a09487a390a391838173a073708140818731a89087a390a3a89384938193a0939031) = box12134_14_gram269_run0 :=
  box12134_14_gram269_run0_eq

def box12134_14_gram269 : Tree 12 := .close 27 0x817387a1a871874181a0a8908490a130a810a194a09487a390a391838173a073708140818731a89087a390a3a89384938193a0939031
private theorem box12134_14_gram269_checked : box12134_14_gram269.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram268_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram269_run (by decide +kernel)

private def box12134_14_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram268_right.bind (run row12134Orientation.signs 6 0x30a1a081a19491a38193a093))).map Grid.toRows)
private def box12134_14_gram270_run0 : Option (Grid 12) := box12134_14_gram270_run0Rows.map Grid.ofRows
private theorem box12134_14_gram270_run0_eq : (box12134_14_gram268_right.bind (run row12134Orientation.signs 6 0x30a1a081a19491a38193a093)) = box12134_14_gram270_run0 := by decide +kernel

private theorem box12134_14_gram270_run : box12134_14_gram268_right.bind (run row12134Orientation.signs 6 0x30a1a081a19491a38193a093) = box12134_14_gram270_run0 :=
  box12134_14_gram270_run0_eq

def box12134_14_gram270 : Tree 12 := .close 6 0x30a1a081a19491a38193a093
private theorem box12134_14_gram270_checked : box12134_14_gram270.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram268_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram270_run (by decide +kernel)

def box12134_14_gram268 : Tree 12 := .split 8 0x43baa073b3a17081b19487a3b4a9a894 3 9 (186760539307031) box12134_14_gram269 box12134_14_gram270
private theorem box12134_14_gram268_checked : box12134_14_gram268.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram267_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram268_run box12134_14_gram268_left_eq box12134_14_gram268_right_eq box12134_14_gram269_checked box12134_14_gram270_checked

private def box12134_14_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram267_right.bind (run row12134Orientation.signs 2 0x53a95398))).map Grid.toRows)
private def box12134_14_gram271_run0 : Option (Grid 12) := box12134_14_gram271_run0Rows.map Grid.ofRows
private theorem box12134_14_gram271_run0_eq : (box12134_14_gram267_right.bind (run row12134Orientation.signs 2 0x53a95398)) = box12134_14_gram271_run0 := by decide +kernel

private theorem box12134_14_gram271_run : box12134_14_gram267_right.bind (run row12134Orientation.signs 2 0x53a95398) = box12134_14_gram271_run0 :=
  box12134_14_gram271_run0_eq

def box12134_14_gram271 : Tree 12 := .close 2 0x53a95398
private theorem box12134_14_gram271_checked : box12134_14_gram271.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram267_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram271_run (by decide +kernel)

def box12134_14_gram267 : Tree 12 := .split 5 0x81939031b3a7a19491a3 9 10 (149908765931843) box12134_14_gram268 box12134_14_gram271
private theorem box12134_14_gram267_checked : box12134_14_gram267.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram266_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram267_run box12134_14_gram267_left_eq box12134_14_gram267_right_eq box12134_14_gram268_checked box12134_14_gram271_checked

private def box12134_14_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram266_right.bind (run row12134Orientation.signs 3 0x978387a3a983))).map Grid.toRows)
private def box12134_14_gram272_run0 : Option (Grid 12) := box12134_14_gram272_run0Rows.map Grid.ofRows
private theorem box12134_14_gram272_run0_eq : (box12134_14_gram266_right.bind (run row12134Orientation.signs 3 0x978387a3a983)) = box12134_14_gram272_run0 := by decide +kernel

private theorem box12134_14_gram272_run : box12134_14_gram266_right.bind (run row12134Orientation.signs 3 0x978387a3a983) = box12134_14_gram272_run0 :=
  box12134_14_gram272_run0_eq

private def box12134_14_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram272_run0 0 0 9 10 (154228814381513) false).map Grid.toRows)
private def box12134_14_gram272_left : Option (Grid 12) := box12134_14_gram272_leftRows.map Grid.ofRows
private theorem box12134_14_gram272_left_eq : splitChild? row12134Orientation.signs box12134_14_gram272_run0 0 0 9 10 (154228814381513) false = box12134_14_gram272_left := by decide +kernel

private def box12134_14_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram272_run0 0 0 9 10 (154228814381513) true).map Grid.toRows)
private def box12134_14_gram272_right : Option (Grid 12) := box12134_14_gram272_rightRows.map Grid.ofRows
private theorem box12134_14_gram272_right_eq : splitChild? row12134Orientation.signs box12134_14_gram272_run0 0 0 9 10 (154228814381513) true = box12134_14_gram272_right := by decide +kernel

private theorem box12134_14_gram273_run : box12134_14_gram272_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram272_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram272_left

private def box12134_14_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram272_left 0 0 3 9 (186760539307031) false).map Grid.toRows)
private def box12134_14_gram273_left : Option (Grid 12) := box12134_14_gram273_leftRows.map Grid.ofRows
private theorem box12134_14_gram273_left_eq : splitChild? row12134Orientation.signs box12134_14_gram272_left 0 0 3 9 (186760539307031) false = box12134_14_gram273_left := by decide +kernel

private def box12134_14_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram272_left 0 0 3 9 (186760539307031) true).map Grid.toRows)
private def box12134_14_gram273_right : Option (Grid 12) := box12134_14_gram273_rightRows.map Grid.ofRows
private theorem box12134_14_gram273_right_eq : splitChild? row12134Orientation.signs box12134_14_gram272_left 0 0 3 9 (186760539307031) true = box12134_14_gram273_right := by decide +kernel

private def box12134_14_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram273_left.bind (run row12134Orientation.signs 4 0x9031a19481939183))).map Grid.toRows)
private def box12134_14_gram274_run0 : Option (Grid 12) := box12134_14_gram274_run0Rows.map Grid.ofRows
private theorem box12134_14_gram274_run0_eq : (box12134_14_gram273_left.bind (run row12134Orientation.signs 4 0x9031a19481939183)) = box12134_14_gram274_run0 := by decide +kernel

private theorem box12134_14_gram274_run : box12134_14_gram273_left.bind (run row12134Orientation.signs 4 0x9031a19481939183) = box12134_14_gram274_run0 :=
  box12134_14_gram274_run0_eq

private def box12134_14_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram274_run0 0 0 3 10 (-51347244694185) false).map Grid.toRows)
private def box12134_14_gram274_left : Option (Grid 12) := box12134_14_gram274_leftRows.map Grid.ofRows
private theorem box12134_14_gram274_left_eq : splitChild? row12134Orientation.signs box12134_14_gram274_run0 0 0 3 10 (-51347244694185) false = box12134_14_gram274_left := by decide +kernel

private def box12134_14_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram274_run0 0 0 3 10 (-51347244694185) true).map Grid.toRows)
private def box12134_14_gram274_right : Option (Grid 12) := box12134_14_gram274_rightRows.map Grid.ofRows
private theorem box12134_14_gram274_right_eq : splitChild? row12134Orientation.signs box12134_14_gram274_run0 0 0 3 10 (-51347244694185) true = box12134_14_gram274_right := by decide +kernel

private def box12134_14_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram274_left.bind (run row12134Orientation.signs 5 0xa073708187a3a893a093))).map Grid.toRows)
private def box12134_14_gram275_run0 : Option (Grid 12) := box12134_14_gram275_run0Rows.map Grid.ofRows
private theorem box12134_14_gram275_run0_eq : (box12134_14_gram274_left.bind (run row12134Orientation.signs 5 0xa073708187a3a893a093)) = box12134_14_gram275_run0 := by decide +kernel

private theorem box12134_14_gram275_run : box12134_14_gram274_left.bind (run row12134Orientation.signs 5 0xa073708187a3a893a093) = box12134_14_gram275_run0 :=
  box12134_14_gram275_run0_eq

private def box12134_14_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram275_run0 0 0 9 10 (136641353191060) false).map Grid.toRows)
private def box12134_14_gram275_left : Option (Grid 12) := box12134_14_gram275_leftRows.map Grid.ofRows
private theorem box12134_14_gram275_left_eq : splitChild? row12134Orientation.signs box12134_14_gram275_run0 0 0 9 10 (136641353191060) false = box12134_14_gram275_left := by decide +kernel

private def box12134_14_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram275_run0 0 0 9 10 (136641353191060) true).map Grid.toRows)
private def box12134_14_gram275_right : Option (Grid 12) := box12134_14_gram275_rightRows.map Grid.ofRows
private theorem box12134_14_gram275_right_eq : splitChild? row12134Orientation.signs box12134_14_gram275_run0 0 0 9 10 (136641353191060) true = box12134_14_gram275_right := by decide +kernel

private def box12134_14_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram275_left.bind (run row12134Orientation.signs 18 0x81a0a8908190a91091a490a4a19491a380a340a1a031a130a0944081403184a943a990a3))).map Grid.toRows)
private def box12134_14_gram276_run0 : Option (Grid 12) := box12134_14_gram276_run0Rows.map Grid.ofRows
private theorem box12134_14_gram276_run0_eq : (box12134_14_gram275_left.bind (run row12134Orientation.signs 18 0x81a0a8908190a91091a490a4a19491a380a340a1a031a130a0944081403184a943a990a3)) = box12134_14_gram276_run0 := by decide +kernel

private theorem box12134_14_gram276_run : box12134_14_gram275_left.bind (run row12134Orientation.signs 18 0x81a0a8908190a91091a490a4a19491a380a340a1a031a130a0944081403184a943a990a3) = box12134_14_gram276_run0 :=
  box12134_14_gram276_run0_eq

def box12134_14_gram276 : Tree 12 := .close 18 0x81a0a8908190a91091a490a4a19491a380a340a1a031a130a0944081403184a943a990a3
private theorem box12134_14_gram276_checked : box12134_14_gram276.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram275_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram276_run (by decide +kernel)

private def box12134_14_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram275_right.bind (run row12134Orientation.signs 5 0xa081a031a19491a3a893))).map Grid.toRows)
private def box12134_14_gram277_run0 : Option (Grid 12) := box12134_14_gram277_run0Rows.map Grid.ofRows
private theorem box12134_14_gram277_run0_eq : (box12134_14_gram275_right.bind (run row12134Orientation.signs 5 0xa081a031a19491a3a893)) = box12134_14_gram277_run0 := by decide +kernel

private theorem box12134_14_gram277_run : box12134_14_gram275_right.bind (run row12134Orientation.signs 5 0xa081a031a19491a3a893) = box12134_14_gram277_run0 :=
  box12134_14_gram277_run0_eq

def box12134_14_gram277 : Tree 12 := .close 5 0xa081a031a19491a3a893
private theorem box12134_14_gram277_checked : box12134_14_gram277.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram275_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram277_run (by decide +kernel)

def box12134_14_gram275 : Tree 12 := .split 5 0xa073708187a3a893a093 9 10 (136641353191060) box12134_14_gram276 box12134_14_gram277
private theorem box12134_14_gram275_checked : box12134_14_gram275.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram274_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram275_run box12134_14_gram275_left_eq box12134_14_gram275_right_eq box12134_14_gram276_checked box12134_14_gram277_checked

private def box12134_14_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram274_right.bind (run row12134Orientation.signs 7 0x40314391903191749783708187a3))).map Grid.toRows)
private def box12134_14_gram278_run0 : Option (Grid 12) := box12134_14_gram278_run0Rows.map Grid.ofRows
private theorem box12134_14_gram278_run0_eq : (box12134_14_gram274_right.bind (run row12134Orientation.signs 7 0x40314391903191749783708187a3)) = box12134_14_gram278_run0 := by decide +kernel

private theorem box12134_14_gram278_run : box12134_14_gram274_right.bind (run row12134Orientation.signs 7 0x40314391903191749783708187a3) = box12134_14_gram278_run0 :=
  box12134_14_gram278_run0_eq

private def box12134_14_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram278_run0 0 0 9 10 (136641353191060) false).map Grid.toRows)
private def box12134_14_gram278_left : Option (Grid 12) := box12134_14_gram278_leftRows.map Grid.ofRows
private theorem box12134_14_gram278_left_eq : splitChild? row12134Orientation.signs box12134_14_gram278_run0 0 0 9 10 (136641353191060) false = box12134_14_gram278_left := by decide +kernel

private def box12134_14_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram278_run0 0 0 9 10 (136641353191060) true).map Grid.toRows)
private def box12134_14_gram278_right : Option (Grid 12) := box12134_14_gram278_rightRows.map Grid.ofRows
private theorem box12134_14_gram278_right_eq : splitChild? row12134Orientation.signs box12134_14_gram278_run0 0 0 9 10 (136641353191060) true = box12134_14_gram278_right := by decide +kernel

private def box12134_14_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram278_left.bind (run row12134Orientation.signs 2 0x408184a9))).map Grid.toRows)
private def box12134_14_gram279_run0 : Option (Grid 12) := box12134_14_gram279_run0Rows.map Grid.ofRows
private theorem box12134_14_gram279_run0_eq : (box12134_14_gram278_left.bind (run row12134Orientation.signs 2 0x408184a9)) = box12134_14_gram279_run0 := by decide +kernel

private theorem box12134_14_gram279_run : box12134_14_gram278_left.bind (run row12134Orientation.signs 2 0x408184a9) = box12134_14_gram279_run0 :=
  box12134_14_gram279_run0_eq

private def box12134_14_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram279_run0 0 0 3 10 (-40062803476448) false).map Grid.toRows)
private def box12134_14_gram279_left : Option (Grid 12) := box12134_14_gram279_leftRows.map Grid.ofRows
private theorem box12134_14_gram279_left_eq : splitChild? row12134Orientation.signs box12134_14_gram279_run0 0 0 3 10 (-40062803476448) false = box12134_14_gram279_left := by decide +kernel

private def box12134_14_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram279_run0 0 0 3 10 (-40062803476448) true).map Grid.toRows)
private def box12134_14_gram279_right : Option (Grid 12) := box12134_14_gram279_rightRows.map Grid.ofRows
private theorem box12134_14_gram279_right_eq : splitChild? row12134Orientation.signs box12134_14_gram279_run0 0 0 3 10 (-40062803476448) true = box12134_14_gram279_right := by decide +kernel

private def box12134_14_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram279_left.bind (run row12134Orientation.signs 7 0x30a1a031a130a09490a3a093a073))).map Grid.toRows)
private def box12134_14_gram280_run0 : Option (Grid 12) := box12134_14_gram280_run0Rows.map Grid.ofRows
private theorem box12134_14_gram280_run0_eq : (box12134_14_gram279_left.bind (run row12134Orientation.signs 7 0x30a1a031a130a09490a3a093a073)) = box12134_14_gram280_run0 := by decide +kernel

private theorem box12134_14_gram280_run : box12134_14_gram279_left.bind (run row12134Orientation.signs 7 0x30a1a031a130a09490a3a093a073) = box12134_14_gram280_run0 :=
  box12134_14_gram280_run0_eq

def box12134_14_gram280 : Tree 12 := .close 7 0x30a1a031a130a09490a3a093a073
private theorem box12134_14_gram280_checked : box12134_14_gram280.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram279_left = true :=
  Tree.checkToFrom_close_eq box12134_14_gram280_run (by decide +kernel)

private def box12134_14_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram279_right.bind (run row12134Orientation.signs 3 0x304143a943a7))).map Grid.toRows)
private def box12134_14_gram281_run0 : Option (Grid 12) := box12134_14_gram281_run0Rows.map Grid.ofRows
private theorem box12134_14_gram281_run0_eq : (box12134_14_gram279_right.bind (run row12134Orientation.signs 3 0x304143a943a7)) = box12134_14_gram281_run0 := by decide +kernel

private theorem box12134_14_gram281_run : box12134_14_gram279_right.bind (run row12134Orientation.signs 3 0x304143a943a7) = box12134_14_gram281_run0 :=
  box12134_14_gram281_run0_eq

def box12134_14_gram281 : Tree 12 := .close 3 0x304143a943a7
private theorem box12134_14_gram281_checked : box12134_14_gram281.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram279_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram281_run (by decide +kernel)

def box12134_14_gram279 : Tree 12 := .split 2 0x408184a9 3 10 (-40062803476448) box12134_14_gram280 box12134_14_gram281
private theorem box12134_14_gram279_checked : box12134_14_gram279.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram278_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram279_run box12134_14_gram279_left_eq box12134_14_gram279_right_eq box12134_14_gram280_checked box12134_14_gram281_checked

private def box12134_14_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram278_right.bind (run row12134Orientation.signs 5 0xa320a210a031a194a093))).map Grid.toRows)
private def box12134_14_gram282_run0 : Option (Grid 12) := box12134_14_gram282_run0Rows.map Grid.ofRows
private theorem box12134_14_gram282_run0_eq : (box12134_14_gram278_right.bind (run row12134Orientation.signs 5 0xa320a210a031a194a093)) = box12134_14_gram282_run0 := by decide +kernel

private theorem box12134_14_gram282_run : box12134_14_gram278_right.bind (run row12134Orientation.signs 5 0xa320a210a031a194a093) = box12134_14_gram282_run0 :=
  box12134_14_gram282_run0_eq

def box12134_14_gram282 : Tree 12 := .close 5 0xa320a210a031a194a093
private theorem box12134_14_gram282_checked : box12134_14_gram282.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram278_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram282_run (by decide +kernel)

def box12134_14_gram278 : Tree 12 := .split 7 0x40314391903191749783708187a3 9 10 (136641353191060) box12134_14_gram279 box12134_14_gram282
private theorem box12134_14_gram278_checked : box12134_14_gram278.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram274_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram278_run box12134_14_gram278_left_eq box12134_14_gram278_right_eq box12134_14_gram279_checked box12134_14_gram282_checked

def box12134_14_gram274 : Tree 12 := .split 4 0x9031a19481939183 3 10 (-51347244694185) box12134_14_gram275 box12134_14_gram278
private theorem box12134_14_gram274_checked : box12134_14_gram274.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram273_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram274_run box12134_14_gram274_left_eq box12134_14_gram274_right_eq box12134_14_gram275_checked box12134_14_gram278_checked

private def box12134_14_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram273_right.bind (run row12134Orientation.signs 21 0x32a1324142a021a04390a210421090a540a1a031a094a0414031439884a143a19031a194819391839083))).map Grid.toRows)
private def box12134_14_gram283_run0 : Option (Grid 12) := box12134_14_gram283_run0Rows.map Grid.ofRows
private theorem box12134_14_gram283_run0_eq : (box12134_14_gram273_right.bind (run row12134Orientation.signs 21 0x32a1324142a021a04390a210421090a540a1a031a094a0414031439884a143a19031a194819391839083)) = box12134_14_gram283_run0 := by decide +kernel

private theorem box12134_14_gram283_run : box12134_14_gram273_right.bind (run row12134Orientation.signs 21 0x32a1324142a021a04390a210421090a540a1a031a094a0414031439884a143a19031a194819391839083) = box12134_14_gram283_run0 :=
  box12134_14_gram283_run0_eq

def box12134_14_gram283 : Tree 12 := .close 21 0x32a1324142a021a04390a210421090a540a1a031a094a0414031439884a143a19031a194819391839083
private theorem box12134_14_gram283_checked : box12134_14_gram283.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram273_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram283_run (by decide +kernel)

def box12134_14_gram273 : Tree 12 := .split 0 0x0 3 9 (186760539307031) box12134_14_gram274 box12134_14_gram283
private theorem box12134_14_gram273_checked : box12134_14_gram273.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram272_left = true :=
  Tree.checkToFrom_split_eq box12134_14_gram273_run box12134_14_gram273_left_eq box12134_14_gram273_right_eq box12134_14_gram274_checked box12134_14_gram283_checked

private def box12134_14_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram272_right.bind (run row12134Orientation.signs 26 0x21977295917492a3978397a287a19271a2312130321075a9219797a5a8957295a1948193973195ba75a997a495a491a4a19492a3))).map Grid.toRows)
private def box12134_14_gram284_run0 : Option (Grid 12) := box12134_14_gram284_run0Rows.map Grid.ofRows
private theorem box12134_14_gram284_run0_eq : (box12134_14_gram272_right.bind (run row12134Orientation.signs 26 0x21977295917492a3978397a287a19271a2312130321075a9219797a5a8957295a1948193973195ba75a997a495a491a4a19492a3)) = box12134_14_gram284_run0 := by decide +kernel

private theorem box12134_14_gram284_run : box12134_14_gram272_right.bind (run row12134Orientation.signs 26 0x21977295917492a3978397a287a19271a2312130321075a9219797a5a8957295a1948193973195ba75a997a495a491a4a19492a3) = box12134_14_gram284_run0 :=
  box12134_14_gram284_run0_eq

def box12134_14_gram284 : Tree 12 := .close 26 0x21977295917492a3978397a287a19271a2312130321075a9219797a5a8957295a1948193973195ba75a997a495a491a4a19492a3
private theorem box12134_14_gram284_checked : box12134_14_gram284.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram272_right = true :=
  Tree.checkToFrom_close_eq box12134_14_gram284_run (by decide +kernel)

def box12134_14_gram272 : Tree 12 := .split 3 0x978387a3a983 9 10 (154228814381513) box12134_14_gram273 box12134_14_gram284
private theorem box12134_14_gram272_checked : box12134_14_gram272.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram266_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram272_run box12134_14_gram272_left_eq box12134_14_gram272_right_eq box12134_14_gram273_checked box12134_14_gram284_checked

def box12134_14_gram266 : Tree 12 := .split 1 0x9183 3 10 (-73916127129659) box12134_14_gram267 box12134_14_gram272
private theorem box12134_14_gram266_checked : box12134_14_gram266.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram244_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram266_run box12134_14_gram266_left_eq box12134_14_gram266_right_eq box12134_14_gram267_checked box12134_14_gram272_checked

def box12134_14_gram244 : Tree 12 := .split 3 0xb89595ba91a4 3 9 (164191656871557) box12134_14_gram245 box12134_14_gram266
theorem box12134_14_gram244_checked : box12134_14_gram244.checkToFrom row12134Orientation.signs (fun _ => false) box12134_14_gram152_right = true :=
  Tree.checkToFrom_split_eq box12134_14_gram244_run box12134_14_gram244_left_eq box12134_14_gram244_right_eq box12134_14_gram245_checked box12134_14_gram266_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
