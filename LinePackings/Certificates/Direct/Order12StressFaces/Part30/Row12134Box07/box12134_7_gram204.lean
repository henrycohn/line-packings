module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box07.Bounds

/-! # Gram checks for row 12134 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_7_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram138_right.bind (run row12134Orientation.signs 2 0x91a4a894))).map Grid.toRows)
private def box12134_7_gram204_run0 : Option (Grid 12) := box12134_7_gram204_run0Rows.map Grid.ofRows
private theorem box12134_7_gram204_run0_eq : (box12134_7_gram138_right.bind (run row12134Orientation.signs 2 0x91a4a894)) = box12134_7_gram204_run0 := by decide +kernel

private theorem box12134_7_gram204_run : box12134_7_gram138_right.bind (run row12134Orientation.signs 2 0x91a4a894) = box12134_7_gram204_run0 :=
  box12134_7_gram204_run0_eq

private def box12134_7_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram204_run0 0 0 3 9 (160344178163677) false).map Grid.toRows)
private def box12134_7_gram204_left : Option (Grid 12) := box12134_7_gram204_leftRows.map Grid.ofRows
private theorem box12134_7_gram204_left_eq : splitChild? row12134Orientation.signs box12134_7_gram204_run0 0 0 3 9 (160344178163677) false = box12134_7_gram204_left := by decide +kernel

private def box12134_7_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram204_run0 0 0 3 9 (160344178163677) true).map Grid.toRows)
private def box12134_7_gram204_right : Option (Grid 12) := box12134_7_gram204_rightRows.map Grid.ofRows
private theorem box12134_7_gram204_right_eq : splitChild? row12134Orientation.signs box12134_7_gram204_run0 0 0 3 9 (160344178163677) true = box12134_7_gram204_right := by decide +kernel

private def box12134_7_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram204_left.bind (run row12134Orientation.signs 1 0xb398))).map Grid.toRows)
private def box12134_7_gram205_run0 : Option (Grid 12) := box12134_7_gram205_run0Rows.map Grid.ofRows
private theorem box12134_7_gram205_run0_eq : (box12134_7_gram204_left.bind (run row12134Orientation.signs 1 0xb398)) = box12134_7_gram205_run0 := by decide +kernel

private theorem box12134_7_gram205_run : box12134_7_gram204_left.bind (run row12134Orientation.signs 1 0xb398) = box12134_7_gram205_run0 :=
  box12134_7_gram205_run0_eq

private def box12134_7_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram205_run0 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box12134_7_gram205_left : Option (Grid 12) := box12134_7_gram205_leftRows.map Grid.ofRows
private theorem box12134_7_gram205_left_eq : splitChild? row12134Orientation.signs box12134_7_gram205_run0 0 0 3 10 (-67545793703079) false = box12134_7_gram205_left := by decide +kernel

private def box12134_7_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram205_run0 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box12134_7_gram205_right : Option (Grid 12) := box12134_7_gram205_rightRows.map Grid.ofRows
private theorem box12134_7_gram205_right_eq : splitChild? row12134Orientation.signs box12134_7_gram205_run0 0 0 3 10 (-67545793703079) true = box12134_7_gram205_right := by decide +kernel

private def box12134_7_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram205_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_7_gram206_run0 : Option (Grid 12) := box12134_7_gram206_run0Rows.map Grid.ofRows
private theorem box12134_7_gram206_run0_eq : (box12134_7_gram205_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_7_gram206_run0 := by decide +kernel

private theorem box12134_7_gram206_run : box12134_7_gram205_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_7_gram206_run0 :=
  box12134_7_gram206_run0_eq

private def box12134_7_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram206_run0 0 0 9 10 (160344178163677) false).map Grid.toRows)
private def box12134_7_gram206_left : Option (Grid 12) := box12134_7_gram206_leftRows.map Grid.ofRows
private theorem box12134_7_gram206_left_eq : splitChild? row12134Orientation.signs box12134_7_gram206_run0 0 0 9 10 (160344178163677) false = box12134_7_gram206_left := by decide +kernel

private def box12134_7_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram206_run0 0 0 9 10 (160344178163677) true).map Grid.toRows)
private def box12134_7_gram206_right : Option (Grid 12) := box12134_7_gram206_rightRows.map Grid.ofRows
private theorem box12134_7_gram206_right_eq : splitChild? row12134Orientation.signs box12134_7_gram206_run0 0 0 9 10 (160344178163677) true = box12134_7_gram206_right := by decide +kernel

private def box12134_7_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram206_left.bind (run row12134Orientation.signs 2 0x43bab4a9))).map Grid.toRows)
private def box12134_7_gram207_run0 : Option (Grid 12) := box12134_7_gram207_run0Rows.map Grid.ofRows
private theorem box12134_7_gram207_run0_eq : (box12134_7_gram206_left.bind (run row12134Orientation.signs 2 0x43bab4a9)) = box12134_7_gram207_run0 := by decide +kernel

private theorem box12134_7_gram207_run : box12134_7_gram206_left.bind (run row12134Orientation.signs 2 0x43bab4a9) = box12134_7_gram207_run0 :=
  box12134_7_gram207_run0_eq

private def box12134_7_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram207_run0 0 0 3 9 (137144582048527) false).map Grid.toRows)
private def box12134_7_gram207_left : Option (Grid 12) := box12134_7_gram207_leftRows.map Grid.ofRows
private theorem box12134_7_gram207_left_eq : splitChild? row12134Orientation.signs box12134_7_gram207_run0 0 0 3 9 (137144582048527) false = box12134_7_gram207_left := by decide +kernel

private def box12134_7_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram207_run0 0 0 3 9 (137144582048527) true).map Grid.toRows)
private def box12134_7_gram207_right : Option (Grid 12) := box12134_7_gram207_rightRows.map Grid.ofRows
private theorem box12134_7_gram207_right_eq : splitChild? row12134Orientation.signs box12134_7_gram207_run0 0 0 3 9 (137144582048527) true = box12134_7_gram207_right := by decide +kernel

private def box12134_7_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram207_left.bind (run row12134Orientation.signs 5 0x817387a3a89381939031))).map Grid.toRows)
private def box12134_7_gram208_run0 : Option (Grid 12) := box12134_7_gram208_run0Rows.map Grid.ofRows
private theorem box12134_7_gram208_run0_eq : (box12134_7_gram207_left.bind (run row12134Orientation.signs 5 0x817387a3a89381939031)) = box12134_7_gram208_run0 := by decide +kernel

private theorem box12134_7_gram208_run : box12134_7_gram207_left.bind (run row12134Orientation.signs 5 0x817387a3a89381939031) = box12134_7_gram208_run0 :=
  box12134_7_gram208_run0_eq

private def box12134_7_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram208_run0 0 0 3 10 (-90745389818229) false).map Grid.toRows)
private def box12134_7_gram208_left : Option (Grid 12) := box12134_7_gram208_leftRows.map Grid.ofRows
private theorem box12134_7_gram208_left_eq : splitChild? row12134Orientation.signs box12134_7_gram208_run0 0 0 3 10 (-90745389818229) false = box12134_7_gram208_left := by decide +kernel

private def box12134_7_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram208_run0 0 0 3 10 (-90745389818229) true).map Grid.toRows)
private def box12134_7_gram208_right : Option (Grid 12) := box12134_7_gram208_rightRows.map Grid.ofRows
private theorem box12134_7_gram208_right_eq : splitChild? row12134Orientation.signs box12134_7_gram208_run0 0 0 3 10 (-90745389818229) true = box12134_7_gram208_right := by decide +kernel

private def box12134_7_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram208_left.bind (run row12134Orientation.signs 11 0xa83181a0a810a19491838173a073708187a3a893a093))).map Grid.toRows)
private def box12134_7_gram209_run0 : Option (Grid 12) := box12134_7_gram209_run0Rows.map Grid.ofRows
private theorem box12134_7_gram209_run0_eq : (box12134_7_gram208_left.bind (run row12134Orientation.signs 11 0xa83181a0a810a19491838173a073708187a3a893a093)) = box12134_7_gram209_run0 := by decide +kernel

private theorem box12134_7_gram209_run : box12134_7_gram208_left.bind (run row12134Orientation.signs 11 0xa83181a0a810a19491838173a073708187a3a893a093) = box12134_7_gram209_run0 :=
  box12134_7_gram209_run0_eq

def box12134_7_gram209 : Tree 12 := .close 11 0xa83181a0a810a19491838173a073708187a3a893a093
private theorem box12134_7_gram209_checked : box12134_7_gram209.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram208_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram209_run (by decide +kernel)

private def box12134_7_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram208_right.bind (run row12134Orientation.signs 16 0xa041a031403143104398a19491838173a07370818471403143ba43a987a3a893))).map Grid.toRows)
private def box12134_7_gram210_run0 : Option (Grid 12) := box12134_7_gram210_run0Rows.map Grid.ofRows
private theorem box12134_7_gram210_run0_eq : (box12134_7_gram208_right.bind (run row12134Orientation.signs 16 0xa041a031403143104398a19491838173a07370818471403143ba43a987a3a893)) = box12134_7_gram210_run0 := by decide +kernel

private theorem box12134_7_gram210_run : box12134_7_gram208_right.bind (run row12134Orientation.signs 16 0xa041a031403143104398a19491838173a07370818471403143ba43a987a3a893) = box12134_7_gram210_run0 :=
  box12134_7_gram210_run0_eq

def box12134_7_gram210 : Tree 12 := .close 16 0xa041a031403143104398a19491838173a07370818471403143ba43a987a3a893
private theorem box12134_7_gram210_checked : box12134_7_gram210.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram208_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram210_run (by decide +kernel)

def box12134_7_gram208 : Tree 12 := .split 5 0x817387a3a89381939031 3 10 (-90745389818229) box12134_7_gram209 box12134_7_gram210
private theorem box12134_7_gram208_checked : box12134_7_gram208.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram207_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram208_run box12134_7_gram208_left_eq box12134_7_gram208_right_eq box12134_7_gram209_checked box12134_7_gram210_checked

private def box12134_7_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram207_right.bind (run row12134Orientation.signs 32 0x319881a791a4a1947184817487a38493918381738471a8908740a1304310439890a4a094708487a38493817384714031a890431090a487a34031a890439890a3a093a073708184718731903187a3a89381939183))).map Grid.toRows)
private def box12134_7_gram211_run0 : Option (Grid 12) := box12134_7_gram211_run0Rows.map Grid.ofRows
private theorem box12134_7_gram211_run0_eq : (box12134_7_gram207_right.bind (run row12134Orientation.signs 32 0x319881a791a4a1947184817487a38493918381738471a8908740a1304310439890a4a094708487a38493817384714031a890431090a487a34031a890439890a3a093a073708184718731903187a3a89381939183)) = box12134_7_gram211_run0 := by decide +kernel

private def box12134_7_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram211_run0.bind (run row12134Orientation.signs 10 0x319881a791a4a1947184817487a3849391838173))).map Grid.toRows)
private def box12134_7_gram211_run32 : Option (Grid 12) := box12134_7_gram211_run32Rows.map Grid.ofRows
private theorem box12134_7_gram211_run32_eq : (box12134_7_gram211_run0.bind (run row12134Orientation.signs 10 0x319881a791a4a1947184817487a3849391838173)) = box12134_7_gram211_run32 := by decide +kernel

private theorem box12134_7_gram211_run : box12134_7_gram207_right.bind (run row12134Orientation.signs 42 0x319881a791a4a1947184817487a38493918381738471a8908740a1304310439890a4a094708487a38493817384714031a890431090a487a34031a890439890a3a093a073708184718731903187a3a89381939183) = box12134_7_gram211_run32 :=
  run_from_eq row12134Orientation.signs 32 10 0x319881a791a4a1947184817487a38493918381738471a8908740a1304310439890a4a094708487a38493817384714031a890431090a487a34031a890439890a3a093a073708184718731903187a3a89381939183 box12134_7_gram211_run0_eq (box12134_7_gram211_run32_eq)

def box12134_7_gram211 : Tree 12 := .close 42 0x319881a791a4a1947184817487a38493918381738471a8908740a1304310439890a4a094708487a38493817384714031a890431090a487a34031a890439890a3a093a073708184718731903187a3a89381939183
private theorem box12134_7_gram211_checked : box12134_7_gram211.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram207_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram211_run (by decide +kernel)

def box12134_7_gram207 : Tree 12 := .split 2 0x43bab4a9 3 9 (137144582048527) box12134_7_gram208 box12134_7_gram211
private theorem box12134_7_gram207_checked : box12134_7_gram207.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram206_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram207_run box12134_7_gram207_left_eq box12134_7_gram207_right_eq box12134_7_gram208_checked box12134_7_gram211_checked

private def box12134_7_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram206_right.bind (run row12134Orientation.signs 20 0xa871874181a7a895a194917487a3819391838173973195ba84baa8b9b4a997a891a4a19487a3a893))).map Grid.toRows)
private def box12134_7_gram212_run0 : Option (Grid 12) := box12134_7_gram212_run0Rows.map Grid.ofRows
private theorem box12134_7_gram212_run0_eq : (box12134_7_gram206_right.bind (run row12134Orientation.signs 20 0xa871874181a7a895a194917487a3819391838173973195ba84baa8b9b4a997a891a4a19487a3a893)) = box12134_7_gram212_run0 := by decide +kernel

private theorem box12134_7_gram212_run : box12134_7_gram206_right.bind (run row12134Orientation.signs 20 0xa871874181a7a895a194917487a3819391838173973195ba84baa8b9b4a997a891a4a19487a3a893) = box12134_7_gram212_run0 :=
  box12134_7_gram212_run0_eq

def box12134_7_gram212 : Tree 12 := .close 20 0xa871874181a7a895a194917487a3819391838173973195ba84baa8b9b4a997a891a4a19487a3a893
private theorem box12134_7_gram212_checked : box12134_7_gram212.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram206_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram212_run (by decide +kernel)

def box12134_7_gram206 : Tree 12 := .split 1 0xb3a7 9 10 (160344178163677) box12134_7_gram207 box12134_7_gram212
private theorem box12134_7_gram206_checked : box12134_7_gram206.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram205_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram206_run box12134_7_gram206_left_eq box12134_7_gram206_right_eq box12134_7_gram207_checked box12134_7_gram212_checked

private theorem box12134_7_gram213_run : box12134_7_gram205_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram205_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram205_right

private def box12134_7_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram205_right 0 0 9 10 (160344178163677) false).map Grid.toRows)
private def box12134_7_gram213_left : Option (Grid 12) := box12134_7_gram213_leftRows.map Grid.ofRows
private theorem box12134_7_gram213_left_eq : splitChild? row12134Orientation.signs box12134_7_gram205_right 0 0 9 10 (160344178163677) false = box12134_7_gram213_left := by decide +kernel

private def box12134_7_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram205_right 0 0 9 10 (160344178163677) true).map Grid.toRows)
private def box12134_7_gram213_right : Option (Grid 12) := box12134_7_gram213_rightRows.map Grid.ofRows
private theorem box12134_7_gram213_right_eq : splitChild? row12134Orientation.signs box12134_7_gram205_right 0 0 9 10 (160344178163677) true = box12134_7_gram213_right := by decide +kernel

private theorem box12134_7_gram214_run : box12134_7_gram213_left.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram213_left :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram213_left

private def box12134_7_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram213_left 0 0 3 9 (137144582048527) false).map Grid.toRows)
private def box12134_7_gram214_left : Option (Grid 12) := box12134_7_gram214_leftRows.map Grid.ofRows
private theorem box12134_7_gram214_left_eq : splitChild? row12134Orientation.signs box12134_7_gram213_left 0 0 3 9 (137144582048527) false = box12134_7_gram214_left := by decide +kernel

private def box12134_7_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram213_left 0 0 3 9 (137144582048527) true).map Grid.toRows)
private def box12134_7_gram214_right : Option (Grid 12) := box12134_7_gram214_rightRows.map Grid.ofRows
private theorem box12134_7_gram214_right_eq : splitChild? row12134Orientation.signs box12134_7_gram213_left 0 0 3 9 (137144582048527) true = box12134_7_gram214_right := by decide +kernel

private def box12134_7_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram214_left.bind (run row12134Orientation.signs 21 0xa09490a3a0734031a394708487a34310a3949043403143108493a093904340314310403143a9a8939031))).map Grid.toRows)
private def box12134_7_gram215_run0 : Option (Grid 12) := box12134_7_gram215_run0Rows.map Grid.ofRows
private theorem box12134_7_gram215_run0_eq : (box12134_7_gram214_left.bind (run row12134Orientation.signs 21 0xa09490a3a0734031a394708487a34310a3949043403143108493a093904340314310403143a9a8939031)) = box12134_7_gram215_run0 := by decide +kernel

private theorem box12134_7_gram215_run : box12134_7_gram214_left.bind (run row12134Orientation.signs 21 0xa09490a3a0734031a394708487a34310a3949043403143108493a093904340314310403143a9a8939031) = box12134_7_gram215_run0 :=
  box12134_7_gram215_run0_eq

def box12134_7_gram215 : Tree 12 := .close 21 0xa09490a3a0734031a394708487a34310a3949043403143108493a093904340314310403143a9a8939031
private theorem box12134_7_gram215_checked : box12134_7_gram215.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram214_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram215_run (by decide +kernel)

private def box12134_7_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram214_right.bind (run row12134Orientation.signs 2 0x81939183))).map Grid.toRows)
private def box12134_7_gram216_run0 : Option (Grid 12) := box12134_7_gram216_run0Rows.map Grid.ofRows
private theorem box12134_7_gram216_run0_eq : (box12134_7_gram214_right.bind (run row12134Orientation.signs 2 0x81939183)) = box12134_7_gram216_run0 := by decide +kernel

private theorem box12134_7_gram216_run : box12134_7_gram214_right.bind (run row12134Orientation.signs 2 0x81939183) = box12134_7_gram216_run0 :=
  box12134_7_gram216_run0_eq

private def box12134_7_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram216_run0 0 0 3 10 (-44346197587930) false).map Grid.toRows)
private def box12134_7_gram216_left : Option (Grid 12) := box12134_7_gram216_leftRows.map Grid.ofRows
private theorem box12134_7_gram216_left_eq : splitChild? row12134Orientation.signs box12134_7_gram216_run0 0 0 3 10 (-44346197587930) false = box12134_7_gram216_left := by decide +kernel

private def box12134_7_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram216_run0 0 0 3 10 (-44346197587930) true).map Grid.toRows)
private def box12134_7_gram216_right : Option (Grid 12) := box12134_7_gram216_rightRows.map Grid.ofRows
private theorem box12134_7_gram216_right_eq : splitChild? row12134Orientation.signs box12134_7_gram216_run0 0 0 3 10 (-44346197587930) true = box12134_7_gram216_right := by decide +kernel

private def box12134_7_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram216_left.bind (run row12134Orientation.signs 17 0x849343104081849343104081849343104031431040314398a0737081847187a3a893))).map Grid.toRows)
private def box12134_7_gram217_run0 : Option (Grid 12) := box12134_7_gram217_run0Rows.map Grid.ofRows
private theorem box12134_7_gram217_run0_eq : (box12134_7_gram216_left.bind (run row12134Orientation.signs 17 0x849343104081849343104081849343104031431040314398a0737081847187a3a893)) = box12134_7_gram217_run0 := by decide +kernel

private theorem box12134_7_gram217_run : box12134_7_gram216_left.bind (run row12134Orientation.signs 17 0x849343104081849343104081849343104031431040314398a0737081847187a3a893) = box12134_7_gram217_run0 :=
  box12134_7_gram217_run0_eq

private def box12134_7_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram217_run0 0 0 9 10 (137144582048527) false).map Grid.toRows)
private def box12134_7_gram217_left : Option (Grid 12) := box12134_7_gram217_leftRows.map Grid.ofRows
private theorem box12134_7_gram217_left_eq : splitChild? row12134Orientation.signs box12134_7_gram217_run0 0 0 9 10 (137144582048527) false = box12134_7_gram217_left := by decide +kernel

private def box12134_7_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram217_run0 0 0 9 10 (137144582048527) true).map Grid.toRows)
private def box12134_7_gram217_right : Option (Grid 12) := box12134_7_gram217_rightRows.map Grid.ofRows
private theorem box12134_7_gram217_right_eq : splitChild? row12134Orientation.signs box12134_7_gram217_run0 0 0 9 10 (137144582048527) true = box12134_7_gram217_right := by decide +kernel

private def box12134_7_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram217_left.bind (run row12134Orientation.signs 8 0xa094a04390414031431043a990a34081))).map Grid.toRows)
private def box12134_7_gram218_run0 : Option (Grid 12) := box12134_7_gram218_run0Rows.map Grid.ofRows
private theorem box12134_7_gram218_run0_eq : (box12134_7_gram217_left.bind (run row12134Orientation.signs 8 0xa094a04390414031431043a990a34081)) = box12134_7_gram218_run0 := by decide +kernel

private theorem box12134_7_gram218_run : box12134_7_gram217_left.bind (run row12134Orientation.signs 8 0xa094a04390414031431043a990a34081) = box12134_7_gram218_run0 :=
  box12134_7_gram218_run0_eq

def box12134_7_gram218 : Tree 12 := .close 8 0xa094a04390414031431043a990a34081
private theorem box12134_7_gram218_checked : box12134_7_gram218.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram217_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram218_run (by decide +kernel)

private def box12134_7_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram217_right.bind (run row12134Orientation.signs 6 0xa09490a3a0939031403143a9))).map Grid.toRows)
private def box12134_7_gram219_run0 : Option (Grid 12) := box12134_7_gram219_run0Rows.map Grid.ofRows
private theorem box12134_7_gram219_run0_eq : (box12134_7_gram217_right.bind (run row12134Orientation.signs 6 0xa09490a3a0939031403143a9)) = box12134_7_gram219_run0 := by decide +kernel

private theorem box12134_7_gram219_run : box12134_7_gram217_right.bind (run row12134Orientation.signs 6 0xa09490a3a0939031403143a9) = box12134_7_gram219_run0 :=
  box12134_7_gram219_run0_eq

def box12134_7_gram219 : Tree 12 := .close 6 0xa09490a3a0939031403143a9
private theorem box12134_7_gram219_checked : box12134_7_gram219.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram217_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram219_run (by decide +kernel)

def box12134_7_gram217 : Tree 12 := .split 17 0x849343104081849343104081849343104031431040314398a0737081847187a3a893 9 10 (137144582048527) box12134_7_gram218 box12134_7_gram219
private theorem box12134_7_gram217_checked : box12134_7_gram217.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram216_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram217_run box12134_7_gram217_left_eq box12134_7_gram217_right_eq box12134_7_gram218_checked box12134_7_gram219_checked

private def box12134_7_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram216_right.bind (run row12134Orientation.signs 15 0xa073a0434310a394a09440314310a093403143a9439190319174978387a3))).map Grid.toRows)
private def box12134_7_gram220_run0 : Option (Grid 12) := box12134_7_gram220_run0Rows.map Grid.ofRows
private theorem box12134_7_gram220_run0_eq : (box12134_7_gram216_right.bind (run row12134Orientation.signs 15 0xa073a0434310a394a09440314310a093403143a9439190319174978387a3)) = box12134_7_gram220_run0 := by decide +kernel

private theorem box12134_7_gram220_run : box12134_7_gram216_right.bind (run row12134Orientation.signs 15 0xa073a0434310a394a09440314310a093403143a9439190319174978387a3) = box12134_7_gram220_run0 :=
  box12134_7_gram220_run0_eq

def box12134_7_gram220 : Tree 12 := .close 15 0xa073a0434310a394a09440314310a093403143a9439190319174978387a3
private theorem box12134_7_gram220_checked : box12134_7_gram220.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram216_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram220_run (by decide +kernel)

def box12134_7_gram216 : Tree 12 := .split 2 0x81939183 3 10 (-44346197587930) box12134_7_gram217 box12134_7_gram220
private theorem box12134_7_gram216_checked : box12134_7_gram216.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram214_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram216_run box12134_7_gram216_left_eq box12134_7_gram216_right_eq box12134_7_gram217_checked box12134_7_gram220_checked

def box12134_7_gram214 : Tree 12 := .split 0 0x0 3 9 (137144582048527) box12134_7_gram215 box12134_7_gram216
private theorem box12134_7_gram214_checked : box12134_7_gram214.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram213_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram214_run box12134_7_gram214_left_eq box12134_7_gram214_right_eq box12134_7_gram215_checked box12134_7_gram216_checked

private def box12134_7_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram213_right.bind (run row12134Orientation.signs 20 0x40314310403143104031431040314391a085917487a3973197a5a8959174973195ba97a491a4a194))).map Grid.toRows)
private def box12134_7_gram221_run0 : Option (Grid 12) := box12134_7_gram221_run0Rows.map Grid.ofRows
private theorem box12134_7_gram221_run0_eq : (box12134_7_gram213_right.bind (run row12134Orientation.signs 20 0x40314310403143104031431040314391a085917487a3973197a5a8959174973195ba97a491a4a194)) = box12134_7_gram221_run0 := by decide +kernel

private theorem box12134_7_gram221_run : box12134_7_gram213_right.bind (run row12134Orientation.signs 20 0x40314310403143104031431040314391a085917487a3973197a5a8959174973195ba97a491a4a194) = box12134_7_gram221_run0 :=
  box12134_7_gram221_run0_eq

private def box12134_7_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram221_run0 0 0 3 9 (137144582048527) false).map Grid.toRows)
private def box12134_7_gram221_left : Option (Grid 12) := box12134_7_gram221_leftRows.map Grid.ofRows
private theorem box12134_7_gram221_left_eq : splitChild? row12134Orientation.signs box12134_7_gram221_run0 0 0 3 9 (137144582048527) false = box12134_7_gram221_left := by decide +kernel

private def box12134_7_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram221_run0 0 0 3 9 (137144582048527) true).map Grid.toRows)
private def box12134_7_gram221_right : Option (Grid 12) := box12134_7_gram221_rightRows.map Grid.ofRows
private theorem box12134_7_gram221_right_eq : splitChild? row12134Orientation.signs box12134_7_gram221_run0 0 0 3 9 (137144582048527) true = box12134_7_gram221_right := by decide +kernel

private def box12134_7_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram221_left.bind (run row12134Orientation.signs 4 0x70818193a0939031))).map Grid.toRows)
private def box12134_7_gram222_run0 : Option (Grid 12) := box12134_7_gram222_run0Rows.map Grid.ofRows
private theorem box12134_7_gram222_run0_eq : (box12134_7_gram221_left.bind (run row12134Orientation.signs 4 0x70818193a0939031)) = box12134_7_gram222_run0 := by decide +kernel

private theorem box12134_7_gram222_run : box12134_7_gram221_left.bind (run row12134Orientation.signs 4 0x70818193a0939031) = box12134_7_gram222_run0 :=
  box12134_7_gram222_run0_eq

private def box12134_7_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram222_run0 0 0 3 10 (-44346197587930) false).map Grid.toRows)
private def box12134_7_gram222_left : Option (Grid 12) := box12134_7_gram222_leftRows.map Grid.ofRows
private theorem box12134_7_gram222_left_eq : splitChild? row12134Orientation.signs box12134_7_gram222_run0 0 0 3 10 (-44346197587930) false = box12134_7_gram222_left := by decide +kernel

private def box12134_7_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram222_run0 0 0 3 10 (-44346197587930) true).map Grid.toRows)
private def box12134_7_gram222_right : Option (Grid 12) := box12134_7_gram222_rightRows.map Grid.ofRows
private theorem box12134_7_gram222_right_eq : splitChild? row12134Orientation.signs box12134_7_gram222_run0 0 0 3 10 (-44346197587930) true = box12134_7_gram222_right := by decide +kernel

private def box12134_7_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram222_left.bind (run row12134Orientation.signs 8 0xa430431040a990a4a09490a3a983a073))).map Grid.toRows)
private def box12134_7_gram223_run0 : Option (Grid 12) := box12134_7_gram223_run0Rows.map Grid.ofRows
private theorem box12134_7_gram223_run0_eq : (box12134_7_gram222_left.bind (run row12134Orientation.signs 8 0xa430431040a990a4a09490a3a983a073)) = box12134_7_gram223_run0 := by decide +kernel

private theorem box12134_7_gram223_run : box12134_7_gram222_left.bind (run row12134Orientation.signs 8 0xa430431040a990a4a09490a3a983a073) = box12134_7_gram223_run0 :=
  box12134_7_gram223_run0_eq

def box12134_7_gram223 : Tree 12 := .close 8 0xa430431040a990a4a09490a3a983a073
private theorem box12134_7_gram223_checked : box12134_7_gram223.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram222_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram223_run (by decide +kernel)

private def box12134_7_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram222_right.bind (run row12134Orientation.signs 17 0xa043a3204310a210a0b9b0a490a4a094a08190414031b4a943a9a19490a3a983a073))).map Grid.toRows)
private def box12134_7_gram224_run0 : Option (Grid 12) := box12134_7_gram224_run0Rows.map Grid.ofRows
private theorem box12134_7_gram224_run0_eq : (box12134_7_gram222_right.bind (run row12134Orientation.signs 17 0xa043a3204310a210a0b9b0a490a4a094a08190414031b4a943a9a19490a3a983a073)) = box12134_7_gram224_run0 := by decide +kernel

private theorem box12134_7_gram224_run : box12134_7_gram222_right.bind (run row12134Orientation.signs 17 0xa043a3204310a210a0b9b0a490a4a094a08190414031b4a943a9a19490a3a983a073) = box12134_7_gram224_run0 :=
  box12134_7_gram224_run0_eq

def box12134_7_gram224 : Tree 12 := .close 17 0xa043a3204310a210a0b9b0a490a4a094a08190414031b4a943a9a19490a3a983a073
private theorem box12134_7_gram224_checked : box12134_7_gram224.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram222_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram224_run (by decide +kernel)

def box12134_7_gram222 : Tree 12 := .split 4 0x70818193a0939031 3 10 (-44346197587930) box12134_7_gram223 box12134_7_gram224
private theorem box12134_7_gram222_checked : box12134_7_gram222.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram221_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram222_run box12134_7_gram222_left_eq box12134_7_gram222_right_eq box12134_7_gram223_checked box12134_7_gram224_checked

private def box12134_7_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram221_right.bind (run row12134Orientation.signs 32 0xa930a31090baa0b9b0a9b0a490a4a194a09490a3a983a073914370814031a850a3204310a210a0944391a081904140314310a1948193a093a983918390834391904140314310))).map Grid.toRows)
private def box12134_7_gram225_run0 : Option (Grid 12) := box12134_7_gram225_run0Rows.map Grid.ofRows
private theorem box12134_7_gram225_run0_eq : (box12134_7_gram221_right.bind (run row12134Orientation.signs 32 0xa930a31090baa0b9b0a9b0a490a4a194a09490a3a983a073914370814031a850a3204310a210a0944391a081904140314310a1948193a093a983918390834391904140314310)) = box12134_7_gram225_run0 := by decide +kernel

private def box12134_7_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram225_run0.bind (run row12134Orientation.signs 3 0xa930a31090ba))).map Grid.toRows)
private def box12134_7_gram225_run32 : Option (Grid 12) := box12134_7_gram225_run32Rows.map Grid.ofRows
private theorem box12134_7_gram225_run32_eq : (box12134_7_gram225_run0.bind (run row12134Orientation.signs 3 0xa930a31090ba)) = box12134_7_gram225_run32 := by decide +kernel

private theorem box12134_7_gram225_run : box12134_7_gram221_right.bind (run row12134Orientation.signs 35 0xa930a31090baa0b9b0a9b0a490a4a194a09490a3a983a073914370814031a850a3204310a210a0944391a081904140314310a1948193a093a983918390834391904140314310) = box12134_7_gram225_run32 :=
  run_from_eq row12134Orientation.signs 32 3 0xa930a31090baa0b9b0a9b0a490a4a194a09490a3a983a073914370814031a850a3204310a210a0944391a081904140314310a1948193a093a983918390834391904140314310 box12134_7_gram225_run0_eq (box12134_7_gram225_run32_eq)

def box12134_7_gram225 : Tree 12 := .close 35 0xa930a31090baa0b9b0a9b0a490a4a194a09490a3a983a073914370814031a850a3204310a210a0944391a081904140314310a1948193a093a983918390834391904140314310
private theorem box12134_7_gram225_checked : box12134_7_gram225.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram221_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram225_run (by decide +kernel)

def box12134_7_gram221 : Tree 12 := .split 20 0x40314310403143104031431040314391a085917487a3973197a5a8959174973195ba97a491a4a194 3 9 (137144582048527) box12134_7_gram222 box12134_7_gram225
private theorem box12134_7_gram221_checked : box12134_7_gram221.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram213_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram221_run box12134_7_gram221_left_eq box12134_7_gram221_right_eq box12134_7_gram222_checked box12134_7_gram225_checked

def box12134_7_gram213 : Tree 12 := .split 0 0x0 9 10 (160344178163677) box12134_7_gram214 box12134_7_gram221
private theorem box12134_7_gram213_checked : box12134_7_gram213.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram205_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram213_run box12134_7_gram213_left_eq box12134_7_gram213_right_eq box12134_7_gram214_checked box12134_7_gram221_checked

def box12134_7_gram205 : Tree 12 := .split 1 0xb398 3 10 (-67545793703079) box12134_7_gram206 box12134_7_gram213
private theorem box12134_7_gram205_checked : box12134_7_gram205.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram204_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram205_run box12134_7_gram205_left_eq box12134_7_gram205_right_eq box12134_7_gram206_checked box12134_7_gram213_checked

private def box12134_7_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram204_right.bind (run row12134Orientation.signs 3 0x903181939183))).map Grid.toRows)
private def box12134_7_gram226_run0 : Option (Grid 12) := box12134_7_gram226_run0Rows.map Grid.ofRows
private theorem box12134_7_gram226_run0_eq : (box12134_7_gram204_right.bind (run row12134Orientation.signs 3 0x903181939183)) = box12134_7_gram226_run0 := by decide +kernel

private theorem box12134_7_gram226_run : box12134_7_gram204_right.bind (run row12134Orientation.signs 3 0x903181939183) = box12134_7_gram226_run0 :=
  box12134_7_gram226_run0_eq

private def box12134_7_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram226_run0 0 0 3 10 (-67545793703079) false).map Grid.toRows)
private def box12134_7_gram226_left : Option (Grid 12) := box12134_7_gram226_leftRows.map Grid.ofRows
private theorem box12134_7_gram226_left_eq : splitChild? row12134Orientation.signs box12134_7_gram226_run0 0 0 3 10 (-67545793703079) false = box12134_7_gram226_left := by decide +kernel

private def box12134_7_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram226_run0 0 0 3 10 (-67545793703079) true).map Grid.toRows)
private def box12134_7_gram226_right : Option (Grid 12) := box12134_7_gram226_rightRows.map Grid.ofRows
private theorem box12134_7_gram226_right_eq : splitChild? row12134Orientation.signs box12134_7_gram226_run0 0 0 3 10 (-67545793703079) true = box12134_7_gram226_right := by decide +kernel

private def box12134_7_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram226_left.bind (run row12134Orientation.signs 3 0xa073708187a3))).map Grid.toRows)
private def box12134_7_gram227_run0 : Option (Grid 12) := box12134_7_gram227_run0Rows.map Grid.ofRows
private theorem box12134_7_gram227_run0_eq : (box12134_7_gram226_left.bind (run row12134Orientation.signs 3 0xa073708187a3)) = box12134_7_gram227_run0 := by decide +kernel

private theorem box12134_7_gram227_run : box12134_7_gram226_left.bind (run row12134Orientation.signs 3 0xa073708187a3) = box12134_7_gram227_run0 :=
  box12134_7_gram227_run0_eq

private def box12134_7_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram227_run0 0 0 9 10 (152348260778219) false).map Grid.toRows)
private def box12134_7_gram227_left : Option (Grid 12) := box12134_7_gram227_leftRows.map Grid.ofRows
private theorem box12134_7_gram227_left_eq : splitChild? row12134Orientation.signs box12134_7_gram227_run0 0 0 9 10 (152348260778219) false = box12134_7_gram227_left := by decide +kernel

private def box12134_7_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram227_run0 0 0 9 10 (152348260778219) true).map Grid.toRows)
private def box12134_7_gram227_right : Option (Grid 12) := box12134_7_gram227_rightRows.map Grid.ofRows
private theorem box12134_7_gram227_right_eq : splitChild? row12134Orientation.signs box12134_7_gram227_run0 0 0 9 10 (152348260778219) true = box12134_7_gram227_right := by decide +kernel

private theorem box12134_7_gram228_run : box12134_7_gram227_left.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram227_left :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram227_left

private def box12134_7_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram227_left 0 0 3 9 (183543774278826) false).map Grid.toRows)
private def box12134_7_gram228_left : Option (Grid 12) := box12134_7_gram228_leftRows.map Grid.ofRows
private theorem box12134_7_gram228_left_eq : splitChild? row12134Orientation.signs box12134_7_gram227_left 0 0 3 9 (183543774278826) false = box12134_7_gram228_left := by decide +kernel

private def box12134_7_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram227_left 0 0 3 9 (183543774278826) true).map Grid.toRows)
private def box12134_7_gram228_right : Option (Grid 12) := box12134_7_gram228_rightRows.map Grid.ofRows
private theorem box12134_7_gram228_right_eq : splitChild? row12134Orientation.signs box12134_7_gram227_left 0 0 3 9 (183543774278826) true = box12134_7_gram228_right := by decide +kernel

private def box12134_7_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram228_left.bind (run row12134Orientation.signs 12 0xa09490a3a093904140314398a0737081847187a3a8938193))).map Grid.toRows)
private def box12134_7_gram229_run0 : Option (Grid 12) := box12134_7_gram229_run0Rows.map Grid.ofRows
private theorem box12134_7_gram229_run0_eq : (box12134_7_gram228_left.bind (run row12134Orientation.signs 12 0xa09490a3a093904140314398a0737081847187a3a8938193)) = box12134_7_gram229_run0 := by decide +kernel

private theorem box12134_7_gram229_run : box12134_7_gram228_left.bind (run row12134Orientation.signs 12 0xa09490a3a093904140314398a0737081847187a3a8938193) = box12134_7_gram229_run0 :=
  box12134_7_gram229_run0_eq

def box12134_7_gram229 : Tree 12 := .close 12 0xa09490a3a093904140314398a0737081847187a3a8938193
private theorem box12134_7_gram229_checked : box12134_7_gram229.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram228_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram229_run (by decide +kernel)

private def box12134_7_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram228_right.bind (run row12134Orientation.signs 7 0x30a1a081a194a8938193a0939183))).map Grid.toRows)
private def box12134_7_gram230_run0 : Option (Grid 12) := box12134_7_gram230_run0Rows.map Grid.ofRows
private theorem box12134_7_gram230_run0_eq : (box12134_7_gram228_right.bind (run row12134Orientation.signs 7 0x30a1a081a194a8938193a0939183)) = box12134_7_gram230_run0 := by decide +kernel

private theorem box12134_7_gram230_run : box12134_7_gram228_right.bind (run row12134Orientation.signs 7 0x30a1a081a194a8938193a0939183) = box12134_7_gram230_run0 :=
  box12134_7_gram230_run0_eq

def box12134_7_gram230 : Tree 12 := .close 7 0x30a1a081a194a8938193a0939183
private theorem box12134_7_gram230_checked : box12134_7_gram230.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram228_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram230_run (by decide +kernel)

def box12134_7_gram228 : Tree 12 := .split 0 0x0 3 9 (183543774278826) box12134_7_gram229 box12134_7_gram230
private theorem box12134_7_gram228_checked : box12134_7_gram228.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram227_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram228_run box12134_7_gram228_left_eq box12134_7_gram228_right_eq box12134_7_gram229_checked box12134_7_gram230_checked

private def box12134_7_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram227_right.bind (run row12134Orientation.signs 14 0xa873a85387a187919741973153a9539897a491a4a894a19495a391a3))).map Grid.toRows)
private def box12134_7_gram231_run0 : Option (Grid 12) := box12134_7_gram231_run0Rows.map Grid.ofRows
private theorem box12134_7_gram231_run0_eq : (box12134_7_gram227_right.bind (run row12134Orientation.signs 14 0xa873a85387a187919741973153a9539897a491a4a894a19495a391a3)) = box12134_7_gram231_run0 := by decide +kernel

private theorem box12134_7_gram231_run : box12134_7_gram227_right.bind (run row12134Orientation.signs 14 0xa873a85387a187919741973153a9539897a491a4a894a19495a391a3) = box12134_7_gram231_run0 :=
  box12134_7_gram231_run0_eq

def box12134_7_gram231 : Tree 12 := .close 14 0xa873a85387a187919741973153a9539897a491a4a894a19495a391a3
private theorem box12134_7_gram231_checked : box12134_7_gram231.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram227_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram231_run (by decide +kernel)

def box12134_7_gram227 : Tree 12 := .split 3 0xa073708187a3 9 10 (152348260778219) box12134_7_gram228 box12134_7_gram231
private theorem box12134_7_gram227_checked : box12134_7_gram227.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram226_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram227_run box12134_7_gram227_left_eq box12134_7_gram227_right_eq box12134_7_gram228_checked box12134_7_gram231_checked

private theorem box12134_7_gram232_run : box12134_7_gram226_right.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram226_right :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram226_right

private def box12134_7_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram226_right 0 0 9 10 (156371525602135) false).map Grid.toRows)
private def box12134_7_gram232_left : Option (Grid 12) := box12134_7_gram232_leftRows.map Grid.ofRows
private theorem box12134_7_gram232_left_eq : splitChild? row12134Orientation.signs box12134_7_gram226_right 0 0 9 10 (156371525602135) false = box12134_7_gram232_left := by decide +kernel

private def box12134_7_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram226_right 0 0 9 10 (156371525602135) true).map Grid.toRows)
private def box12134_7_gram232_right : Option (Grid 12) := box12134_7_gram232_rightRows.map Grid.ofRows
private theorem box12134_7_gram232_right_eq : splitChild? row12134Orientation.signs box12134_7_gram226_right 0 0 9 10 (156371525602135) true = box12134_7_gram232_right := by decide +kernel

private theorem box12134_7_gram233_run : box12134_7_gram232_left.bind (run row12134Orientation.signs 0 0x0) = box12134_7_gram232_left :=
  run_from_zero row12134Orientation.signs 0 box12134_7_gram232_left

private def box12134_7_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram232_left 0 0 3 9 (183543774278826) false).map Grid.toRows)
private def box12134_7_gram233_left : Option (Grid 12) := box12134_7_gram233_leftRows.map Grid.ofRows
private theorem box12134_7_gram233_left_eq : splitChild? row12134Orientation.signs box12134_7_gram232_left 0 0 3 9 (183543774278826) false = box12134_7_gram233_left := by decide +kernel

private def box12134_7_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram232_left 0 0 3 9 (183543774278826) true).map Grid.toRows)
private def box12134_7_gram233_right : Option (Grid 12) := box12134_7_gram233_rightRows.map Grid.ofRows
private theorem box12134_7_gram233_right_eq : splitChild? row12134Orientation.signs box12134_7_gram232_left 0 0 3 9 (183543774278826) true = box12134_7_gram233_right := by decide +kernel

private def box12134_7_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram233_left.bind (run row12134Orientation.signs 2 0xa1949183))).map Grid.toRows)
private def box12134_7_gram234_run0 : Option (Grid 12) := box12134_7_gram234_run0Rows.map Grid.ofRows
private theorem box12134_7_gram234_run0_eq : (box12134_7_gram233_left.bind (run row12134Orientation.signs 2 0xa1949183)) = box12134_7_gram234_run0 := by decide +kernel

private theorem box12134_7_gram234_run : box12134_7_gram233_left.bind (run row12134Orientation.signs 2 0xa1949183) = box12134_7_gram234_run0 :=
  box12134_7_gram234_run0_eq

private def box12134_7_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram234_run0 0 0 3 10 (-44346197587930) false).map Grid.toRows)
private def box12134_7_gram234_left : Option (Grid 12) := box12134_7_gram234_leftRows.map Grid.ofRows
private theorem box12134_7_gram234_left_eq : splitChild? row12134Orientation.signs box12134_7_gram234_run0 0 0 3 10 (-44346197587930) false = box12134_7_gram234_left := by decide +kernel

private def box12134_7_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_7_gram234_run0 0 0 3 10 (-44346197587930) true).map Grid.toRows)
private def box12134_7_gram234_right : Option (Grid 12) := box12134_7_gram234_rightRows.map Grid.ofRows
private theorem box12134_7_gram234_right_eq : splitChild? row12134Orientation.signs box12134_7_gram234_run0 0 0 3 10 (-44346197587930) true = box12134_7_gram234_right := by decide +kernel

private def box12134_7_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram234_left.bind (run row12134Orientation.signs 14 0xa093908380a1a041a031903140314398a0737081847187a381a3a893))).map Grid.toRows)
private def box12134_7_gram235_run0 : Option (Grid 12) := box12134_7_gram235_run0Rows.map Grid.ofRows
private theorem box12134_7_gram235_run0_eq : (box12134_7_gram234_left.bind (run row12134Orientation.signs 14 0xa093908380a1a041a031903140314398a0737081847187a381a3a893)) = box12134_7_gram235_run0 := by decide +kernel

private theorem box12134_7_gram235_run : box12134_7_gram234_left.bind (run row12134Orientation.signs 14 0xa093908380a1a041a031903140314398a0737081847187a381a3a893) = box12134_7_gram235_run0 :=
  box12134_7_gram235_run0_eq

def box12134_7_gram235 : Tree 12 := .close 14 0xa093908380a1a041a031903140314398a0737081847187a381a3a893
private theorem box12134_7_gram235_checked : box12134_7_gram235.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram234_left = true :=
  Tree.checkToFrom_close_eq box12134_7_gram235_run (by decide +kernel)

private def box12134_7_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram234_right.bind (run row12134Orientation.signs 7 0xa320a031a09390319174978387a3))).map Grid.toRows)
private def box12134_7_gram236_run0 : Option (Grid 12) := box12134_7_gram236_run0Rows.map Grid.ofRows
private theorem box12134_7_gram236_run0_eq : (box12134_7_gram234_right.bind (run row12134Orientation.signs 7 0xa320a031a09390319174978387a3)) = box12134_7_gram236_run0 := by decide +kernel

private theorem box12134_7_gram236_run : box12134_7_gram234_right.bind (run row12134Orientation.signs 7 0xa320a031a09390319174978387a3) = box12134_7_gram236_run0 :=
  box12134_7_gram236_run0_eq

def box12134_7_gram236 : Tree 12 := .close 7 0xa320a031a09390319174978387a3
private theorem box12134_7_gram236_checked : box12134_7_gram236.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram234_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram236_run (by decide +kernel)

def box12134_7_gram234 : Tree 12 := .split 2 0xa1949183 3 10 (-44346197587930) box12134_7_gram235 box12134_7_gram236
private theorem box12134_7_gram234_checked : box12134_7_gram234.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram233_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram234_run box12134_7_gram234_left_eq box12134_7_gram234_right_eq box12134_7_gram235_checked box12134_7_gram236_checked

private def box12134_7_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram233_right.bind (run row12134Orientation.signs 9 0xa320a031a0414031439884a1a19481939183))).map Grid.toRows)
private def box12134_7_gram237_run0 : Option (Grid 12) := box12134_7_gram237_run0Rows.map Grid.ofRows
private theorem box12134_7_gram237_run0_eq : (box12134_7_gram233_right.bind (run row12134Orientation.signs 9 0xa320a031a0414031439884a1a19481939183)) = box12134_7_gram237_run0 := by decide +kernel

private theorem box12134_7_gram237_run : box12134_7_gram233_right.bind (run row12134Orientation.signs 9 0xa320a031a0414031439884a1a19481939183) = box12134_7_gram237_run0 :=
  box12134_7_gram237_run0_eq

def box12134_7_gram237 : Tree 12 := .close 9 0xa320a031a0414031439884a1a19481939183
private theorem box12134_7_gram237_checked : box12134_7_gram237.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram233_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram237_run (by decide +kernel)

def box12134_7_gram233 : Tree 12 := .split 0 0x0 3 9 (183543774278826) box12134_7_gram234 box12134_7_gram237
private theorem box12134_7_gram233_checked : box12134_7_gram233.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram232_left = true :=
  Tree.checkToFrom_split_eq box12134_7_gram233_run box12134_7_gram233_left_eq box12134_7_gram233_right_eq box12134_7_gram234_checked box12134_7_gram237_checked

private def box12134_7_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_7_gram232_right.bind (run row12134Orientation.signs 23 0xa3203210219772959174978387a1a081a041403175a997a5a895a19481a343919741973195baa8b991a4a19492a3))).map Grid.toRows)
private def box12134_7_gram238_run0 : Option (Grid 12) := box12134_7_gram238_run0Rows.map Grid.ofRows
private theorem box12134_7_gram238_run0_eq : (box12134_7_gram232_right.bind (run row12134Orientation.signs 23 0xa3203210219772959174978387a1a081a041403175a997a5a895a19481a343919741973195baa8b991a4a19492a3)) = box12134_7_gram238_run0 := by decide +kernel

private theorem box12134_7_gram238_run : box12134_7_gram232_right.bind (run row12134Orientation.signs 23 0xa3203210219772959174978387a1a081a041403175a997a5a895a19481a343919741973195baa8b991a4a19492a3) = box12134_7_gram238_run0 :=
  box12134_7_gram238_run0_eq

def box12134_7_gram238 : Tree 12 := .close 23 0xa3203210219772959174978387a1a081a041403175a997a5a895a19481a343919741973195baa8b991a4a19492a3
private theorem box12134_7_gram238_checked : box12134_7_gram238.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram232_right = true :=
  Tree.checkToFrom_close_eq box12134_7_gram238_run (by decide +kernel)

def box12134_7_gram232 : Tree 12 := .split 0 0x0 9 10 (156371525602135) box12134_7_gram233 box12134_7_gram238
private theorem box12134_7_gram232_checked : box12134_7_gram232.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram226_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram232_run box12134_7_gram232_left_eq box12134_7_gram232_right_eq box12134_7_gram233_checked box12134_7_gram238_checked

def box12134_7_gram226 : Tree 12 := .split 3 0x903181939183 3 10 (-67545793703079) box12134_7_gram227 box12134_7_gram232
private theorem box12134_7_gram226_checked : box12134_7_gram226.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram204_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram226_run box12134_7_gram226_left_eq box12134_7_gram226_right_eq box12134_7_gram227_checked box12134_7_gram232_checked

def box12134_7_gram204 : Tree 12 := .split 2 0x91a4a894 3 9 (160344178163677) box12134_7_gram205 box12134_7_gram226
theorem box12134_7_gram204_checked : box12134_7_gram204.checkToFrom row12134Orientation.signs (fun _ => false) box12134_7_gram138_right = true :=
  Tree.checkToFrom_split_eq box12134_7_gram204_run box12134_7_gram204_left_eq box12134_7_gram204_right_eq box12134_7_gram205_checked box12134_7_gram226_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
