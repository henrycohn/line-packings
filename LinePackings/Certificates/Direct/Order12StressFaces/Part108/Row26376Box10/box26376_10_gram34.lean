module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box10.Bounds

/-! # Gram checks for row 26376 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram20_right.bind (run row26376Orientation.signs 20 0xb16565b1b16565b1b16565b15041b16591b465b154616041b431a6b861b5b16586b165b1ba81b261))).map Grid.toRows)
private def box26376_10_gram34_run0 : Option (Grid 12) := box26376_10_gram34_run0Rows.map Grid.ofRows
private theorem box26376_10_gram34_run0_eq : (box26376_10_gram20_right.bind (run row26376Orientation.signs 20 0xb16565b1b16565b1b16565b15041b16591b465b154616041b431a6b861b5b16586b165b1ba81b261)) = box26376_10_gram34_run0 := by decide +kernel

private theorem box26376_10_gram34_run : box26376_10_gram20_right.bind (run row26376Orientation.signs 20 0xb16565b1b16565b1b16565b15041b16591b465b154616041b431a6b861b5b16586b165b1ba81b261) = box26376_10_gram34_run0 :=
  box26376_10_gram34_run0_eq

private def box26376_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram34_run0 0 0 3 11 (-44305792773804) false).map Grid.toRows)
private def box26376_10_gram34_left : Option (Grid 12) := box26376_10_gram34_leftRows.map Grid.ofRows
private theorem box26376_10_gram34_left_eq : splitChild? row26376Orientation.signs box26376_10_gram34_run0 0 0 3 11 (-44305792773804) false = box26376_10_gram34_left := by decide +kernel

private def box26376_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram34_run0 0 0 3 11 (-44305792773804) true).map Grid.toRows)
private def box26376_10_gram34_right : Option (Grid 12) := box26376_10_gram34_rightRows.map Grid.ofRows
private theorem box26376_10_gram34_right_eq : splitChild? row26376Orientation.signs box26376_10_gram34_run0 0 0 3 11 (-44305792773804) true = box26376_10_gram34_right := by decide +kernel

private def box26376_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram34_left.bind (run row26376Orientation.signs 5 0x3210a395a9b3a3b853b1))).map Grid.toRows)
private def box26376_10_gram35_run0 : Option (Grid 12) := box26376_10_gram35_run0Rows.map Grid.ofRows
private theorem box26376_10_gram35_run0_eq : (box26376_10_gram34_left.bind (run row26376Orientation.signs 5 0x3210a395a9b3a3b853b1)) = box26376_10_gram35_run0 := by decide +kernel

private theorem box26376_10_gram35_run : box26376_10_gram34_left.bind (run row26376Orientation.signs 5 0x3210a395a9b3a3b853b1) = box26376_10_gram35_run0 :=
  box26376_10_gram35_run0_eq

private def box26376_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram35_run0 0 0 3 11 (-54255829728581) false).map Grid.toRows)
private def box26376_10_gram35_left : Option (Grid 12) := box26376_10_gram35_leftRows.map Grid.ofRows
private theorem box26376_10_gram35_left_eq : splitChild? row26376Orientation.signs box26376_10_gram35_run0 0 0 3 11 (-54255829728581) false = box26376_10_gram35_left := by decide +kernel

private def box26376_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram35_run0 0 0 3 11 (-54255829728581) true).map Grid.toRows)
private def box26376_10_gram35_right : Option (Grid 12) := box26376_10_gram35_rightRows.map Grid.ofRows
private theorem box26376_10_gram35_right_eq : splitChild? row26376Orientation.signs box26376_10_gram35_run0 0 0 3 11 (-54255829728581) true = box26376_10_gram35_right := by decide +kernel

private def box26376_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram35_left.bind (run row26376Orientation.signs 32 0xba83a392a382a972ba6282a1b261a2618261a621214021304210321092a7a29742a621a6a6b5ba839253a26152615341a621549032502130a4b9a9b8a3b892a7a29782b6a6b5b9a5a39593b498b392b35293ba83ba539043a681526190413250213092a7a297b9a5a39593b45293ba839143325091baa9b8a3b893b892a7a297a1b5b9a598a5a9b398b385b35293ba83ba5386b185b15261984185412160325092a7a297b9a598a5a495a395a9b381b3ba83814350b1526160312160a4b8a3b8a395a9b384b354b391b3ba83b953b04363b153b1b431))).map Grid.toRows)
private def box26376_10_gram36_run0 : Option (Grid 12) := box26376_10_gram36_run0Rows.map Grid.ofRows
private theorem box26376_10_gram36_run0_eq : (box26376_10_gram35_left.bind (run row26376Orientation.signs 32 0xba83a392a382a972ba6282a1b261a2618261a621214021304210321092a7a29742a621a6a6b5ba839253a26152615341a621549032502130a4b9a9b8a3b892a7a29782b6a6b5b9a5a39593b498b392b35293ba83ba539043a681526190413250213092a7a297b9a5a39593b45293ba839143325091baa9b8a3b893b892a7a297a1b5b9a598a5a9b398b385b35293ba83ba5386b185b15261984185412160325092a7a297b9a598a5a495a395a9b381b3ba83814350b1526160312160a4b8a3b8a395a9b384b354b391b3ba83b953b04363b153b1b431)) = box26376_10_gram36_run0 := by decide +kernel

private def box26376_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram36_run0.bind (run row26376Orientation.signs 32 0xba83a392a382a972ba6282a1b261a2618261a621214021304210321092a7a29742a621a6a6b5ba839253a26152615341a621549032502130a4b9a9b8a3b892a7a29782b6a6b5b9a5a39593b498b392b35293ba83ba539043a681526190413250213092a7a297b9a5a39593b45293ba839143325091baa9b8a3b893b892a7a297a1b5b9a598a5a9b398b385b35293ba83ba5386b185b1))).map Grid.toRows)
private def box26376_10_gram36_run32 : Option (Grid 12) := box26376_10_gram36_run32Rows.map Grid.ofRows
private theorem box26376_10_gram36_run32_eq : (box26376_10_gram36_run0.bind (run row26376Orientation.signs 32 0xba83a392a382a972ba6282a1b261a2618261a621214021304210321092a7a29742a621a6a6b5ba839253a26152615341a621549032502130a4b9a9b8a3b892a7a29782b6a6b5b9a5a39593b498b392b35293ba83ba539043a681526190413250213092a7a297b9a5a39593b45293ba839143325091baa9b8a3b893b892a7a297a1b5b9a598a5a9b398b385b35293ba83ba5386b185b1)) = box26376_10_gram36_run32 := by decide +kernel

private def box26376_10_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram36_run32.bind (run row26376Orientation.signs 32 0xba83a392a382a972ba6282a1b261a2618261a621214021304210321092a7a29742a621a6a6b5ba839253a26152615341a621549032502130a4b9a9b8a3b892a7a29782b6a6b5b9a5a39593b498b392b35293ba83ba53))).map Grid.toRows)
private def box26376_10_gram36_run64 : Option (Grid 12) := box26376_10_gram36_run64Rows.map Grid.ofRows
private theorem box26376_10_gram36_run64_eq : (box26376_10_gram36_run32.bind (run row26376Orientation.signs 32 0xba83a392a382a972ba6282a1b261a2618261a621214021304210321092a7a29742a621a6a6b5ba839253a26152615341a621549032502130a4b9a9b8a3b892a7a29782b6a6b5b9a5a39593b498b392b35293ba83ba53)) = box26376_10_gram36_run64 := by decide +kernel

private def box26376_10_gram36_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram36_run64.bind (run row26376Orientation.signs 11 0xba83a392a382a972ba6282a1b261a2618261a6212140))).map Grid.toRows)
private def box26376_10_gram36_run96 : Option (Grid 12) := box26376_10_gram36_run96Rows.map Grid.ofRows
private theorem box26376_10_gram36_run96_eq : (box26376_10_gram36_run64.bind (run row26376Orientation.signs 11 0xba83a392a382a972ba6282a1b261a2618261a6212140)) = box26376_10_gram36_run96 := by decide +kernel

private theorem box26376_10_gram36_run : box26376_10_gram35_left.bind (run row26376Orientation.signs 107 0xba83a392a382a972ba6282a1b261a2618261a621214021304210321092a7a29742a621a6a6b5ba839253a26152615341a621549032502130a4b9a9b8a3b892a7a29782b6a6b5b9a5a39593b498b392b35293ba83ba539043a681526190413250213092a7a297b9a5a39593b45293ba839143325091baa9b8a3b893b892a7a297a1b5b9a598a5a9b398b385b35293ba83ba5386b185b15261984185412160325092a7a297b9a598a5a495a395a9b381b3ba83814350b1526160312160a4b8a3b8a395a9b384b354b391b3ba83b953b04363b153b1b431) = box26376_10_gram36_run96 :=
  run_from_eq row26376Orientation.signs 32 75 0xba83a392a382a972ba6282a1b261a2618261a621214021304210321092a7a29742a621a6a6b5ba839253a26152615341a621549032502130a4b9a9b8a3b892a7a29782b6a6b5b9a5a39593b498b392b35293ba83ba539043a681526190413250213092a7a297b9a5a39593b45293ba839143325091baa9b8a3b893b892a7a297a1b5b9a598a5a9b398b385b35293ba83ba5386b185b15261984185412160325092a7a297b9a598a5a495a395a9b381b3ba83814350b1526160312160a4b8a3b8a395a9b384b354b391b3ba83b953b04363b153b1b431 box26376_10_gram36_run0_eq (run_from_eq row26376Orientation.signs 32 43 0xba83a392a382a972ba6282a1b261a2618261a621214021304210321092a7a29742a621a6a6b5ba839253a26152615341a621549032502130a4b9a9b8a3b892a7a29782b6a6b5b9a5a39593b498b392b35293ba83ba539043a681526190413250213092a7a297b9a5a39593b45293ba839143325091baa9b8a3b893b892a7a297a1b5b9a598a5a9b398b385b35293ba83ba5386b185b1 box26376_10_gram36_run32_eq (run_from_eq row26376Orientation.signs 32 11 0xba83a392a382a972ba6282a1b261a2618261a621214021304210321092a7a29742a621a6a6b5ba839253a26152615341a621549032502130a4b9a9b8a3b892a7a29782b6a6b5b9a5a39593b498b392b35293ba83ba53 box26376_10_gram36_run64_eq (box26376_10_gram36_run96_eq)))

def box26376_10_gram36 : Tree 12 := .close 107 0xba83a392a382a972ba6282a1b261a2618261a621214021304210321092a7a29742a621a6a6b5ba839253a26152615341a621549032502130a4b9a9b8a3b892a7a29782b6a6b5b9a5a39593b498b392b35293ba83ba539043a681526190413250213092a7a297b9a5a39593b45293ba839143325091baa9b8a3b893b892a7a297a1b5b9a598a5a9b398b385b35293ba83ba5386b185b15261984185412160325092a7a297b9a598a5a495a395a9b381b3ba83814350b1526160312160a4b8a3b8a395a9b384b354b391b3ba83b953b04363b153b1b431
private theorem box26376_10_gram36_checked : box26376_10_gram36.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box26376_10_gram36_run (by decide +kernel)

private def box26376_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram35_right.bind (run row26376Orientation.signs 16 0xba838561a395a9b381b3ba8381439841a395a9b398b384b391b3b95353b1b431))).map Grid.toRows)
private def box26376_10_gram37_run0 : Option (Grid 12) := box26376_10_gram37_run0Rows.map Grid.ofRows
private theorem box26376_10_gram37_run0_eq : (box26376_10_gram35_right.bind (run row26376Orientation.signs 16 0xba838561a395a9b381b3ba8381439841a395a9b398b384b391b3b95353b1b431)) = box26376_10_gram37_run0 := by decide +kernel

private theorem box26376_10_gram37_run : box26376_10_gram35_right.bind (run row26376Orientation.signs 16 0xba838561a395a9b381b3ba8381439841a395a9b398b384b391b3b95353b1b431) = box26376_10_gram37_run0 :=
  box26376_10_gram37_run0_eq

private def box26376_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram37_run0 0 0 1 11 (120526826354824) false).map Grid.toRows)
private def box26376_10_gram37_left : Option (Grid 12) := box26376_10_gram37_leftRows.map Grid.ofRows
private theorem box26376_10_gram37_left_eq : splitChild? row26376Orientation.signs box26376_10_gram37_run0 0 0 1 11 (120526826354824) false = box26376_10_gram37_left := by decide +kernel

private def box26376_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram37_run0 0 0 1 11 (120526826354824) true).map Grid.toRows)
private def box26376_10_gram37_right : Option (Grid 12) := box26376_10_gram37_rightRows.map Grid.ofRows
private theorem box26376_10_gram37_right_eq : splitChild? row26376Orientation.signs box26376_10_gram37_run0 0 0 1 11 (120526826354824) true = box26376_10_gram37_right := by decide +kernel

private def box26376_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram37_left.bind (run row26376Orientation.signs 21 0x321032b9219892a7a297a281b261826121b082b698a5a985a9b398b385b381b3b95398b186b153b1b031))).map Grid.toRows)
private def box26376_10_gram38_run0 : Option (Grid 12) := box26376_10_gram38_run0Rows.map Grid.ofRows
private theorem box26376_10_gram38_run0_eq : (box26376_10_gram37_left.bind (run row26376Orientation.signs 21 0x321032b9219892a7a297a281b261826121b082b698a5a985a9b398b385b381b3b95398b186b153b1b031)) = box26376_10_gram38_run0 := by decide +kernel

private theorem box26376_10_gram38_run : box26376_10_gram37_left.bind (run row26376Orientation.signs 21 0x321032b9219892a7a297a281b261826121b082b698a5a985a9b398b385b381b3b95398b186b153b1b031) = box26376_10_gram38_run0 :=
  box26376_10_gram38_run0_eq

def box26376_10_gram38 : Tree 12 := .close 21 0x321032b9219892a7a297a281b261826121b082b698a5a985a9b398b385b381b3b95398b186b153b1b031
private theorem box26376_10_gram38_checked : box26376_10_gram38.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box26376_10_gram38_run (by decide +kernel)

private def box26376_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram37_right.bind (run row26376Orientation.signs 32 0x321032b9219892a7a29782b698a5a9b391b3b953925386b185b153b1ba81b261a261526121b0a6b8a3b892a7a6b5a1b561b5b16593b4a9b381b3b95386b165b153b1ba81b431b031))).map Grid.toRows)
private def box26376_10_gram39_run0 : Option (Grid 12) := box26376_10_gram39_run0Rows.map Grid.ofRows
private theorem box26376_10_gram39_run0_eq : (box26376_10_gram37_right.bind (run row26376Orientation.signs 32 0x321032b9219892a7a29782b698a5a9b391b3b953925386b185b153b1ba81b261a261526121b0a6b8a3b892a7a6b5a1b561b5b16593b4a9b381b3b95386b165b153b1ba81b431b031)) = box26376_10_gram39_run0 := by decide +kernel

private def box26376_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram39_run0.bind (run row26376Orientation.signs 4 0x321032b9219892a7))).map Grid.toRows)
private def box26376_10_gram39_run32 : Option (Grid 12) := box26376_10_gram39_run32Rows.map Grid.ofRows
private theorem box26376_10_gram39_run32_eq : (box26376_10_gram39_run0.bind (run row26376Orientation.signs 4 0x321032b9219892a7)) = box26376_10_gram39_run32 := by decide +kernel

private theorem box26376_10_gram39_run : box26376_10_gram37_right.bind (run row26376Orientation.signs 36 0x321032b9219892a7a29782b698a5a9b391b3b953925386b185b153b1ba81b261a261526121b0a6b8a3b892a7a6b5a1b561b5b16593b4a9b381b3b95386b165b153b1ba81b431b031) = box26376_10_gram39_run32 :=
  run_from_eq row26376Orientation.signs 32 4 0x321032b9219892a7a29782b698a5a9b391b3b953925386b185b153b1ba81b261a261526121b0a6b8a3b892a7a6b5a1b561b5b16593b4a9b381b3b95386b165b153b1ba81b431b031 box26376_10_gram39_run0_eq (box26376_10_gram39_run32_eq)

def box26376_10_gram39 : Tree 12 := .close 36 0x321032b9219892a7a29782b698a5a9b391b3b953925386b185b153b1ba81b261a261526121b0a6b8a3b892a7a6b5a1b561b5b16593b4a9b381b3b95386b165b153b1ba81b431b031
private theorem box26376_10_gram39_checked : box26376_10_gram39.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box26376_10_gram39_run (by decide +kernel)

def box26376_10_gram37 : Tree 12 := .split 16 0xba838561a395a9b381b3ba8381439841a395a9b398b384b391b3b95353b1b431 1 11 (120526826354824) box26376_10_gram38 box26376_10_gram39
private theorem box26376_10_gram37_checked : box26376_10_gram37.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box26376_10_gram37_run box26376_10_gram37_left_eq box26376_10_gram37_right_eq box26376_10_gram38_checked box26376_10_gram39_checked

def box26376_10_gram35 : Tree 12 := .split 5 0x3210a395a9b3a3b853b1 3 11 (-54255829728581) box26376_10_gram36 box26376_10_gram37
private theorem box26376_10_gram35_checked : box26376_10_gram35.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box26376_10_gram35_run box26376_10_gram35_left_eq box26376_10_gram35_right_eq box26376_10_gram36_checked box26376_10_gram37_checked

private theorem box26376_10_gram40_run : box26376_10_gram34_right.bind (run row26376Orientation.signs 0 0x0) = box26376_10_gram34_right :=
  run_from_zero row26376Orientation.signs 0 box26376_10_gram34_right

private def box26376_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram34_right 0 0 3 11 (-34355755819027) false).map Grid.toRows)
private def box26376_10_gram40_left : Option (Grid 12) := box26376_10_gram40_leftRows.map Grid.ofRows
private theorem box26376_10_gram40_left_eq : splitChild? row26376Orientation.signs box26376_10_gram34_right 0 0 3 11 (-34355755819027) false = box26376_10_gram40_left := by decide +kernel

private def box26376_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram34_right 0 0 3 11 (-34355755819027) true).map Grid.toRows)
private def box26376_10_gram40_right : Option (Grid 12) := box26376_10_gram40_rightRows.map Grid.ofRows
private theorem box26376_10_gram40_right_eq : splitChild? row26376Orientation.signs box26376_10_gram34_right 0 0 3 11 (-34355755819027) true = box26376_10_gram40_right := by decide +kernel

private def box26376_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram40_left.bind (run row26376Orientation.signs 6 0x321081b38143216084b3b431))).map Grid.toRows)
private def box26376_10_gram41_run0 : Option (Grid 12) := box26376_10_gram41_run0Rows.map Grid.ofRows
private theorem box26376_10_gram41_run0_eq : (box26376_10_gram40_left.bind (run row26376Orientation.signs 6 0x321081b38143216084b3b431)) = box26376_10_gram41_run0 := by decide +kernel

private theorem box26376_10_gram41_run : box26376_10_gram40_left.bind (run row26376Orientation.signs 6 0x321081b38143216084b3b431) = box26376_10_gram41_run0 :=
  box26376_10_gram41_run0_eq

private def box26376_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram41_run0 0 0 1 11 (120526826354824) false).map Grid.toRows)
private def box26376_10_gram41_left : Option (Grid 12) := box26376_10_gram41_leftRows.map Grid.ofRows
private theorem box26376_10_gram41_left_eq : splitChild? row26376Orientation.signs box26376_10_gram41_run0 0 0 1 11 (120526826354824) false = box26376_10_gram41_left := by decide +kernel

private def box26376_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram41_run0 0 0 1 11 (120526826354824) true).map Grid.toRows)
private def box26376_10_gram41_right : Option (Grid 12) := box26376_10_gram41_rightRows.map Grid.ofRows
private theorem box26376_10_gram41_right_eq : splitChild? row26376Orientation.signs box26376_10_gram41_run0 0 0 1 11 (120526826354824) true = box26376_10_gram41_right := by decide +kernel

private def box26376_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram41_left.bind (run row26376Orientation.signs 24 0x321032b921a892a7a297a9b39253ba81a281b2618261526121b082b6a3b5a39581b3b953a9b186b165b153b1ba81b031))).map Grid.toRows)
private def box26376_10_gram42_run0 : Option (Grid 12) := box26376_10_gram42_run0Rows.map Grid.ofRows
private theorem box26376_10_gram42_run0_eq : (box26376_10_gram41_left.bind (run row26376Orientation.signs 24 0x321032b921a892a7a297a9b39253ba81a281b2618261526121b082b6a3b5a39581b3b953a9b186b165b153b1ba81b031)) = box26376_10_gram42_run0 := by decide +kernel

private theorem box26376_10_gram42_run : box26376_10_gram41_left.bind (run row26376Orientation.signs 24 0x321032b921a892a7a297a9b39253ba81a281b2618261526121b082b6a3b5a39581b3b953a9b186b165b153b1ba81b031) = box26376_10_gram42_run0 :=
  box26376_10_gram42_run0_eq

def box26376_10_gram42 : Tree 12 := .close 24 0x321032b921a892a7a297a9b39253ba81a281b2618261526121b082b6a3b5a39581b3b953a9b186b165b153b1ba81b031
private theorem box26376_10_gram42_checked : box26376_10_gram42.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box26376_10_gram42_run (by decide +kernel)

private def box26376_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram41_right.bind (run row26376Orientation.signs 26 0x321032b921a892a7a29782b6a9b3b953925386b153b1ba81a281b2618261526121b0a3b882b6a1b561b5b16581b365b1ba81b031))).map Grid.toRows)
private def box26376_10_gram43_run0 : Option (Grid 12) := box26376_10_gram43_run0Rows.map Grid.ofRows
private theorem box26376_10_gram43_run0_eq : (box26376_10_gram41_right.bind (run row26376Orientation.signs 26 0x321032b921a892a7a29782b6a9b3b953925386b153b1ba81a281b2618261526121b0a3b882b6a1b561b5b16581b365b1ba81b031)) = box26376_10_gram43_run0 := by decide +kernel

private theorem box26376_10_gram43_run : box26376_10_gram41_right.bind (run row26376Orientation.signs 26 0x321032b921a892a7a29782b6a9b3b953925386b153b1ba81a281b2618261526121b0a3b882b6a1b561b5b16581b365b1ba81b031) = box26376_10_gram43_run0 :=
  box26376_10_gram43_run0_eq

def box26376_10_gram43 : Tree 12 := .close 26 0x321032b921a892a7a29782b6a9b3b953925386b153b1ba81a281b2618261526121b0a3b882b6a1b561b5b16581b365b1ba81b031
private theorem box26376_10_gram43_checked : box26376_10_gram43.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box26376_10_gram43_run (by decide +kernel)

def box26376_10_gram41 : Tree 12 := .split 6 0x321081b38143216084b3b431 1 11 (120526826354824) box26376_10_gram42 box26376_10_gram43
private theorem box26376_10_gram41_checked : box26376_10_gram41.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box26376_10_gram41_run box26376_10_gram41_left_eq box26376_10_gram41_right_eq box26376_10_gram42_checked box26376_10_gram43_checked

private def box26376_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram40_right.bind (run row26376Orientation.signs 32 0x92a7a297a16592b386a1a681b261a261a62121b03210a297a16592b386a1a681b261a62121b03210a297a16592b3814386a1a681b261a62121b03210a297a16584b392b391b3a9b1a681b261b431b031a62121b03210a297b165a16565b392b391b3b953a9b186b163b153b1a681b261a62121b03210a297a16592b3b261b031a62121b03210a297b16565b392b391b3b9538143a9b163b1a681b26121b03210b16565b384b363b153b1b261b431b03121b0b16565b363b153b1b26121b0b261b03121b0b16565b363b1b26121b063b491b3b95353b1b431b031))).map Grid.toRows)
private def box26376_10_gram44_run0 : Option (Grid 12) := box26376_10_gram44_run0Rows.map Grid.ofRows
private theorem box26376_10_gram44_run0_eq : (box26376_10_gram40_right.bind (run row26376Orientation.signs 32 0x92a7a297a16592b386a1a681b261a261a62121b03210a297a16592b386a1a681b261a62121b03210a297a16592b3814386a1a681b261a62121b03210a297a16584b392b391b3a9b1a681b261b431b031a62121b03210a297b165a16565b392b391b3b953a9b186b163b153b1a681b261a62121b03210a297a16592b3b261b031a62121b03210a297b16565b392b391b3b9538143a9b163b1a681b26121b03210b16565b384b363b153b1b261b431b03121b0b16565b363b153b1b26121b0b261b03121b0b16565b363b1b26121b063b491b3b95353b1b431b031)) = box26376_10_gram44_run0 := by decide +kernel

private def box26376_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram44_run0.bind (run row26376Orientation.signs 32 0x92a7a297a16592b386a1a681b261a261a62121b03210a297a16592b386a1a681b261a62121b03210a297a16592b3814386a1a681b261a62121b03210a297a16584b392b391b3a9b1a681b261b431b031a62121b03210a297b165a16565b392b391b3b953a9b186b163b153b1a681b261a62121b03210a297a16592b3b261b031a62121b03210a297b16565b392b391b3b9538143a9b163b1a681))).map Grid.toRows)
private def box26376_10_gram44_run32 : Option (Grid 12) := box26376_10_gram44_run32Rows.map Grid.ofRows
private theorem box26376_10_gram44_run32_eq : (box26376_10_gram44_run0.bind (run row26376Orientation.signs 32 0x92a7a297a16592b386a1a681b261a261a62121b03210a297a16592b386a1a681b261a62121b03210a297a16592b3814386a1a681b261a62121b03210a297a16584b392b391b3a9b1a681b261b431b031a62121b03210a297b165a16565b392b391b3b953a9b186b163b153b1a681b261a62121b03210a297a16592b3b261b031a62121b03210a297b16565b392b391b3b9538143a9b163b1a681)) = box26376_10_gram44_run32 := by decide +kernel

private def box26376_10_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram44_run32.bind (run row26376Orientation.signs 32 0x92a7a297a16592b386a1a681b261a261a62121b03210a297a16592b386a1a681b261a62121b03210a297a16592b3814386a1a681b261a62121b03210a297a16584b392b391b3a9b1a681b261b431b031a62121b03210a297b165))).map Grid.toRows)
private def box26376_10_gram44_run64 : Option (Grid 12) := box26376_10_gram44_run64Rows.map Grid.ofRows
private theorem box26376_10_gram44_run64_eq : (box26376_10_gram44_run32.bind (run row26376Orientation.signs 32 0x92a7a297a16592b386a1a681b261a261a62121b03210a297a16592b386a1a681b261a62121b03210a297a16592b3814386a1a681b261a62121b03210a297a16584b392b391b3a9b1a681b261b431b031a62121b03210a297b165)) = box26376_10_gram44_run64 := by decide +kernel

private def box26376_10_gram44_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram44_run64.bind (run row26376Orientation.signs 13 0x92a7a297a16592b386a1a681b261a261a62121b03210a297a165))).map Grid.toRows)
private def box26376_10_gram44_run96 : Option (Grid 12) := box26376_10_gram44_run96Rows.map Grid.ofRows
private theorem box26376_10_gram44_run96_eq : (box26376_10_gram44_run64.bind (run row26376Orientation.signs 13 0x92a7a297a16592b386a1a681b261a261a62121b03210a297a165)) = box26376_10_gram44_run96 := by decide +kernel

private theorem box26376_10_gram44_run : box26376_10_gram40_right.bind (run row26376Orientation.signs 109 0x92a7a297a16592b386a1a681b261a261a62121b03210a297a16592b386a1a681b261a62121b03210a297a16592b3814386a1a681b261a62121b03210a297a16584b392b391b3a9b1a681b261b431b031a62121b03210a297b165a16565b392b391b3b953a9b186b163b153b1a681b261a62121b03210a297a16592b3b261b031a62121b03210a297b16565b392b391b3b9538143a9b163b1a681b26121b03210b16565b384b363b153b1b261b431b03121b0b16565b363b153b1b26121b0b261b03121b0b16565b363b1b26121b063b491b3b95353b1b431b031) = box26376_10_gram44_run96 :=
  run_from_eq row26376Orientation.signs 32 77 0x92a7a297a16592b386a1a681b261a261a62121b03210a297a16592b386a1a681b261a62121b03210a297a16592b3814386a1a681b261a62121b03210a297a16584b392b391b3a9b1a681b261b431b031a62121b03210a297b165a16565b392b391b3b953a9b186b163b153b1a681b261a62121b03210a297a16592b3b261b031a62121b03210a297b16565b392b391b3b9538143a9b163b1a681b26121b03210b16565b384b363b153b1b261b431b03121b0b16565b363b153b1b26121b0b261b03121b0b16565b363b1b26121b063b491b3b95353b1b431b031 box26376_10_gram44_run0_eq (run_from_eq row26376Orientation.signs 32 45 0x92a7a297a16592b386a1a681b261a261a62121b03210a297a16592b386a1a681b261a62121b03210a297a16592b3814386a1a681b261a62121b03210a297a16584b392b391b3a9b1a681b261b431b031a62121b03210a297b165a16565b392b391b3b953a9b186b163b153b1a681b261a62121b03210a297a16592b3b261b031a62121b03210a297b16565b392b391b3b9538143a9b163b1a681 box26376_10_gram44_run32_eq (run_from_eq row26376Orientation.signs 32 13 0x92a7a297a16592b386a1a681b261a261a62121b03210a297a16592b386a1a681b261a62121b03210a297a16592b3814386a1a681b261a62121b03210a297a16584b392b391b3a9b1a681b261b431b031a62121b03210a297b165 box26376_10_gram44_run64_eq (box26376_10_gram44_run96_eq)))

private def box26376_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram44_run96 0 0 1 11 (120170447917651) false).map Grid.toRows)
private def box26376_10_gram44_left : Option (Grid 12) := box26376_10_gram44_leftRows.map Grid.ofRows
private theorem box26376_10_gram44_left_eq : splitChild? row26376Orientation.signs box26376_10_gram44_run96 0 0 1 11 (120170447917651) false = box26376_10_gram44_left := by decide +kernel

private def box26376_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_10_gram44_run96 0 0 1 11 (120170447917651) true).map Grid.toRows)
private def box26376_10_gram44_right : Option (Grid 12) := box26376_10_gram44_rightRows.map Grid.ofRows
private theorem box26376_10_gram44_right_eq : splitChild? row26376Orientation.signs box26376_10_gram44_run96 0 0 1 11 (120170447917651) true = box26376_10_gram44_right := by decide +kernel

private def box26376_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram44_left.bind (run row26376Orientation.signs 27 0xa182816282a1826186212130321032b992a7a29782b6a16565b392b381b3b953a9b163b153b182a1a681b261a2618261a62121b03210))).map Grid.toRows)
private def box26376_10_gram45_run0 : Option (Grid 12) := box26376_10_gram45_run0Rows.map Grid.ofRows
private theorem box26376_10_gram45_run0_eq : (box26376_10_gram44_left.bind (run row26376Orientation.signs 27 0xa182816282a1826186212130321032b992a7a29782b6a16565b392b381b3b953a9b163b153b182a1a681b261a2618261a62121b03210)) = box26376_10_gram45_run0 := by decide +kernel

private theorem box26376_10_gram45_run : box26376_10_gram44_left.bind (run row26376Orientation.signs 27 0xa182816282a1826186212130321032b992a7a29782b6a16565b392b381b3b953a9b163b153b182a1a681b261a2618261a62121b03210) = box26376_10_gram45_run0 :=
  box26376_10_gram45_run0_eq

def box26376_10_gram45 : Tree 12 := .close 27 0xa182816282a1826186212130321032b992a7a29782b6a16565b392b381b3b953a9b163b153b182a1a681b261a2618261a62121b03210
private theorem box26376_10_gram45_checked : box26376_10_gram45.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box26376_10_gram45_run (by decide +kernel)

private def box26376_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_10_gram44_right.bind (run row26376Orientation.signs 22 0x21a8a29782b6a16592b3b9538143a9b165b153b1b261a62121b092a7a29761b5b16584b3a9b165b1b431b031))).map Grid.toRows)
private def box26376_10_gram46_run0 : Option (Grid 12) := box26376_10_gram46_run0Rows.map Grid.ofRows
private theorem box26376_10_gram46_run0_eq : (box26376_10_gram44_right.bind (run row26376Orientation.signs 22 0x21a8a29782b6a16592b3b9538143a9b165b153b1b261a62121b092a7a29761b5b16584b3a9b165b1b431b031)) = box26376_10_gram46_run0 := by decide +kernel

private theorem box26376_10_gram46_run : box26376_10_gram44_right.bind (run row26376Orientation.signs 22 0x21a8a29782b6a16592b3b9538143a9b165b153b1b261a62121b092a7a29761b5b16584b3a9b165b1b431b031) = box26376_10_gram46_run0 :=
  box26376_10_gram46_run0_eq

def box26376_10_gram46 : Tree 12 := .close 22 0x21a8a29782b6a16592b3b9538143a9b165b153b1b261a62121b092a7a29761b5b16584b3a9b165b1b431b031
private theorem box26376_10_gram46_checked : box26376_10_gram46.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box26376_10_gram46_run (by decide +kernel)

def box26376_10_gram44 : Tree 12 := .split 109 0x92a7a297a16592b386a1a681b261a261a62121b03210a297a16592b386a1a681b261a62121b03210a297a16592b3814386a1a681b261a62121b03210a297a16584b392b391b3a9b1a681b261b431b031a62121b03210a297b165a16565b392b391b3b953a9b186b163b153b1a681b261a62121b03210a297a16592b3b261b031a62121b03210a297b16565b392b391b3b9538143a9b163b1a681b26121b03210b16565b384b363b153b1b261b431b03121b0b16565b363b153b1b26121b0b261b03121b0b16565b363b1b26121b063b491b3b95353b1b431b031 1 11 (120170447917651) box26376_10_gram45 box26376_10_gram46
private theorem box26376_10_gram44_checked : box26376_10_gram44.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box26376_10_gram44_run box26376_10_gram44_left_eq box26376_10_gram44_right_eq box26376_10_gram45_checked box26376_10_gram46_checked

def box26376_10_gram40 : Tree 12 := .split 0 0x0 3 11 (-34355755819027) box26376_10_gram41 box26376_10_gram44
private theorem box26376_10_gram40_checked : box26376_10_gram40.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box26376_10_gram40_run box26376_10_gram40_left_eq box26376_10_gram40_right_eq box26376_10_gram41_checked box26376_10_gram44_checked

def box26376_10_gram34 : Tree 12 := .split 20 0xb16565b1b16565b1b16565b15041b16591b465b154616041b431a6b861b5b16586b165b1ba81b261 3 11 (-44305792773804) box26376_10_gram35 box26376_10_gram40
theorem box26376_10_gram34_checked : box26376_10_gram34.checkToFrom row26376Orientation.signs (fun _ => false) box26376_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box26376_10_gram34_run box26376_10_gram34_left_eq box26376_10_gram34_right_eq box26376_10_gram35_checked box26376_10_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
