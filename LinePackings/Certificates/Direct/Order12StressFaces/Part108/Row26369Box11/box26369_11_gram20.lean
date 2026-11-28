module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26369Box11.Bounds

/-! # Gram checks for row 26369 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26369_11_gram20_run : box26369_11_gram0_right.bind (run row26369Orientation.signs 0 0x0) = box26369_11_gram0_right :=
  run_from_zero row26369Orientation.signs 0 box26369_11_gram0_right

private def box26369_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram0_right 0 0 4 7 (-116858542213403) false).map Grid.toRows)
private def box26369_11_gram20_left : Option (Grid 12) := box26369_11_gram20_leftRows.map Grid.ofRows
private theorem box26369_11_gram20_left_eq : splitChild? row26369Orientation.signs box26369_11_gram0_right 0 0 4 7 (-116858542213403) false = box26369_11_gram20_left := by decide +kernel

private def box26369_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram0_right 0 0 4 7 (-116858542213403) true).map Grid.toRows)
private def box26369_11_gram20_right : Option (Grid 12) := box26369_11_gram20_rightRows.map Grid.ofRows
private theorem box26369_11_gram20_right_eq : splitChild? row26369Orientation.signs box26369_11_gram0_right 0 0 4 7 (-116858542213403) true = box26369_11_gram20_right := by decide +kernel

private theorem box26369_11_gram21_run : box26369_11_gram20_left.bind (run row26369Orientation.signs 0 0x0) = box26369_11_gram20_left :=
  run_from_zero row26369Orientation.signs 0 box26369_11_gram20_left

private def box26369_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram20_left 0 0 0 7 (162539828117554) false).map Grid.toRows)
private def box26369_11_gram21_left : Option (Grid 12) := box26369_11_gram21_leftRows.map Grid.ofRows
private theorem box26369_11_gram21_left_eq : splitChild? row26369Orientation.signs box26369_11_gram20_left 0 0 0 7 (162539828117554) false = box26369_11_gram21_left := by decide +kernel

private def box26369_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram20_left 0 0 0 7 (162539828117554) true).map Grid.toRows)
private def box26369_11_gram21_right : Option (Grid 12) := box26369_11_gram21_rightRows.map Grid.ofRows
private theorem box26369_11_gram21_right_eq : splitChild? row26369Orientation.signs box26369_11_gram20_left 0 0 0 7 (162539828117554) true = box26369_11_gram21_right := by decide +kernel

private theorem box26369_11_gram22_run : box26369_11_gram21_left.bind (run row26369Orientation.signs 0 0x0) = box26369_11_gram21_left :=
  run_from_zero row26369Orientation.signs 0 box26369_11_gram21_left

private def box26369_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram21_left 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box26369_11_gram22_left : Option (Grid 12) := box26369_11_gram22_leftRows.map Grid.ofRows
private theorem box26369_11_gram22_left_eq : splitChild? row26369Orientation.signs box26369_11_gram21_left 0 0 4 7 (-162539828117555) false = box26369_11_gram22_left := by decide +kernel

private def box26369_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram21_left 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box26369_11_gram22_right : Option (Grid 12) := box26369_11_gram22_rightRows.map Grid.ofRows
private theorem box26369_11_gram22_right_eq : splitChild? row26369Orientation.signs box26369_11_gram21_left 0 0 4 7 (-162539828117555) true = box26369_11_gram22_right := by decide +kernel

private def box26369_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram22_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340))).map Grid.toRows)
private def box26369_11_gram23_run0 : Option (Grid 12) := box26369_11_gram23_run0Rows.map Grid.ofRows
private theorem box26369_11_gram23_run0_eq : (box26369_11_gram22_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340)) = box26369_11_gram23_run0 := by decide +kernel

private theorem box26369_11_gram23_run : box26369_11_gram22_left.bind (run row26369Orientation.signs 6 0x719591847184759384737340) = box26369_11_gram23_run0 :=
  box26369_11_gram23_run0_eq

def box26369_11_gram23 : Tree 12 := .close 6 0x719591847184759384737340
private theorem box26369_11_gram23_checked : box26369_11_gram23.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram23_run (by decide +kernel)

private theorem box26369_11_gram24_run : box26369_11_gram22_right.bind (run row26369Orientation.signs 0 0x0) = box26369_11_gram22_right :=
  run_from_zero row26369Orientation.signs 0 box26369_11_gram22_right

private def box26369_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram22_right 0 0 0 7 (139699185165478) false).map Grid.toRows)
private def box26369_11_gram24_left : Option (Grid 12) := box26369_11_gram24_leftRows.map Grid.ofRows
private theorem box26369_11_gram24_left_eq : splitChild? row26369Orientation.signs box26369_11_gram22_right 0 0 0 7 (139699185165478) false = box26369_11_gram24_left := by decide +kernel

private def box26369_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram22_right 0 0 0 7 (139699185165478) true).map Grid.toRows)
private def box26369_11_gram24_right : Option (Grid 12) := box26369_11_gram24_rightRows.map Grid.ofRows
private theorem box26369_11_gram24_right_eq : splitChild? row26369Orientation.signs box26369_11_gram22_right 0 0 0 7 (139699185165478) true = box26369_11_gram24_right := by decide +kernel

private def box26369_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram24_left.bind (run row26369Orientation.signs 3 0x907292744270))).map Grid.toRows)
private def box26369_11_gram25_run0 : Option (Grid 12) := box26369_11_gram25_run0Rows.map Grid.ofRows
private theorem box26369_11_gram25_run0_eq : (box26369_11_gram24_left.bind (run row26369Orientation.signs 3 0x907292744270)) = box26369_11_gram25_run0 := by decide +kernel

private theorem box26369_11_gram25_run : box26369_11_gram24_left.bind (run row26369Orientation.signs 3 0x907292744270) = box26369_11_gram25_run0 :=
  box26369_11_gram25_run0_eq

private def box26369_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram25_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box26369_11_gram25_left : Option (Grid 12) := box26369_11_gram25_leftRows.map Grid.ofRows
private theorem box26369_11_gram25_left_eq : splitChild? row26369Orientation.signs box26369_11_gram25_run0 0 0 4 7 (-139699185165479) false = box26369_11_gram25_left := by decide +kernel

private def box26369_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram25_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box26369_11_gram25_right : Option (Grid 12) := box26369_11_gram25_rightRows.map Grid.ofRows
private theorem box26369_11_gram25_right_eq : splitChild? row26369Orientation.signs box26369_11_gram25_run0 0 0 4 7 (-139699185165479) true = box26369_11_gram25_right := by decide +kernel

private def box26369_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram25_left.bind (run row26369Orientation.signs 8 0x20949074908392738073427032707340))).map Grid.toRows)
private def box26369_11_gram26_run0 : Option (Grid 12) := box26369_11_gram26_run0Rows.map Grid.ofRows
private theorem box26369_11_gram26_run0_eq : (box26369_11_gram25_left.bind (run row26369Orientation.signs 8 0x20949074908392738073427032707340)) = box26369_11_gram26_run0 := by decide +kernel

private theorem box26369_11_gram26_run : box26369_11_gram25_left.bind (run row26369Orientation.signs 8 0x20949074908392738073427032707340) = box26369_11_gram26_run0 :=
  box26369_11_gram26_run0_eq

def box26369_11_gram26 : Tree 12 := .close 8 0x20949074908392738073427032707340
private theorem box26369_11_gram26_checked : box26369_11_gram26.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram26_run (by decide +kernel)

private def box26369_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram25_right.bind (run row26369Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box26369_11_gram27_run0 : Option (Grid 12) := box26369_11_gram27_run0Rows.map Grid.ofRows
private theorem box26369_11_gram27_run0_eq : (box26369_11_gram25_right.bind (run row26369Orientation.signs 2 0x70949074)) = box26369_11_gram27_run0 := by decide +kernel

private theorem box26369_11_gram27_run : box26369_11_gram25_right.bind (run row26369Orientation.signs 2 0x70949074) = box26369_11_gram27_run0 :=
  box26369_11_gram27_run0_eq

def box26369_11_gram27 : Tree 12 := .close 2 0x70949074
private theorem box26369_11_gram27_checked : box26369_11_gram27.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box26369_11_gram27_run (by decide +kernel)

def box26369_11_gram25 : Tree 12 := .split 3 0x907292744270 4 7 (-139699185165479) box26369_11_gram26 box26369_11_gram27
private theorem box26369_11_gram25_checked : box26369_11_gram25.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box26369_11_gram25_run box26369_11_gram25_left_eq box26369_11_gram25_right_eq box26369_11_gram26_checked box26369_11_gram27_checked

private def box26369_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram24_right.bind (run row26369Orientation.signs 12 0x907296749274426076206072769496409083807342707340))).map Grid.toRows)
private def box26369_11_gram28_run0 : Option (Grid 12) := box26369_11_gram28_run0Rows.map Grid.ofRows
private theorem box26369_11_gram28_run0_eq : (box26369_11_gram24_right.bind (run row26369Orientation.signs 12 0x907296749274426076206072769496409083807342707340)) = box26369_11_gram28_run0 := by decide +kernel

private theorem box26369_11_gram28_run : box26369_11_gram24_right.bind (run row26369Orientation.signs 12 0x907296749274426076206072769496409083807342707340) = box26369_11_gram28_run0 :=
  box26369_11_gram28_run0_eq

private def box26369_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram28_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box26369_11_gram28_left : Option (Grid 12) := box26369_11_gram28_leftRows.map Grid.ofRows
private theorem box26369_11_gram28_left_eq : splitChild? row26369Orientation.signs box26369_11_gram28_run0 0 0 4 7 (-139699185165479) false = box26369_11_gram28_left := by decide +kernel

private def box26369_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram28_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box26369_11_gram28_right : Option (Grid 12) := box26369_11_gram28_rightRows.map Grid.ofRows
private theorem box26369_11_gram28_right_eq : splitChild? row26369Orientation.signs box26369_11_gram28_run0 0 0 4 7 (-139699185165479) true = box26369_11_gram28_right := by decide +kernel

private def box26369_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram28_left.bind (run row26369Orientation.signs 7 0x9076769490749083807376407340))).map Grid.toRows)
private def box26369_11_gram29_run0 : Option (Grid 12) := box26369_11_gram29_run0Rows.map Grid.ofRows
private theorem box26369_11_gram29_run0_eq : (box26369_11_gram28_left.bind (run row26369Orientation.signs 7 0x9076769490749083807376407340)) = box26369_11_gram29_run0 := by decide +kernel

private theorem box26369_11_gram29_run : box26369_11_gram28_left.bind (run row26369Orientation.signs 7 0x9076769490749083807376407340) = box26369_11_gram29_run0 :=
  box26369_11_gram29_run0_eq

def box26369_11_gram29 : Tree 12 := .close 7 0x9076769490749083807376407340
private theorem box26369_11_gram29_checked : box26369_11_gram29.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram29_run (by decide +kernel)

private def box26369_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram28_right.bind (run row26369Orientation.signs 7 0x9264927396704270327076407340))).map Grid.toRows)
private def box26369_11_gram30_run0 : Option (Grid 12) := box26369_11_gram30_run0Rows.map Grid.ofRows
private theorem box26369_11_gram30_run0_eq : (box26369_11_gram28_right.bind (run row26369Orientation.signs 7 0x9264927396704270327076407340)) = box26369_11_gram30_run0 := by decide +kernel

private theorem box26369_11_gram30_run : box26369_11_gram28_right.bind (run row26369Orientation.signs 7 0x9264927396704270327076407340) = box26369_11_gram30_run0 :=
  box26369_11_gram30_run0_eq

def box26369_11_gram30 : Tree 12 := .close 7 0x9264927396704270327076407340
private theorem box26369_11_gram30_checked : box26369_11_gram30.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box26369_11_gram30_run (by decide +kernel)

def box26369_11_gram28 : Tree 12 := .split 12 0x907296749274426076206072769496409083807342707340 4 7 (-139699185165479) box26369_11_gram29 box26369_11_gram30
private theorem box26369_11_gram28_checked : box26369_11_gram28.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram28_run box26369_11_gram28_left_eq box26369_11_gram28_right_eq box26369_11_gram29_checked box26369_11_gram30_checked

def box26369_11_gram24 : Tree 12 := .split 0 0x0 0 7 (139699185165478) box26369_11_gram25 box26369_11_gram28
private theorem box26369_11_gram24_checked : box26369_11_gram24.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram24_run box26369_11_gram24_left_eq box26369_11_gram24_right_eq box26369_11_gram25_checked box26369_11_gram28_checked

def box26369_11_gram22 : Tree 12 := .split 0 0x0 4 7 (-162539828117555) box26369_11_gram23 box26369_11_gram24
private theorem box26369_11_gram22_checked : box26369_11_gram22.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box26369_11_gram22_run box26369_11_gram22_left_eq box26369_11_gram22_right_eq box26369_11_gram23_checked box26369_11_gram24_checked

private def box26369_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram21_right.bind (run row26369Orientation.signs 7 0x6310607276949640908380747320))).map Grid.toRows)
private def box26369_11_gram31_run0 : Option (Grid 12) := box26369_11_gram31_run0Rows.map Grid.ofRows
private theorem box26369_11_gram31_run0_eq : (box26369_11_gram21_right.bind (run row26369Orientation.signs 7 0x6310607276949640908380747320)) = box26369_11_gram31_run0 := by decide +kernel

private theorem box26369_11_gram31_run : box26369_11_gram21_right.bind (run row26369Orientation.signs 7 0x6310607276949640908380747320) = box26369_11_gram31_run0 :=
  box26369_11_gram31_run0_eq

private def box26369_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram31_run0 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box26369_11_gram31_left : Option (Grid 12) := box26369_11_gram31_leftRows.map Grid.ofRows
private theorem box26369_11_gram31_left_eq : splitChild? row26369Orientation.signs box26369_11_gram31_run0 0 0 4 7 (-162539828117555) false = box26369_11_gram31_left := by decide +kernel

private def box26369_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram31_run0 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box26369_11_gram31_right : Option (Grid 12) := box26369_11_gram31_rightRows.map Grid.ofRows
private theorem box26369_11_gram31_right_eq : splitChild? row26369Orientation.signs box26369_11_gram31_run0 0 0 4 7 (-162539828117555) true = box26369_11_gram31_right := by decide +kernel

private def box26369_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram31_left.bind (run row26369Orientation.signs 1 0x8074))).map Grid.toRows)
private def box26369_11_gram32_run0 : Option (Grid 12) := box26369_11_gram32_run0Rows.map Grid.ofRows
private theorem box26369_11_gram32_run0_eq : (box26369_11_gram31_left.bind (run row26369Orientation.signs 1 0x8074)) = box26369_11_gram32_run0 := by decide +kernel

private theorem box26369_11_gram32_run : box26369_11_gram31_left.bind (run row26369Orientation.signs 1 0x8074) = box26369_11_gram32_run0 :=
  box26369_11_gram32_run0_eq

def box26369_11_gram32 : Tree 12 := .close 1 0x8074
private theorem box26369_11_gram32_checked : box26369_11_gram32.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram32_run (by decide +kernel)

private def box26369_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram31_right.bind (run row26369Orientation.signs 20 0x96747364906460727620967460727620607263407620607276206072762060727620607276207694))).map Grid.toRows)
private def box26369_11_gram33_run0 : Option (Grid 12) := box26369_11_gram33_run0Rows.map Grid.ofRows
private theorem box26369_11_gram33_run0_eq : (box26369_11_gram31_right.bind (run row26369Orientation.signs 20 0x96747364906460727620967460727620607263407620607276206072762060727620607276207694)) = box26369_11_gram33_run0 := by decide +kernel

private theorem box26369_11_gram33_run : box26369_11_gram31_right.bind (run row26369Orientation.signs 20 0x96747364906460727620967460727620607263407620607276206072762060727620607276207694) = box26369_11_gram33_run0 :=
  box26369_11_gram33_run0_eq

private def box26369_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram33_run0 0 0 0 7 (185380471069630) false).map Grid.toRows)
private def box26369_11_gram33_left : Option (Grid 12) := box26369_11_gram33_leftRows.map Grid.ofRows
private theorem box26369_11_gram33_left_eq : splitChild? row26369Orientation.signs box26369_11_gram33_run0 0 0 0 7 (185380471069630) false = box26369_11_gram33_left := by decide +kernel

private def box26369_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram33_run0 0 0 0 7 (185380471069630) true).map Grid.toRows)
private def box26369_11_gram33_right : Option (Grid 12) := box26369_11_gram33_rightRows.map Grid.ofRows
private theorem box26369_11_gram33_right_eq : splitChild? row26369Orientation.signs box26369_11_gram33_run0 0 0 0 7 (185380471069630) true = box26369_11_gram33_right := by decide +kernel

private def box26369_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram33_left.bind (run row26369Orientation.signs 32 0x629496849274926486939683846374628671869042606340614071304297907676949674968392839083807360728671869082703270734063407140614071307620))).map Grid.toRows)
private def box26369_11_gram34_run0 : Option (Grid 12) := box26369_11_gram34_run0Rows.map Grid.ofRows
private theorem box26369_11_gram34_run0_eq : (box26369_11_gram33_left.bind (run row26369Orientation.signs 32 0x629496849274926486939683846374628671869042606340614071304297907676949674968392839083807360728671869082703270734063407140614071307620)) = box26369_11_gram34_run0 := by decide +kernel

private def box26369_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram34_run0.bind (run row26369Orientation.signs 1 0x6294))).map Grid.toRows)
private def box26369_11_gram34_run32 : Option (Grid 12) := box26369_11_gram34_run32Rows.map Grid.ofRows
private theorem box26369_11_gram34_run32_eq : (box26369_11_gram34_run0.bind (run row26369Orientation.signs 1 0x6294)) = box26369_11_gram34_run32 := by decide +kernel

private theorem box26369_11_gram34_run : box26369_11_gram33_left.bind (run row26369Orientation.signs 33 0x629496849274926486939683846374628671869042606340614071304297907676949674968392839083807360728671869082703270734063407140614071307620) = box26369_11_gram34_run32 :=
  run_from_eq row26369Orientation.signs 32 1 0x629496849274926486939683846374628671869042606340614071304297907676949674968392839083807360728671869082703270734063407140614071307620 box26369_11_gram34_run0_eq (box26369_11_gram34_run32_eq)

def box26369_11_gram34 : Tree 12 := .close 33 0x629496849274926486939683846374628671869042606340614071304297907676949674968392839083807360728671869082703270734063407140614071307620
private theorem box26369_11_gram34_checked : box26369_11_gram34.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram34_run (by decide +kernel)

private def box26369_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram33_right.bind (run row26369Orientation.signs 17 0x32988297329792767694967473649683928382738671869032706140713076207320))).map Grid.toRows)
private def box26369_11_gram35_run0 : Option (Grid 12) := box26369_11_gram35_run0Rows.map Grid.ofRows
private theorem box26369_11_gram35_run0_eq : (box26369_11_gram33_right.bind (run row26369Orientation.signs 17 0x32988297329792767694967473649683928382738671869032706140713076207320)) = box26369_11_gram35_run0 := by decide +kernel

private theorem box26369_11_gram35_run : box26369_11_gram33_right.bind (run row26369Orientation.signs 17 0x32988297329792767694967473649683928382738671869032706140713076207320) = box26369_11_gram35_run0 :=
  box26369_11_gram35_run0_eq

def box26369_11_gram35 : Tree 12 := .close 17 0x32988297329792767694967473649683928382738671869032706140713076207320
private theorem box26369_11_gram35_checked : box26369_11_gram35.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box26369_11_gram35_run (by decide +kernel)

def box26369_11_gram33 : Tree 12 := .split 20 0x96747364906460727620967460727620607263407620607276206072762060727620607276207694 0 7 (185380471069630) box26369_11_gram34 box26369_11_gram35
private theorem box26369_11_gram33_checked : box26369_11_gram33.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram33_run box26369_11_gram33_left_eq box26369_11_gram33_right_eq box26369_11_gram34_checked box26369_11_gram35_checked

def box26369_11_gram31 : Tree 12 := .split 7 0x6310607276949640908380747320 4 7 (-162539828117555) box26369_11_gram32 box26369_11_gram33
private theorem box26369_11_gram31_checked : box26369_11_gram31.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram31_run box26369_11_gram31_left_eq box26369_11_gram31_right_eq box26369_11_gram32_checked box26369_11_gram33_checked

def box26369_11_gram21 : Tree 12 := .split 0 0x0 0 7 (162539828117554) box26369_11_gram22 box26369_11_gram31
private theorem box26369_11_gram21_checked : box26369_11_gram21.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box26369_11_gram21_run box26369_11_gram21_left_eq box26369_11_gram21_right_eq box26369_11_gram22_checked box26369_11_gram31_checked

private theorem box26369_11_gram36_run : box26369_11_gram20_right.bind (run row26369Orientation.signs 0 0x0) = box26369_11_gram20_right :=
  run_from_zero row26369Orientation.signs 0 box26369_11_gram20_right

private def box26369_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram20_right 0 0 0 7 (162539828117554) false).map Grid.toRows)
private def box26369_11_gram36_left : Option (Grid 12) := box26369_11_gram36_leftRows.map Grid.ofRows
private theorem box26369_11_gram36_left_eq : splitChild? row26369Orientation.signs box26369_11_gram20_right 0 0 0 7 (162539828117554) false = box26369_11_gram36_left := by decide +kernel

private def box26369_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram20_right 0 0 0 7 (162539828117554) true).map Grid.toRows)
private def box26369_11_gram36_right : Option (Grid 12) := box26369_11_gram36_rightRows.map Grid.ofRows
private theorem box26369_11_gram36_right_eq : splitChild? row26369Orientation.signs box26369_11_gram20_right 0 0 0 7 (162539828117554) true = box26369_11_gram36_right := by decide +kernel

private def box26369_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram36_left.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_11_gram37_run0 : Option (Grid 12) := box26369_11_gram37_run0Rows.map Grid.ofRows
private theorem box26369_11_gram37_run0_eq : (box26369_11_gram36_left.bind (run row26369Orientation.signs 1 0x7130)) = box26369_11_gram37_run0 := by decide +kernel

private theorem box26369_11_gram37_run : box26369_11_gram36_left.bind (run row26369Orientation.signs 1 0x7130) = box26369_11_gram37_run0 :=
  box26369_11_gram37_run0_eq

private def box26369_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram37_run0 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box26369_11_gram37_left : Option (Grid 12) := box26369_11_gram37_leftRows.map Grid.ofRows
private theorem box26369_11_gram37_left_eq : splitChild? row26369Orientation.signs box26369_11_gram37_run0 0 0 4 7 (-71177256309251) false = box26369_11_gram37_left := by decide +kernel

private def box26369_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram37_run0 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box26369_11_gram37_right : Option (Grid 12) := box26369_11_gram37_rightRows.map Grid.ofRows
private theorem box26369_11_gram37_right_eq : splitChild? row26369Orientation.signs box26369_11_gram37_run0 0 0 4 7 (-71177256309251) true = box26369_11_gram37_right := by decide +kernel

private def box26369_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram37_left.bind (run row26369Orientation.signs 1 0xa497))).map Grid.toRows)
private def box26369_11_gram38_run0 : Option (Grid 12) := box26369_11_gram38_run0Rows.map Grid.ofRows
private theorem box26369_11_gram38_run0_eq : (box26369_11_gram37_left.bind (run row26369Orientation.signs 1 0xa497)) = box26369_11_gram38_run0 := by decide +kernel

private theorem box26369_11_gram38_run : box26369_11_gram37_left.bind (run row26369Orientation.signs 1 0xa497) = box26369_11_gram38_run0 :=
  box26369_11_gram38_run0_eq

private def box26369_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram38_run0 0 0 0 7 (139699185165478) false).map Grid.toRows)
private def box26369_11_gram38_left : Option (Grid 12) := box26369_11_gram38_leftRows.map Grid.ofRows
private theorem box26369_11_gram38_left_eq : splitChild? row26369Orientation.signs box26369_11_gram38_run0 0 0 0 7 (139699185165478) false = box26369_11_gram38_left := by decide +kernel

private def box26369_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram38_run0 0 0 0 7 (139699185165478) true).map Grid.toRows)
private def box26369_11_gram38_right : Option (Grid 12) := box26369_11_gram38_rightRows.map Grid.ofRows
private theorem box26369_11_gram38_right_eq : splitChild? row26369Orientation.signs box26369_11_gram38_run0 0 0 0 7 (139699185165478) true = box26369_11_gram38_right := by decide +kernel

private theorem box26369_11_gram39_run : box26369_11_gram38_left.bind (run row26369Orientation.signs 0 0x0) = box26369_11_gram38_left :=
  run_from_zero row26369Orientation.signs 0 box26369_11_gram38_left

private def box26369_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram38_left 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box26369_11_gram39_left : Option (Grid 12) := box26369_11_gram39_leftRows.map Grid.ofRows
private theorem box26369_11_gram39_left_eq : splitChild? row26369Orientation.signs box26369_11_gram38_left 0 0 4 7 (-94017899261327) false = box26369_11_gram39_left := by decide +kernel

private def box26369_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram38_left 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box26369_11_gram39_right : Option (Grid 12) := box26369_11_gram39_rightRows.map Grid.ofRows
private theorem box26369_11_gram39_right_eq : splitChild? row26369Orientation.signs box26369_11_gram38_left 0 0 4 7 (-94017899261327) true = box26369_11_gram39_right := by decide +kernel

private def box26369_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram39_left.bind (run row26369Orientation.signs 5 0x70949074907292744270))).map Grid.toRows)
private def box26369_11_gram40_run0 : Option (Grid 12) := box26369_11_gram40_run0Rows.map Grid.ofRows
private theorem box26369_11_gram40_run0_eq : (box26369_11_gram39_left.bind (run row26369Orientation.signs 5 0x70949074907292744270)) = box26369_11_gram40_run0 := by decide +kernel

private theorem box26369_11_gram40_run : box26369_11_gram39_left.bind (run row26369Orientation.signs 5 0x70949074907292744270) = box26369_11_gram40_run0 :=
  box26369_11_gram40_run0_eq

def box26369_11_gram40 : Tree 12 := .close 5 0x70949074907292744270
private theorem box26369_11_gram40_checked : box26369_11_gram40.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram40_run (by decide +kernel)

private def box26369_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram39_right.bind (run row26369Orientation.signs 5 0x40979074907292744270))).map Grid.toRows)
private def box26369_11_gram41_run0 : Option (Grid 12) := box26369_11_gram41_run0Rows.map Grid.ofRows
private theorem box26369_11_gram41_run0_eq : (box26369_11_gram39_right.bind (run row26369Orientation.signs 5 0x40979074907292744270)) = box26369_11_gram41_run0 := by decide +kernel

private theorem box26369_11_gram41_run : box26369_11_gram39_right.bind (run row26369Orientation.signs 5 0x40979074907292744270) = box26369_11_gram41_run0 :=
  box26369_11_gram41_run0_eq

def box26369_11_gram41 : Tree 12 := .close 5 0x40979074907292744270
private theorem box26369_11_gram41_checked : box26369_11_gram41.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box26369_11_gram41_run (by decide +kernel)

def box26369_11_gram39 : Tree 12 := .split 0 0x0 4 7 (-94017899261327) box26369_11_gram40 box26369_11_gram41
private theorem box26369_11_gram39_checked : box26369_11_gram39.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box26369_11_gram39_run box26369_11_gram39_left_eq box26369_11_gram39_right_eq box26369_11_gram40_checked box26369_11_gram41_checked

private def box26369_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram38_right.bind (run row26369Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26369_11_gram42_run0 : Option (Grid 12) := box26369_11_gram42_run0Rows.map Grid.ofRows
private theorem box26369_11_gram42_run0_eq : (box26369_11_gram38_right.bind (run row26369Orientation.signs 1 0x7130)) = box26369_11_gram42_run0 := by decide +kernel

private theorem box26369_11_gram42_run : box26369_11_gram38_right.bind (run row26369Orientation.signs 1 0x7130) = box26369_11_gram42_run0 :=
  box26369_11_gram42_run0_eq

private def box26369_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram42_run0 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box26369_11_gram42_left : Option (Grid 12) := box26369_11_gram42_leftRows.map Grid.ofRows
private theorem box26369_11_gram42_left_eq : splitChild? row26369Orientation.signs box26369_11_gram42_run0 0 0 4 7 (-94017899261327) false = box26369_11_gram42_left := by decide +kernel

private def box26369_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram42_run0 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box26369_11_gram42_right : Option (Grid 12) := box26369_11_gram42_rightRows.map Grid.ofRows
private theorem box26369_11_gram42_right_eq : splitChild? row26369Orientation.signs box26369_11_gram42_run0 0 0 4 7 (-94017899261327) true = box26369_11_gram42_right := by decide +kernel

private def box26369_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram42_left.bind (run row26369Orientation.signs 26 0xa382a83282718270327073408097a3957094907480939072a932a387a876a3749274928390838273807376214270327073407140))).map Grid.toRows)
private def box26369_11_gram43_run0 : Option (Grid 12) := box26369_11_gram43_run0Rows.map Grid.ofRows
private theorem box26369_11_gram43_run0_eq : (box26369_11_gram42_left.bind (run row26369Orientation.signs 26 0xa382a83282718270327073408097a3957094907480939072a932a387a876a3749274928390838273807376214270327073407140)) = box26369_11_gram43_run0 := by decide +kernel

private theorem box26369_11_gram43_run : box26369_11_gram42_left.bind (run row26369Orientation.signs 26 0xa382a83282718270327073408097a3957094907480939072a932a387a876a3749274928390838273807376214270327073407140) = box26369_11_gram43_run0 :=
  box26369_11_gram43_run0_eq

def box26369_11_gram43 : Tree 12 := .close 26 0xa382a83282718270327073408097a3957094907480939072a932a387a876a3749274928390838273807376214270327073407140
private theorem box26369_11_gram43_checked : box26369_11_gram43.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram43_run (by decide +kernel)

private def box26369_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram42_right.bind (run row26369Orientation.signs 15 0x91a5a982a182218082709140913080979074809390729283827332707340))).map Grid.toRows)
private def box26369_11_gram44_run0 : Option (Grid 12) := box26369_11_gram44_run0Rows.map Grid.ofRows
private theorem box26369_11_gram44_run0_eq : (box26369_11_gram42_right.bind (run row26369Orientation.signs 15 0x91a5a982a182218082709140913080979074809390729283827332707340)) = box26369_11_gram44_run0 := by decide +kernel

private theorem box26369_11_gram44_run : box26369_11_gram42_right.bind (run row26369Orientation.signs 15 0x91a5a982a182218082709140913080979074809390729283827332707340) = box26369_11_gram44_run0 :=
  box26369_11_gram44_run0_eq

def box26369_11_gram44 : Tree 12 := .close 15 0x91a5a982a182218082709140913080979074809390729283827332707340
private theorem box26369_11_gram44_checked : box26369_11_gram44.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box26369_11_gram44_run (by decide +kernel)

def box26369_11_gram42 : Tree 12 := .split 1 0x7130 4 7 (-94017899261327) box26369_11_gram43 box26369_11_gram44
private theorem box26369_11_gram42_checked : box26369_11_gram42.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram42_run box26369_11_gram42_left_eq box26369_11_gram42_right_eq box26369_11_gram43_checked box26369_11_gram44_checked

def box26369_11_gram38 : Tree 12 := .split 1 0xa497 0 7 (139699185165478) box26369_11_gram39 box26369_11_gram42
private theorem box26369_11_gram38_checked : box26369_11_gram38.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box26369_11_gram38_run box26369_11_gram38_left_eq box26369_11_gram38_right_eq box26369_11_gram39_checked box26369_11_gram42_checked

private theorem box26369_11_gram45_run : box26369_11_gram37_right.bind (run row26369Orientation.signs 0 0x0) = box26369_11_gram37_right :=
  run_from_zero row26369Orientation.signs 0 box26369_11_gram37_right

private def box26369_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram37_right 0 0 4 7 (-48336613357175) false).map Grid.toRows)
private def box26369_11_gram45_left : Option (Grid 12) := box26369_11_gram45_leftRows.map Grid.ofRows
private theorem box26369_11_gram45_left_eq : splitChild? row26369Orientation.signs box26369_11_gram37_right 0 0 4 7 (-48336613357175) false = box26369_11_gram45_left := by decide +kernel

private def box26369_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram37_right 0 0 4 7 (-48336613357175) true).map Grid.toRows)
private def box26369_11_gram45_right : Option (Grid 12) := box26369_11_gram45_rightRows.map Grid.ofRows
private theorem box26369_11_gram45_right_eq : splitChild? row26369Orientation.signs box26369_11_gram37_right 0 0 4 7 (-48336613357175) true = box26369_11_gram45_right := by decide +kernel

private def box26369_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram45_left.bind (run row26369Orientation.signs 7 0x9274a0744271a497217442707140))).map Grid.toRows)
private def box26369_11_gram46_run0 : Option (Grid 12) := box26369_11_gram46_run0Rows.map Grid.ofRows
private theorem box26369_11_gram46_run0_eq : (box26369_11_gram45_left.bind (run row26369Orientation.signs 7 0x9274a0744271a497217442707140)) = box26369_11_gram46_run0 := by decide +kernel

private theorem box26369_11_gram46_run : box26369_11_gram45_left.bind (run row26369Orientation.signs 7 0x9274a0744271a497217442707140) = box26369_11_gram46_run0 :=
  box26369_11_gram46_run0_eq

private def box26369_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram46_run0 0 0 0 7 (139699185165478) false).map Grid.toRows)
private def box26369_11_gram46_left : Option (Grid 12) := box26369_11_gram46_leftRows.map Grid.ofRows
private theorem box26369_11_gram46_left_eq : splitChild? row26369Orientation.signs box26369_11_gram46_run0 0 0 0 7 (139699185165478) false = box26369_11_gram46_left := by decide +kernel

private def box26369_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram46_run0 0 0 0 7 (139699185165478) true).map Grid.toRows)
private def box26369_11_gram46_right : Option (Grid 12) := box26369_11_gram46_rightRows.map Grid.ofRows
private theorem box26369_11_gram46_right_eq : splitChild? row26369Orientation.signs box26369_11_gram46_run0 0 0 0 7 (139699185165478) true = box26369_11_gram46_right := by decide +kernel

private def box26369_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram46_left.bind (run row26369Orientation.signs 28 0xa251218082705210a187719452938093509381438043a89084908470927093409130a087a876927490748073907276214270327073407140))).map Grid.toRows)
private def box26369_11_gram47_run0 : Option (Grid 12) := box26369_11_gram47_run0Rows.map Grid.ofRows
private theorem box26369_11_gram47_run0_eq : (box26369_11_gram46_left.bind (run row26369Orientation.signs 28 0xa251218082705210a187719452938093509381438043a89084908470927093409130a087a876927490748073907276214270327073407140)) = box26369_11_gram47_run0 := by decide +kernel

private theorem box26369_11_gram47_run : box26369_11_gram46_left.bind (run row26369Orientation.signs 28 0xa251218082705210a187719452938093509381438043a89084908470927093409130a087a876927490748073907276214270327073407140) = box26369_11_gram47_run0 :=
  box26369_11_gram47_run0_eq

def box26369_11_gram47 : Tree 12 := .close 28 0xa251218082705210a187719452938093509381438043a89084908470927093409130a087a876927490748073907276214270327073407140
private theorem box26369_11_gram47_checked : box26369_11_gram47.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram47_run (by decide +kernel)

private def box26369_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram46_right.bind (run row26369Orientation.signs 32 0xa98282a1a281a871a951a82121808270a187a19580938143a982a890849084708270914091308097a07490748093a4739072a387a087a87692747621427073407140))).map Grid.toRows)
private def box26369_11_gram48_run0 : Option (Grid 12) := box26369_11_gram48_run0Rows.map Grid.ofRows
private theorem box26369_11_gram48_run0_eq : (box26369_11_gram46_right.bind (run row26369Orientation.signs 32 0xa98282a1a281a871a951a82121808270a187a19580938143a982a890849084708270914091308097a07490748093a4739072a387a087a87692747621427073407140)) = box26369_11_gram48_run0 := by decide +kernel

private def box26369_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram48_run0.bind (run row26369Orientation.signs 1 0xa982))).map Grid.toRows)
private def box26369_11_gram48_run32 : Option (Grid 12) := box26369_11_gram48_run32Rows.map Grid.ofRows
private theorem box26369_11_gram48_run32_eq : (box26369_11_gram48_run0.bind (run row26369Orientation.signs 1 0xa982)) = box26369_11_gram48_run32 := by decide +kernel

private theorem box26369_11_gram48_run : box26369_11_gram46_right.bind (run row26369Orientation.signs 33 0xa98282a1a281a871a951a82121808270a187a19580938143a982a890849084708270914091308097a07490748093a4739072a387a087a87692747621427073407140) = box26369_11_gram48_run32 :=
  run_from_eq row26369Orientation.signs 32 1 0xa98282a1a281a871a951a82121808270a187a19580938143a982a890849084708270914091308097a07490748093a4739072a387a087a87692747621427073407140 box26369_11_gram48_run0_eq (box26369_11_gram48_run32_eq)

def box26369_11_gram48 : Tree 12 := .close 33 0xa98282a1a281a871a951a82121808270a187a19580938143a982a890849084708270914091308097a07490748093a4739072a387a087a87692747621427073407140
private theorem box26369_11_gram48_checked : box26369_11_gram48.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box26369_11_gram48_run (by decide +kernel)

def box26369_11_gram46 : Tree 12 := .split 7 0x9274a0744271a497217442707140 0 7 (139699185165478) box26369_11_gram47 box26369_11_gram48
private theorem box26369_11_gram46_checked : box26369_11_gram46.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box26369_11_gram46_run box26369_11_gram46_left_eq box26369_11_gram46_right_eq box26369_11_gram47_checked box26369_11_gram48_checked

private def box26369_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram45_right.bind (run row26369Orientation.signs 8 0x91308093907292742174427142707140))).map Grid.toRows)
private def box26369_11_gram49_run0 : Option (Grid 12) := box26369_11_gram49_run0Rows.map Grid.ofRows
private theorem box26369_11_gram49_run0_eq : (box26369_11_gram45_right.bind (run row26369Orientation.signs 8 0x91308093907292742174427142707140)) = box26369_11_gram49_run0 := by decide +kernel

private theorem box26369_11_gram49_run : box26369_11_gram45_right.bind (run row26369Orientation.signs 8 0x91308093907292742174427142707140) = box26369_11_gram49_run0 :=
  box26369_11_gram49_run0_eq

private def box26369_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram49_run0 0 0 0 7 (139699185165478) false).map Grid.toRows)
private def box26369_11_gram49_left : Option (Grid 12) := box26369_11_gram49_leftRows.map Grid.ofRows
private theorem box26369_11_gram49_left_eq : splitChild? row26369Orientation.signs box26369_11_gram49_run0 0 0 0 7 (139699185165478) false = box26369_11_gram49_left := by decide +kernel

private def box26369_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram49_run0 0 0 0 7 (139699185165478) true).map Grid.toRows)
private def box26369_11_gram49_right : Option (Grid 12) := box26369_11_gram49_rightRows.map Grid.ofRows
private theorem box26369_11_gram49_right_eq : splitChild? row26369Orientation.signs box26369_11_gram49_run0 0 0 0 7 (139699185165478) true = box26369_11_gram49_right := by decide +kernel

private def box26369_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram49_left.bind (run row26369Orientation.signs 29 0x703232a1a231a32121303210a387a187a195a9828271a8218270914091302130a19592748043a982a18290728471218082704270327073407140))).map Grid.toRows)
private def box26369_11_gram50_run0 : Option (Grid 12) := box26369_11_gram50_run0Rows.map Grid.ofRows
private theorem box26369_11_gram50_run0_eq : (box26369_11_gram49_left.bind (run row26369Orientation.signs 29 0x703232a1a231a32121303210a387a187a195a9828271a8218270914091302130a19592748043a982a18290728471218082704270327073407140)) = box26369_11_gram50_run0 := by decide +kernel

private theorem box26369_11_gram50_run : box26369_11_gram49_left.bind (run row26369Orientation.signs 29 0x703232a1a231a32121303210a387a187a195a9828271a8218270914091302130a19592748043a982a18290728471218082704270327073407140) = box26369_11_gram50_run0 :=
  box26369_11_gram50_run0_eq

def box26369_11_gram50 : Tree 12 := .close 29 0x703232a1a231a32121303210a387a187a195a9828271a8218270914091302130a19592748043a982a18290728471218082704270327073407140
private theorem box26369_11_gram50_checked : box26369_11_gram50.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram50_run (by decide +kernel)

private def box26369_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram49_right.bind (run row26369Orientation.signs 25 0xa031a387a187a087a395a195a9828271a821218091409130a19590748043a982a37290728471827121808270327073407140))).map Grid.toRows)
private def box26369_11_gram51_run0 : Option (Grid 12) := box26369_11_gram51_run0Rows.map Grid.ofRows
private theorem box26369_11_gram51_run0_eq : (box26369_11_gram49_right.bind (run row26369Orientation.signs 25 0xa031a387a187a087a395a195a9828271a821218091409130a19590748043a982a37290728471827121808270327073407140)) = box26369_11_gram51_run0 := by decide +kernel

private theorem box26369_11_gram51_run : box26369_11_gram49_right.bind (run row26369Orientation.signs 25 0xa031a387a187a087a395a195a9828271a821218091409130a19590748043a982a37290728471827121808270327073407140) = box26369_11_gram51_run0 :=
  box26369_11_gram51_run0_eq

def box26369_11_gram51 : Tree 12 := .close 25 0xa031a387a187a087a395a195a9828271a821218091409130a19590748043a982a37290728471827121808270327073407140
private theorem box26369_11_gram51_checked : box26369_11_gram51.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box26369_11_gram51_run (by decide +kernel)

def box26369_11_gram49 : Tree 12 := .split 8 0x91308093907292742174427142707140 0 7 (139699185165478) box26369_11_gram50 box26369_11_gram51
private theorem box26369_11_gram49_checked : box26369_11_gram49.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram49_run box26369_11_gram49_left_eq box26369_11_gram49_right_eq box26369_11_gram50_checked box26369_11_gram51_checked

def box26369_11_gram45 : Tree 12 := .split 0 0x0 4 7 (-48336613357175) box26369_11_gram46 box26369_11_gram49
private theorem box26369_11_gram45_checked : box26369_11_gram45.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram45_run box26369_11_gram45_left_eq box26369_11_gram45_right_eq box26369_11_gram46_checked box26369_11_gram49_checked

def box26369_11_gram37 : Tree 12 := .split 1 0x7130 4 7 (-71177256309251) box26369_11_gram38 box26369_11_gram45
private theorem box26369_11_gram37_checked : box26369_11_gram37.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box26369_11_gram37_run box26369_11_gram37_left_eq box26369_11_gram37_right_eq box26369_11_gram38_checked box26369_11_gram45_checked

private theorem box26369_11_gram52_run : box26369_11_gram36_right.bind (run row26369Orientation.signs 0 0x0) = box26369_11_gram36_right :=
  run_from_zero row26369Orientation.signs 0 box26369_11_gram36_right

private def box26369_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram36_right 0 0 4 7 (-71177256309251) false).map Grid.toRows)
private def box26369_11_gram52_left : Option (Grid 12) := box26369_11_gram52_leftRows.map Grid.ofRows
private theorem box26369_11_gram52_left_eq : splitChild? row26369Orientation.signs box26369_11_gram36_right 0 0 4 7 (-71177256309251) false = box26369_11_gram52_left := by decide +kernel

private def box26369_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram36_right 0 0 4 7 (-71177256309251) true).map Grid.toRows)
private def box26369_11_gram52_right : Option (Grid 12) := box26369_11_gram52_rightRows.map Grid.ofRows
private theorem box26369_11_gram52_right_eq : splitChild? row26369Orientation.signs box26369_11_gram36_right 0 0 4 7 (-71177256309251) true = box26369_11_gram52_right := by decide +kernel

private def box26369_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram52_left.bind (run row26369Orientation.signs 1 0xa497))).map Grid.toRows)
private def box26369_11_gram53_run0 : Option (Grid 12) := box26369_11_gram53_run0Rows.map Grid.ofRows
private theorem box26369_11_gram53_run0_eq : (box26369_11_gram52_left.bind (run row26369Orientation.signs 1 0xa497)) = box26369_11_gram53_run0 := by decide +kernel

private theorem box26369_11_gram53_run : box26369_11_gram52_left.bind (run row26369Orientation.signs 1 0xa497) = box26369_11_gram53_run0 :=
  box26369_11_gram53_run0_eq

private def box26369_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram53_run0 0 0 0 7 (185380471069630) false).map Grid.toRows)
private def box26369_11_gram53_left : Option (Grid 12) := box26369_11_gram53_leftRows.map Grid.ofRows
private theorem box26369_11_gram53_left_eq : splitChild? row26369Orientation.signs box26369_11_gram53_run0 0 0 0 7 (185380471069630) false = box26369_11_gram53_left := by decide +kernel

private def box26369_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram53_run0 0 0 0 7 (185380471069630) true).map Grid.toRows)
private def box26369_11_gram53_right : Option (Grid 12) := box26369_11_gram53_rightRows.map Grid.ofRows
private theorem box26369_11_gram53_right_eq : splitChild? row26369Orientation.signs box26369_11_gram53_run0 0 0 0 7 (185380471069630) true = box26369_11_gram53_right := by decide +kernel

private def box26369_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram53_left.bind (run row26369Orientation.signs 5 0x42317130213032707340))).map Grid.toRows)
private def box26369_11_gram54_run0 : Option (Grid 12) := box26369_11_gram54_run0Rows.map Grid.ofRows
private theorem box26369_11_gram54_run0_eq : (box26369_11_gram53_left.bind (run row26369Orientation.signs 5 0x42317130213032707340)) = box26369_11_gram54_run0 := by decide +kernel

private theorem box26369_11_gram54_run : box26369_11_gram53_left.bind (run row26369Orientation.signs 5 0x42317130213032707340) = box26369_11_gram54_run0 :=
  box26369_11_gram54_run0_eq

private def box26369_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram54_run0 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box26369_11_gram54_left : Option (Grid 12) := box26369_11_gram54_leftRows.map Grid.ofRows
private theorem box26369_11_gram54_left_eq : splitChild? row26369Orientation.signs box26369_11_gram54_run0 0 0 4 7 (-94017899261327) false = box26369_11_gram54_left := by decide +kernel

private def box26369_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram54_run0 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box26369_11_gram54_right : Option (Grid 12) := box26369_11_gram54_rightRows.map Grid.ofRows
private theorem box26369_11_gram54_right_eq : splitChild? row26369Orientation.signs box26369_11_gram54_run0 0 0 4 7 (-94017899261327) true = box26369_11_gram54_right := by decide +kernel

private def box26369_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram54_left.bind (run row26369Orientation.signs 28 0xa083a073a0438043a382a832a47184908270a4978097a087a395907480939072a932a387a374927492839083827380734270327073407140))).map Grid.toRows)
private def box26369_11_gram55_run0 : Option (Grid 12) := box26369_11_gram55_run0Rows.map Grid.ofRows
private theorem box26369_11_gram55_run0_eq : (box26369_11_gram54_left.bind (run row26369Orientation.signs 28 0xa083a073a0438043a382a832a47184908270a4978097a087a395907480939072a932a387a374927492839083827380734270327073407140)) = box26369_11_gram55_run0 := by decide +kernel

private theorem box26369_11_gram55_run : box26369_11_gram54_left.bind (run row26369Orientation.signs 28 0xa083a073a0438043a382a832a47184908270a4978097a087a395907480939072a932a387a374927492839083827380734270327073407140) = box26369_11_gram55_run0 :=
  box26369_11_gram55_run0_eq

def box26369_11_gram55 : Tree 12 := .close 28 0xa083a073a0438043a382a832a47184908270a4978097a087a395907480939072a932a387a374927492839083827380734270327073407140
private theorem box26369_11_gram55_checked : box26369_11_gram55.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram55_run (by decide +kernel)

private def box26369_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram54_right.bind (run row26369Orientation.signs 25 0xa187a1958143a982a83284908270843091308097a395a374907480939072a932a497a387a374928382738073327073407140))).map Grid.toRows)
private def box26369_11_gram56_run0 : Option (Grid 12) := box26369_11_gram56_run0Rows.map Grid.ofRows
private theorem box26369_11_gram56_run0_eq : (box26369_11_gram54_right.bind (run row26369Orientation.signs 25 0xa187a1958143a982a83284908270843091308097a395a374907480939072a932a497a387a374928382738073327073407140)) = box26369_11_gram56_run0 := by decide +kernel

private theorem box26369_11_gram56_run : box26369_11_gram54_right.bind (run row26369Orientation.signs 25 0xa187a1958143a982a83284908270843091308097a395a374907480939072a932a497a387a374928382738073327073407140) = box26369_11_gram56_run0 :=
  box26369_11_gram56_run0_eq

def box26369_11_gram56 : Tree 12 := .close 25 0xa187a1958143a982a83284908270843091308097a395a374907480939072a932a497a387a374928382738073327073407140
private theorem box26369_11_gram56_checked : box26369_11_gram56.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box26369_11_gram56_run (by decide +kernel)

def box26369_11_gram54 : Tree 12 := .split 5 0x42317130213032707340 4 7 (-94017899261327) box26369_11_gram55 box26369_11_gram56
private theorem box26369_11_gram54_checked : box26369_11_gram54.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box26369_11_gram54_run box26369_11_gram54_left_eq box26369_11_gram54_right_eq box26369_11_gram55_checked box26369_11_gram56_checked

private def box26369_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram53_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320))).map Grid.toRows)
private def box26369_11_gram57_run0 : Option (Grid 12) := box26369_11_gram57_run0Rows.map Grid.ofRows
private theorem box26369_11_gram57_run0_eq : (box26369_11_gram53_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320)) = box26369_11_gram57_run0 := by decide +kernel

private theorem box26369_11_gram57_run : box26369_11_gram53_right.bind (run row26369Orientation.signs 8 0x42318270713021308074327073407320) = box26369_11_gram57_run0 :=
  box26369_11_gram57_run0_eq

private def box26369_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram57_run0 0 0 4 7 (-94017899261327) false).map Grid.toRows)
private def box26369_11_gram57_left : Option (Grid 12) := box26369_11_gram57_leftRows.map Grid.ofRows
private theorem box26369_11_gram57_left_eq : splitChild? row26369Orientation.signs box26369_11_gram57_run0 0 0 4 7 (-94017899261327) false = box26369_11_gram57_left := by decide +kernel

private def box26369_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram57_run0 0 0 4 7 (-94017899261327) true).map Grid.toRows)
private def box26369_11_gram57_right : Option (Grid 12) := box26369_11_gram57_rightRows.map Grid.ofRows
private theorem box26369_11_gram57_right_eq : splitChild? row26369Orientation.signs box26369_11_gram57_run0 0 0 4 7 (-94017899261327) true = box26369_11_gram57_right := by decide +kernel

private def box26369_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram57_left.bind (run row26369Orientation.signs 32 0xa187719691a5a19571a49674a982a18291827642a47182714231a821a1402140a49742979274a0749283a9328271423121407130a320a4974297a387a087a8769274a07480749283827142703270764073407140))).map Grid.toRows)
private def box26369_11_gram58_run0 : Option (Grid 12) := box26369_11_gram58_run0Rows.map Grid.ofRows
private theorem box26369_11_gram58_run0_eq : (box26369_11_gram57_left.bind (run row26369Orientation.signs 32 0xa187719691a5a19571a49674a982a18291827642a47182714231a821a1402140a49742979274a0749283a9328271423121407130a320a4974297a387a087a8769274a07480749283827142703270764073407140)) = box26369_11_gram58_run0 := by decide +kernel

private def box26369_11_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram58_run0.bind (run row26369Orientation.signs 10 0xa187719691a5a19571a49674a982a18291827642))).map Grid.toRows)
private def box26369_11_gram58_run32 : Option (Grid 12) := box26369_11_gram58_run32Rows.map Grid.ofRows
private theorem box26369_11_gram58_run32_eq : (box26369_11_gram58_run0.bind (run row26369Orientation.signs 10 0xa187719691a5a19571a49674a982a18291827642)) = box26369_11_gram58_run32 := by decide +kernel

private theorem box26369_11_gram58_run : box26369_11_gram57_left.bind (run row26369Orientation.signs 42 0xa187719691a5a19571a49674a982a18291827642a47182714231a821a1402140a49742979274a0749283a9328271423121407130a320a4974297a387a087a8769274a07480749283827142703270764073407140) = box26369_11_gram58_run32 :=
  run_from_eq row26369Orientation.signs 32 10 0xa187719691a5a19571a49674a982a18291827642a47182714231a821a1402140a49742979274a0749283a9328271423121407130a320a4974297a387a087a8769274a07480749283827142703270764073407140 box26369_11_gram58_run0_eq (box26369_11_gram58_run32_eq)

def box26369_11_gram58 : Tree 12 := .close 42 0xa187719691a5a19571a49674a982a18291827642a47182714231a821a1402140a49742979274a0749283a9328271423121407130a320a4974297a387a087a8769274a07480749283827142703270764073407140
private theorem box26369_11_gram58_checked : box26369_11_gram58.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram58_run (by decide +kernel)

private def box26369_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram57_right.bind (run row26369Orientation.signs 26 0xa953a93232a0a387a087a395a074a982a83282712140a4974297a387a395a3749283a98282712130a49792838271327073407140))).map Grid.toRows)
private def box26369_11_gram59_run0 : Option (Grid 12) := box26369_11_gram59_run0Rows.map Grid.ofRows
private theorem box26369_11_gram59_run0_eq : (box26369_11_gram57_right.bind (run row26369Orientation.signs 26 0xa953a93232a0a387a087a395a074a982a83282712140a4974297a387a395a3749283a98282712130a49792838271327073407140)) = box26369_11_gram59_run0 := by decide +kernel

private theorem box26369_11_gram59_run : box26369_11_gram57_right.bind (run row26369Orientation.signs 26 0xa953a93232a0a387a087a395a074a982a83282712140a4974297a387a395a3749283a98282712130a49792838271327073407140) = box26369_11_gram59_run0 :=
  box26369_11_gram59_run0_eq

def box26369_11_gram59 : Tree 12 := .close 26 0xa953a93232a0a387a087a395a074a982a83282712140a4974297a387a395a3749283a98282712130a49792838271327073407140
private theorem box26369_11_gram59_checked : box26369_11_gram59.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box26369_11_gram59_run (by decide +kernel)

def box26369_11_gram57 : Tree 12 := .split 8 0x42318270713021308074327073407320 4 7 (-94017899261327) box26369_11_gram58 box26369_11_gram59
private theorem box26369_11_gram57_checked : box26369_11_gram57.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram57_run box26369_11_gram57_left_eq box26369_11_gram57_right_eq box26369_11_gram58_checked box26369_11_gram59_checked

def box26369_11_gram53 : Tree 12 := .split 1 0xa497 0 7 (185380471069630) box26369_11_gram54 box26369_11_gram57
private theorem box26369_11_gram53_checked : box26369_11_gram53.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box26369_11_gram53_run box26369_11_gram53_left_eq box26369_11_gram53_right_eq box26369_11_gram54_checked box26369_11_gram57_checked

private theorem box26369_11_gram60_run : box26369_11_gram52_right.bind (run row26369Orientation.signs 0 0x0) = box26369_11_gram52_right :=
  run_from_zero row26369Orientation.signs 0 box26369_11_gram52_right

private def box26369_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram52_right 0 0 0 7 (185380471069630) false).map Grid.toRows)
private def box26369_11_gram60_left : Option (Grid 12) := box26369_11_gram60_leftRows.map Grid.ofRows
private theorem box26369_11_gram60_left_eq : splitChild? row26369Orientation.signs box26369_11_gram52_right 0 0 0 7 (185380471069630) false = box26369_11_gram60_left := by decide +kernel

private def box26369_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram52_right 0 0 0 7 (185380471069630) true).map Grid.toRows)
private def box26369_11_gram60_right : Option (Grid 12) := box26369_11_gram60_rightRows.map Grid.ofRows
private theorem box26369_11_gram60_right_eq : splitChild? row26369Orientation.signs box26369_11_gram52_right 0 0 0 7 (185380471069630) true = box26369_11_gram60_right := by decide +kernel

private def box26369_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram60_left.bind (run row26369Orientation.signs 4 0x7341327071407130))).map Grid.toRows)
private def box26369_11_gram61_run0 : Option (Grid 12) := box26369_11_gram61_run0Rows.map Grid.ofRows
private theorem box26369_11_gram61_run0_eq : (box26369_11_gram60_left.bind (run row26369Orientation.signs 4 0x7341327071407130)) = box26369_11_gram61_run0 := by decide +kernel

private theorem box26369_11_gram61_run : box26369_11_gram60_left.bind (run row26369Orientation.signs 4 0x7341327071407130) = box26369_11_gram61_run0 :=
  box26369_11_gram61_run0_eq

private def box26369_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram61_run0 0 0 4 7 (-48336613357175) false).map Grid.toRows)
private def box26369_11_gram61_left : Option (Grid 12) := box26369_11_gram61_leftRows.map Grid.ofRows
private theorem box26369_11_gram61_left_eq : splitChild? row26369Orientation.signs box26369_11_gram61_run0 0 0 4 7 (-48336613357175) false = box26369_11_gram61_left := by decide +kernel

private def box26369_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram61_run0 0 0 4 7 (-48336613357175) true).map Grid.toRows)
private def box26369_11_gram61_right : Option (Grid 12) := box26369_11_gram61_rightRows.map Grid.ofRows
private theorem box26369_11_gram61_right_eq : splitChild? row26369Orientation.signs box26369_11_gram61_run0 0 0 4 7 (-48336613357175) true = box26369_11_gram61_right := by decide +kernel

private def box26369_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram61_left.bind (run row26369Orientation.signs 32 0xa98282a1a281a8718271a951a82121809140a1879087a1958093a932a8328270914091308097a387a374907480939072a832a497a3749283a93282712140a497a3878073a3724270327073407140))).map Grid.toRows)
private def box26369_11_gram62_run0 : Option (Grid 12) := box26369_11_gram62_run0Rows.map Grid.ofRows
private theorem box26369_11_gram62_run0_eq : (box26369_11_gram61_left.bind (run row26369Orientation.signs 32 0xa98282a1a281a8718271a951a82121809140a1879087a1958093a932a8328270914091308097a387a374907480939072a832a497a3749283a93282712140a497a3878073a3724270327073407140)) = box26369_11_gram62_run0 := by decide +kernel

private def box26369_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram62_run0.bind (run row26369Orientation.signs 7 0xa98282a1a281a8718271a951a821))).map Grid.toRows)
private def box26369_11_gram62_run32 : Option (Grid 12) := box26369_11_gram62_run32Rows.map Grid.ofRows
private theorem box26369_11_gram62_run32_eq : (box26369_11_gram62_run0.bind (run row26369Orientation.signs 7 0xa98282a1a281a8718271a951a821)) = box26369_11_gram62_run32 := by decide +kernel

private theorem box26369_11_gram62_run : box26369_11_gram61_left.bind (run row26369Orientation.signs 39 0xa98282a1a281a8718271a951a82121809140a1879087a1958093a932a8328270914091308097a387a374907480939072a832a497a3749283a93282712140a497a3878073a3724270327073407140) = box26369_11_gram62_run32 :=
  run_from_eq row26369Orientation.signs 32 7 0xa98282a1a281a8718271a951a82121809140a1879087a1958093a932a8328270914091308097a387a374907480939072a832a497a3749283a93282712140a497a3878073a3724270327073407140 box26369_11_gram62_run0_eq (box26369_11_gram62_run32_eq)

def box26369_11_gram62 : Tree 12 := .close 39 0xa98282a1a281a8718271a951a82121809140a1879087a1958093a932a8328270914091308097a387a374907480939072a832a497a3749283a93282712140a497a3878073a3724270327073407140
private theorem box26369_11_gram62_checked : box26369_11_gram62.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram62_run (by decide +kernel)

private def box26369_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram61_right.bind (run row26369Orientation.signs 26 0xa983a953a832a9519130a387a18791a5a395a195a982a182a8729072827121808270927421748043a37280728471427073407140))).map Grid.toRows)
private def box26369_11_gram63_run0 : Option (Grid 12) := box26369_11_gram63_run0Rows.map Grid.ofRows
private theorem box26369_11_gram63_run0_eq : (box26369_11_gram61_right.bind (run row26369Orientation.signs 26 0xa983a953a832a9519130a387a18791a5a395a195a982a182a8729072827121808270927421748043a37280728471427073407140)) = box26369_11_gram63_run0 := by decide +kernel

private theorem box26369_11_gram63_run : box26369_11_gram61_right.bind (run row26369Orientation.signs 26 0xa983a953a832a9519130a387a18791a5a395a195a982a182a8729072827121808270927421748043a37280728471427073407140) = box26369_11_gram63_run0 :=
  box26369_11_gram63_run0_eq

def box26369_11_gram63 : Tree 12 := .close 26 0xa983a953a832a9519130a387a18791a5a395a195a982a182a8729072827121808270927421748043a37280728471427073407140
private theorem box26369_11_gram63_checked : box26369_11_gram63.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box26369_11_gram63_run (by decide +kernel)

def box26369_11_gram61 : Tree 12 := .split 4 0x7341327071407130 4 7 (-48336613357175) box26369_11_gram62 box26369_11_gram63
private theorem box26369_11_gram61_checked : box26369_11_gram61.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box26369_11_gram61_run box26369_11_gram61_left_eq box26369_11_gram61_right_eq box26369_11_gram62_checked box26369_11_gram63_checked

private def box26369_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram60_right.bind (run row26369Orientation.signs 7 0x2130927442703270734071307320))).map Grid.toRows)
private def box26369_11_gram64_run0 : Option (Grid 12) := box26369_11_gram64_run0Rows.map Grid.ofRows
private theorem box26369_11_gram64_run0_eq : (box26369_11_gram60_right.bind (run row26369Orientation.signs 7 0x2130927442703270734071307320)) = box26369_11_gram64_run0 := by decide +kernel

private theorem box26369_11_gram64_run : box26369_11_gram60_right.bind (run row26369Orientation.signs 7 0x2130927442703270734071307320) = box26369_11_gram64_run0 :=
  box26369_11_gram64_run0_eq

private def box26369_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram64_run0 0 0 4 7 (-48336613357175) false).map Grid.toRows)
private def box26369_11_gram64_left : Option (Grid 12) := box26369_11_gram64_leftRows.map Grid.ofRows
private theorem box26369_11_gram64_left_eq : splitChild? row26369Orientation.signs box26369_11_gram64_run0 0 0 4 7 (-48336613357175) false = box26369_11_gram64_left := by decide +kernel

private def box26369_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26369Orientation.signs box26369_11_gram64_run0 0 0 4 7 (-48336613357175) true).map Grid.toRows)
private def box26369_11_gram64_right : Option (Grid 12) := box26369_11_gram64_rightRows.map Grid.ofRows
private theorem box26369_11_gram64_right_eq : splitChild? row26369Orientation.signs box26369_11_gram64_run0 0 0 4 7 (-48336613357175) true = box26369_11_gram64_right := by decide +kernel

private def box26369_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram64_left.bind (run row26369Orientation.signs 23 0xa953a940a430a410a387a187a087a07490728072a832a497a387a395907492838073a982a3728271327073407140))).map Grid.toRows)
private def box26369_11_gram65_run0 : Option (Grid 12) := box26369_11_gram65_run0Rows.map Grid.ofRows
private theorem box26369_11_gram65_run0_eq : (box26369_11_gram64_left.bind (run row26369Orientation.signs 23 0xa953a940a430a410a387a187a087a07490728072a832a497a387a395907492838073a982a3728271327073407140)) = box26369_11_gram65_run0 := by decide +kernel

private theorem box26369_11_gram65_run : box26369_11_gram64_left.bind (run row26369Orientation.signs 23 0xa953a940a430a410a387a187a087a07490728072a832a497a387a395907492838073a982a3728271327073407140) = box26369_11_gram65_run0 :=
  box26369_11_gram65_run0_eq

def box26369_11_gram65 : Tree 12 := .close 23 0xa953a940a430a410a387a187a087a07490728072a832a497a387a395907492838073a982a3728271327073407140
private theorem box26369_11_gram65_checked : box26369_11_gram65.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box26369_11_gram65_run (by decide +kernel)

private def box26369_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26369_11_gram64_right.bind (run row26369Orientation.signs 14 0xa293a953a387a395a982a832a387a3959274a982a372827173407140))).map Grid.toRows)
private def box26369_11_gram66_run0 : Option (Grid 12) := box26369_11_gram66_run0Rows.map Grid.ofRows
private theorem box26369_11_gram66_run0_eq : (box26369_11_gram64_right.bind (run row26369Orientation.signs 14 0xa293a953a387a395a982a832a387a3959274a982a372827173407140)) = box26369_11_gram66_run0 := by decide +kernel

private theorem box26369_11_gram66_run : box26369_11_gram64_right.bind (run row26369Orientation.signs 14 0xa293a953a387a395a982a832a387a3959274a982a372827173407140) = box26369_11_gram66_run0 :=
  box26369_11_gram66_run0_eq

def box26369_11_gram66 : Tree 12 := .close 14 0xa293a953a387a395a982a832a387a3959274a982a372827173407140
private theorem box26369_11_gram66_checked : box26369_11_gram66.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box26369_11_gram66_run (by decide +kernel)

def box26369_11_gram64 : Tree 12 := .split 7 0x2130927442703270734071307320 4 7 (-48336613357175) box26369_11_gram65 box26369_11_gram66
private theorem box26369_11_gram64_checked : box26369_11_gram64.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram60_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram64_run box26369_11_gram64_left_eq box26369_11_gram64_right_eq box26369_11_gram65_checked box26369_11_gram66_checked

def box26369_11_gram60 : Tree 12 := .split 0 0x0 0 7 (185380471069630) box26369_11_gram61 box26369_11_gram64
private theorem box26369_11_gram60_checked : box26369_11_gram60.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram52_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram60_run box26369_11_gram60_left_eq box26369_11_gram60_right_eq box26369_11_gram61_checked box26369_11_gram64_checked

def box26369_11_gram52 : Tree 12 := .split 0 0x0 4 7 (-71177256309251) box26369_11_gram53 box26369_11_gram60
private theorem box26369_11_gram52_checked : box26369_11_gram52.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram52_run box26369_11_gram52_left_eq box26369_11_gram52_right_eq box26369_11_gram53_checked box26369_11_gram60_checked

def box26369_11_gram36 : Tree 12 := .split 0 0x0 0 7 (162539828117554) box26369_11_gram37 box26369_11_gram52
private theorem box26369_11_gram36_checked : box26369_11_gram36.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram36_run box26369_11_gram36_left_eq box26369_11_gram36_right_eq box26369_11_gram37_checked box26369_11_gram52_checked

def box26369_11_gram20 : Tree 12 := .split 0 0x0 4 7 (-116858542213403) box26369_11_gram21 box26369_11_gram36
theorem box26369_11_gram20_checked : box26369_11_gram20.checkToFrom row26369Orientation.signs (fun _ => false) box26369_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box26369_11_gram20_run box26369_11_gram20_left_eq box26369_11_gram20_right_eq box26369_11_gram21_checked box26369_11_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
