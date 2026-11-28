module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box01.Bounds

/-! # Gram checks for row 27679 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_1_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram44_left.bind (run row27679Orientation.signs 3 0x549364315431))).map Grid.toRows)
private def box27679_1_gram45_run0 : Option (Grid 12) := box27679_1_gram45_run0Rows.map Grid.ofRows
private theorem box27679_1_gram45_run0_eq : (box27679_1_gram44_left.bind (run row27679Orientation.signs 3 0x549364315431)) = box27679_1_gram45_run0 := by decide +kernel

private theorem box27679_1_gram45_run : box27679_1_gram44_left.bind (run row27679Orientation.signs 3 0x549364315431) = box27679_1_gram45_run0 :=
  box27679_1_gram45_run0_eq

private def box27679_1_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram45_run0 0 0 1 7 (-58243955641274) false).map Grid.toRows)
private def box27679_1_gram45_left : Option (Grid 12) := box27679_1_gram45_leftRows.map Grid.ofRows
private theorem box27679_1_gram45_left_eq : splitChild? row27679Orientation.signs box27679_1_gram45_run0 0 0 1 7 (-58243955641274) false = box27679_1_gram45_left := by decide +kernel

private def box27679_1_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram45_run0 0 0 1 7 (-58243955641274) true).map Grid.toRows)
private def box27679_1_gram45_right : Option (Grid 12) := box27679_1_gram45_rightRows.map Grid.ofRows
private theorem box27679_1_gram45_right_eq : splitChild? row27679Orientation.signs box27679_1_gram45_run0 0 0 1 7 (-58243955641274) true = box27679_1_gram45_right := by decide +kernel

private theorem box27679_1_gram46_run : box27679_1_gram45_left.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram45_left :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram45_left

private def box27679_1_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram45_left 0 0 3 4 (82262705639213) false).map Grid.toRows)
private def box27679_1_gram46_left : Option (Grid 12) := box27679_1_gram46_leftRows.map Grid.ofRows
private theorem box27679_1_gram46_left_eq : splitChild? row27679Orientation.signs box27679_1_gram45_left 0 0 3 4 (82262705639213) false = box27679_1_gram46_left := by decide +kernel

private def box27679_1_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram45_left 0 0 3 4 (82262705639213) true).map Grid.toRows)
private def box27679_1_gram46_right : Option (Grid 12) := box27679_1_gram46_rightRows.map Grid.ofRows
private theorem box27679_1_gram46_right_eq : splitChild? row27679Orientation.signs box27679_1_gram45_left 0 0 3 4 (82262705639213) true = box27679_1_gram46_right := by decide +kernel

private def box27679_1_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram46_left.bind (run row27679Orientation.signs 6 0x319663b4b384b64391436431))).map Grid.toRows)
private def box27679_1_gram47_run0 : Option (Grid 12) := box27679_1_gram47_run0Rows.map Grid.ofRows
private theorem box27679_1_gram47_run0_eq : (box27679_1_gram46_left.bind (run row27679Orientation.signs 6 0x319663b4b384b64391436431)) = box27679_1_gram47_run0 := by decide +kernel

private theorem box27679_1_gram47_run : box27679_1_gram46_left.bind (run row27679Orientation.signs 6 0x319663b4b384b64391436431) = box27679_1_gram47_run0 :=
  box27679_1_gram47_run0_eq

def box27679_1_gram47 : Tree 12 := .close 6 0x319663b4b384b64391436431
private theorem box27679_1_gram47_checked : box27679_1_gram47.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram46_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram47_run (by decide +kernel)

private def box27679_1_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram46_right.bind (run row27679Orientation.signs 6 0x9840b384b083914380434031))).map Grid.toRows)
private def box27679_1_gram48_run0 : Option (Grid 12) := box27679_1_gram48_run0Rows.map Grid.ofRows
private theorem box27679_1_gram48_run0_eq : (box27679_1_gram46_right.bind (run row27679Orientation.signs 6 0x9840b384b083914380434031)) = box27679_1_gram48_run0 := by decide +kernel

private theorem box27679_1_gram48_run : box27679_1_gram46_right.bind (run row27679Orientation.signs 6 0x9840b384b083914380434031) = box27679_1_gram48_run0 :=
  box27679_1_gram48_run0_eq

private def box27679_1_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram48_run0 0 0 1 7 (-80025566347091) false).map Grid.toRows)
private def box27679_1_gram48_left : Option (Grid 12) := box27679_1_gram48_leftRows.map Grid.ofRows
private theorem box27679_1_gram48_left_eq : splitChild? row27679Orientation.signs box27679_1_gram48_run0 0 0 1 7 (-80025566347091) false = box27679_1_gram48_left := by decide +kernel

private def box27679_1_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram48_run0 0 0 1 7 (-80025566347091) true).map Grid.toRows)
private def box27679_1_gram48_right : Option (Grid 12) := box27679_1_gram48_rightRows.map Grid.ofRows
private theorem box27679_1_gram48_right_eq : splitChild? row27679Orientation.signs box27679_1_gram48_run0 0 0 1 7 (-80025566347091) true = box27679_1_gram48_right := by decide +kernel

private def box27679_1_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram48_left.bind (run row27679Orientation.signs 2 0x97417541))).map Grid.toRows)
private def box27679_1_gram49_run0 : Option (Grid 12) := box27679_1_gram49_run0Rows.map Grid.ofRows
private theorem box27679_1_gram49_run0_eq : (box27679_1_gram48_left.bind (run row27679Orientation.signs 2 0x97417541)) = box27679_1_gram49_run0 := by decide +kernel

private theorem box27679_1_gram49_run : box27679_1_gram48_left.bind (run row27679Orientation.signs 2 0x97417541) = box27679_1_gram49_run0 :=
  box27679_1_gram49_run0_eq

private def box27679_1_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram49_run0 0 0 3 4 (102640047191407) false).map Grid.toRows)
private def box27679_1_gram49_left : Option (Grid 12) := box27679_1_gram49_leftRows.map Grid.ofRows
private theorem box27679_1_gram49_left_eq : splitChild? row27679Orientation.signs box27679_1_gram49_run0 0 0 3 4 (102640047191407) false = box27679_1_gram49_left := by decide +kernel

private def box27679_1_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram49_run0 0 0 3 4 (102640047191407) true).map Grid.toRows)
private def box27679_1_gram49_right : Option (Grid 12) := box27679_1_gram49_rightRows.map Grid.ofRows
private theorem box27679_1_gram49_right_eq : splitChild? row27679Orientation.signs box27679_1_gram49_run0 0 0 3 4 (102640047191407) true = box27679_1_gram49_right := by decide +kernel

private def box27679_1_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram49_left.bind (run row27679Orientation.signs 22 0xa17575a4a174a4535481a471a3b885a7a897a397a175b384b364649381937563984391437541734164315431))).map Grid.toRows)
private def box27679_1_gram50_run0 : Option (Grid 12) := box27679_1_gram50_run0Rows.map Grid.ofRows
private theorem box27679_1_gram50_run0_eq : (box27679_1_gram49_left.bind (run row27679Orientation.signs 22 0xa17575a4a174a4535481a471a3b885a7a897a397a175b384b364649381937563984391437541734164315431)) = box27679_1_gram50_run0 := by decide +kernel

private theorem box27679_1_gram50_run : box27679_1_gram49_left.bind (run row27679Orientation.signs 22 0xa17575a4a174a4535481a471a3b885a7a897a397a175b384b364649381937563984391437541734164315431) = box27679_1_gram50_run0 :=
  box27679_1_gram50_run0_eq

def box27679_1_gram50 : Tree 12 := .close 22 0xa17575a4a174a4535481a471a3b885a7a897a397a175b384b364649381937563984391437541734164315431
private theorem box27679_1_gram50_checked : box27679_1_gram50.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram49_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram50_run (by decide +kernel)

private def box27679_1_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram49_right.bind (run row27679Orientation.signs 32 0x73a573855384a35473547583a4538453854375815481a4718471534185a7a387a1758193758154819841854185ba75baa8b7a39781939843b543b781847154719841b384b184b19381937563984391437341))).map Grid.toRows)
private def box27679_1_gram51_run0 : Option (Grid 12) := box27679_1_gram51_run0Rows.map Grid.ofRows
private theorem box27679_1_gram51_run0_eq : (box27679_1_gram49_right.bind (run row27679Orientation.signs 32 0x73a573855384a35473547583a4538453854375815481a4718471534185a7a387a1758193758154819841854185ba75baa8b7a39781939843b543b781847154719841b384b184b19381937563984391437341)) = box27679_1_gram51_run0 := by decide +kernel

private def box27679_1_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram51_run0.bind (run row27679Orientation.signs 9 0x73a573855384a35473547583a45384538543))).map Grid.toRows)
private def box27679_1_gram51_run32 : Option (Grid 12) := box27679_1_gram51_run32Rows.map Grid.ofRows
private theorem box27679_1_gram51_run32_eq : (box27679_1_gram51_run0.bind (run row27679Orientation.signs 9 0x73a573855384a35473547583a45384538543)) = box27679_1_gram51_run32 := by decide +kernel

private theorem box27679_1_gram51_run : box27679_1_gram49_right.bind (run row27679Orientation.signs 41 0x73a573855384a35473547583a4538453854375815481a4718471534185a7a387a1758193758154819841854185ba75baa8b7a39781939843b543b781847154719841b384b184b19381937563984391437341) = box27679_1_gram51_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0x73a573855384a35473547583a4538453854375815481a4718471534185a7a387a1758193758154819841854185ba75baa8b7a39781939843b543b781847154719841b384b184b19381937563984391437341 box27679_1_gram51_run0_eq (box27679_1_gram51_run32_eq)

def box27679_1_gram51 : Tree 12 := .close 41 0x73a573855384a35473547583a4538453854375815481a4718471534185a7a387a1758193758154819841854185ba75baa8b7a39781939843b543b781847154719841b384b184b19381937563984391437341
private theorem box27679_1_gram51_checked : box27679_1_gram51.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram49_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram51_run (by decide +kernel)

def box27679_1_gram49 : Tree 12 := .split 2 0x97417541 3 4 (102640047191407) box27679_1_gram50 box27679_1_gram51
private theorem box27679_1_gram49_checked : box27679_1_gram49.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram48_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram49_run box27679_1_gram49_left_eq box27679_1_gram49_right_eq box27679_1_gram50_checked box27679_1_gram51_checked

private theorem box27679_1_gram52_run : box27679_1_gram48_right.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram48_right :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram48_right

private def box27679_1_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram48_right 0 0 3 4 (102640047191407) false).map Grid.toRows)
private def box27679_1_gram52_left : Option (Grid 12) := box27679_1_gram52_leftRows.map Grid.ofRows
private theorem box27679_1_gram52_left_eq : splitChild? row27679Orientation.signs box27679_1_gram48_right 0 0 3 4 (102640047191407) false = box27679_1_gram52_left := by decide +kernel

private def box27679_1_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram48_right 0 0 3 4 (102640047191407) true).map Grid.toRows)
private def box27679_1_gram52_right : Option (Grid 12) := box27679_1_gram52_rightRows.map Grid.ofRows
private theorem box27679_1_gram52_right_eq : splitChild? row27679Orientation.signs box27679_1_gram48_right 0 0 3 4 (102640047191407) true = box27679_1_gram52_right := by decide +kernel

private def box27679_1_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram52_left.bind (run row27679Orientation.signs 18 0x54838543548185baa8b7b543b781b740b140b194b384b084819398439143704154314031))).map Grid.toRows)
private def box27679_1_gram53_run0 : Option (Grid 12) := box27679_1_gram53_run0Rows.map Grid.ofRows
private theorem box27679_1_gram53_run0_eq : (box27679_1_gram52_left.bind (run row27679Orientation.signs 18 0x54838543548185baa8b7b543b781b740b140b194b384b084819398439143704154314031)) = box27679_1_gram53_run0 := by decide +kernel

private theorem box27679_1_gram53_run : box27679_1_gram52_left.bind (run row27679Orientation.signs 18 0x54838543548185baa8b7b543b781b740b140b194b384b084819398439143704154314031) = box27679_1_gram53_run0 :=
  box27679_1_gram53_run0_eq

def box27679_1_gram53 : Tree 12 := .close 18 0x54838543548185baa8b7b543b781b740b140b194b384b084819398439143704154314031
private theorem box27679_1_gram53_checked : box27679_1_gram53.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram52_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram53_run (by decide +kernel)

private def box27679_1_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram52_right.bind (run row27679Orientation.signs 32 0x765375437632548143715341327063b973855384b3547354705481937583548398537653845395438543758154817541534185bab5435481a871854185baa1b8a8b7b643b543b781b384b184b193819398439143734170414031))).map Grid.toRows)
private def box27679_1_gram54_run0 : Option (Grid 12) := box27679_1_gram54_run0Rows.map Grid.ofRows
private theorem box27679_1_gram54_run0_eq : (box27679_1_gram52_right.bind (run row27679Orientation.signs 32 0x765375437632548143715341327063b973855384b3547354705481937583548398537653845395438543758154817541534185bab5435481a871854185baa1b8a8b7b643b543b781b384b184b193819398439143734170414031)) = box27679_1_gram54_run0 := by decide +kernel

private def box27679_1_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram54_run0.bind (run row27679Orientation.signs 13 0x765375437632548143715341327063b973855384b35473547054))).map Grid.toRows)
private def box27679_1_gram54_run32 : Option (Grid 12) := box27679_1_gram54_run32Rows.map Grid.ofRows
private theorem box27679_1_gram54_run32_eq : (box27679_1_gram54_run0.bind (run row27679Orientation.signs 13 0x765375437632548143715341327063b973855384b35473547054)) = box27679_1_gram54_run32 := by decide +kernel

private theorem box27679_1_gram54_run : box27679_1_gram52_right.bind (run row27679Orientation.signs 45 0x765375437632548143715341327063b973855384b3547354705481937583548398537653845395438543758154817541534185bab5435481a871854185baa1b8a8b7b643b543b781b384b184b193819398439143734170414031) = box27679_1_gram54_run32 :=
  run_from_eq row27679Orientation.signs 32 13 0x765375437632548143715341327063b973855384b3547354705481937583548398537653845395438543758154817541534185bab5435481a871854185baa1b8a8b7b643b543b781b384b184b193819398439143734170414031 box27679_1_gram54_run0_eq (box27679_1_gram54_run32_eq)

def box27679_1_gram54 : Tree 12 := .close 45 0x765375437632548143715341327063b973855384b3547354705481937583548398537653845395438543758154817541534185bab5435481a871854185baa1b8a8b7b643b543b781b384b184b193819398439143734170414031
private theorem box27679_1_gram54_checked : box27679_1_gram54.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram52_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram54_run (by decide +kernel)

def box27679_1_gram52 : Tree 12 := .split 0 0x0 3 4 (102640047191407) box27679_1_gram53 box27679_1_gram54
private theorem box27679_1_gram52_checked : box27679_1_gram52.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram48_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram52_run box27679_1_gram52_left_eq box27679_1_gram52_right_eq box27679_1_gram53_checked box27679_1_gram54_checked

def box27679_1_gram48 : Tree 12 := .split 6 0x9840b384b083914380434031 1 7 (-80025566347091) box27679_1_gram49 box27679_1_gram52
private theorem box27679_1_gram48_checked : box27679_1_gram48.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram46_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram48_run box27679_1_gram48_left_eq box27679_1_gram48_right_eq box27679_1_gram49_checked box27679_1_gram52_checked

def box27679_1_gram46 : Tree 12 := .split 0 0x0 3 4 (82262705639213) box27679_1_gram47 box27679_1_gram48
private theorem box27679_1_gram46_checked : box27679_1_gram46.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram45_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram46_run box27679_1_gram46_left_eq box27679_1_gram46_right_eq box27679_1_gram47_checked box27679_1_gram48_checked

private theorem box27679_1_gram55_run : box27679_1_gram45_right.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram45_right :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram45_right

private def box27679_1_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram45_right 0 0 3 4 (82262705639213) false).map Grid.toRows)
private def box27679_1_gram55_left : Option (Grid 12) := box27679_1_gram55_leftRows.map Grid.ofRows
private theorem box27679_1_gram55_left_eq : splitChild? row27679Orientation.signs box27679_1_gram45_right 0 0 3 4 (82262705639213) false = box27679_1_gram55_left := by decide +kernel

private def box27679_1_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram45_right 0 0 3 4 (82262705639213) true).map Grid.toRows)
private def box27679_1_gram55_right : Option (Grid 12) := box27679_1_gram55_rightRows.map Grid.ofRows
private theorem box27679_1_gram55_right_eq : splitChild? row27679Orientation.signs box27679_1_gram45_right 0 0 3 4 (82262705639213) true = box27679_1_gram55_right := by decide +kernel

private def box27679_1_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram55_left.bind (run row27679Orientation.signs 6 0x319663b4b384b64391436431))).map Grid.toRows)
private def box27679_1_gram56_run0 : Option (Grid 12) := box27679_1_gram56_run0Rows.map Grid.ofRows
private theorem box27679_1_gram56_run0_eq : (box27679_1_gram55_left.bind (run row27679Orientation.signs 6 0x319663b4b384b64391436431)) = box27679_1_gram56_run0 := by decide +kernel

private theorem box27679_1_gram56_run : box27679_1_gram55_left.bind (run row27679Orientation.signs 6 0x319663b4b384b64391436431) = box27679_1_gram56_run0 :=
  box27679_1_gram56_run0_eq

def box27679_1_gram56 : Tree 12 := .close 6 0x319663b4b384b64391436431
private theorem box27679_1_gram56_checked : box27679_1_gram56.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram55_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram56_run (by decide +kernel)

private def box27679_1_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram55_right.bind (run row27679Orientation.signs 11 0x9840b740b140b094b084b08391438043504370414031))).map Grid.toRows)
private def box27679_1_gram57_run0 : Option (Grid 12) := box27679_1_gram57_run0Rows.map Grid.ofRows
private theorem box27679_1_gram57_run0_eq : (box27679_1_gram55_right.bind (run row27679Orientation.signs 11 0x9840b740b140b094b084b08391438043504370414031)) = box27679_1_gram57_run0 := by decide +kernel

private theorem box27679_1_gram57_run : box27679_1_gram55_right.bind (run row27679Orientation.signs 11 0x9840b740b140b094b084b08391438043504370414031) = box27679_1_gram57_run0 :=
  box27679_1_gram57_run0_eq

private def box27679_1_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram57_run0 0 0 1 7 (-36462344935457) false).map Grid.toRows)
private def box27679_1_gram57_left : Option (Grid 12) := box27679_1_gram57_leftRows.map Grid.ofRows
private theorem box27679_1_gram57_left_eq : splitChild? row27679Orientation.signs box27679_1_gram57_run0 0 0 1 7 (-36462344935457) false = box27679_1_gram57_left := by decide +kernel

private def box27679_1_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram57_run0 0 0 1 7 (-36462344935457) true).map Grid.toRows)
private def box27679_1_gram57_right : Option (Grid 12) := box27679_1_gram57_rightRows.map Grid.ofRows
private theorem box27679_1_gram57_right_eq : splitChild? row27679Orientation.signs box27679_1_gram57_run0 0 0 1 7 (-36462344935457) true = box27679_1_gram57_right := by decide +kernel

private theorem box27679_1_gram58_run : box27679_1_gram57_left.bind (run row27679Orientation.signs 0 0x0) = box27679_1_gram57_left :=
  run_from_zero row27679Orientation.signs 0 box27679_1_gram57_left

private def box27679_1_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram57_left 0 0 3 4 (102640047191407) false).map Grid.toRows)
private def box27679_1_gram58_left : Option (Grid 12) := box27679_1_gram58_leftRows.map Grid.ofRows
private theorem box27679_1_gram58_left_eq : splitChild? row27679Orientation.signs box27679_1_gram57_left 0 0 3 4 (102640047191407) false = box27679_1_gram58_left := by decide +kernel

private def box27679_1_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_1_gram57_left 0 0 3 4 (102640047191407) true).map Grid.toRows)
private def box27679_1_gram58_right : Option (Grid 12) := box27679_1_gram58_rightRows.map Grid.ofRows
private theorem box27679_1_gram58_right_eq : splitChild? row27679Orientation.signs box27679_1_gram57_left 0 0 3 4 (102640047191407) true = box27679_1_gram58_right := by decide +kernel

private def box27679_1_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram58_left.bind (run row27679Orientation.signs 15 0x76207610607270627681608186b9819361939843b6439143804370414031))).map Grid.toRows)
private def box27679_1_gram59_run0 : Option (Grid 12) := box27679_1_gram59_run0Rows.map Grid.ofRows
private theorem box27679_1_gram59_run0_eq : (box27679_1_gram58_left.bind (run row27679Orientation.signs 15 0x76207610607270627681608186b9819361939843b6439143804370414031)) = box27679_1_gram59_run0 := by decide +kernel

private theorem box27679_1_gram59_run : box27679_1_gram58_left.bind (run row27679Orientation.signs 15 0x76207610607270627681608186b9819361939843b6439143804370414031) = box27679_1_gram59_run0 :=
  box27679_1_gram59_run0_eq

def box27679_1_gram59 : Tree 12 := .close 15 0x76207610607270627681608186b9819361939843b6439143804370414031
private theorem box27679_1_gram59_checked : box27679_1_gram59.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram58_left = true :=
  Tree.checkToFrom_close_eq box27679_1_gram59_run (by decide +kernel)

private def box27679_1_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram58_right.bind (run row27679Orientation.signs 32 0x4063645360727681548170818051534185ba86b961945084819398536453b643b543854360435481a871847185baa8b7b543b78195719741b384819398439143))).map Grid.toRows)
private def box27679_1_gram60_run0 : Option (Grid 12) := box27679_1_gram60_run0Rows.map Grid.ofRows
private theorem box27679_1_gram60_run0_eq : (box27679_1_gram58_right.bind (run row27679Orientation.signs 32 0x4063645360727681548170818051534185ba86b961945084819398536453b643b543854360435481a871847185baa8b7b543b78195719741b384819398439143)) = box27679_1_gram60_run0 := by decide +kernel

private theorem box27679_1_gram60_run : box27679_1_gram58_right.bind (run row27679Orientation.signs 32 0x4063645360727681548170818051534185ba86b961945084819398536453b643b543854360435481a871847185baa8b7b543b78195719741b384819398439143) = box27679_1_gram60_run0 :=
  box27679_1_gram60_run0_eq

def box27679_1_gram60 : Tree 12 := .close 32 0x4063645360727681548170818051534185ba86b961945084819398536453b643b543854360435481a871847185baa8b7b543b78195719741b384819398439143
private theorem box27679_1_gram60_checked : box27679_1_gram60.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram58_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram60_run (by decide +kernel)

def box27679_1_gram58 : Tree 12 := .split 0 0x0 3 4 (102640047191407) box27679_1_gram59 box27679_1_gram60
private theorem box27679_1_gram58_checked : box27679_1_gram58.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram57_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram58_run box27679_1_gram58_left_eq box27679_1_gram58_right_eq box27679_1_gram59_checked box27679_1_gram60_checked

private def box27679_1_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_1_gram57_right.bind (run row27679Orientation.signs 30 0x95419580548091809840851085ba50a9a9b8a0877081a871a0519841b54184318031a8b7a187a8b4b184a174817481938043b7819571a47184715471))).map Grid.toRows)
private def box27679_1_gram61_run0 : Option (Grid 12) := box27679_1_gram61_run0Rows.map Grid.ofRows
private theorem box27679_1_gram61_run0_eq : (box27679_1_gram57_right.bind (run row27679Orientation.signs 30 0x95419580548091809840851085ba50a9a9b8a0877081a871a0519841b54184318031a8b7a187a8b4b184a174817481938043b7819571a47184715471)) = box27679_1_gram61_run0 := by decide +kernel

private theorem box27679_1_gram61_run : box27679_1_gram57_right.bind (run row27679Orientation.signs 30 0x95419580548091809840851085ba50a9a9b8a0877081a871a0519841b54184318031a8b7a187a8b4b184a174817481938043b7819571a47184715471) = box27679_1_gram61_run0 :=
  box27679_1_gram61_run0_eq

def box27679_1_gram61 : Tree 12 := .close 30 0x95419580548091809840851085ba50a9a9b8a0877081a871a0519841b54184318031a8b7a187a8b4b184a174817481938043b7819571a47184715471
private theorem box27679_1_gram61_checked : box27679_1_gram61.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram57_right = true :=
  Tree.checkToFrom_close_eq box27679_1_gram61_run (by decide +kernel)

def box27679_1_gram57 : Tree 12 := .split 11 0x9840b740b140b094b084b08391438043504370414031 1 7 (-36462344935457) box27679_1_gram58 box27679_1_gram61
private theorem box27679_1_gram57_checked : box27679_1_gram57.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram55_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram57_run box27679_1_gram57_left_eq box27679_1_gram57_right_eq box27679_1_gram58_checked box27679_1_gram61_checked

def box27679_1_gram55 : Tree 12 := .split 0 0x0 3 4 (82262705639213) box27679_1_gram56 box27679_1_gram57
private theorem box27679_1_gram55_checked : box27679_1_gram55.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram45_right = true :=
  Tree.checkToFrom_split_eq box27679_1_gram55_run box27679_1_gram55_left_eq box27679_1_gram55_right_eq box27679_1_gram56_checked box27679_1_gram57_checked

def box27679_1_gram45 : Tree 12 := .split 3 0x549364315431 1 7 (-58243955641274) box27679_1_gram46 box27679_1_gram55
theorem box27679_1_gram45_checked : box27679_1_gram45.checkToFrom row27679Orientation.signs (fun _ => false) box27679_1_gram44_left = true :=
  Tree.checkToFrom_split_eq box27679_1_gram45_run box27679_1_gram45_left_eq box27679_1_gram45_right_eq box27679_1_gram46_checked box27679_1_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
