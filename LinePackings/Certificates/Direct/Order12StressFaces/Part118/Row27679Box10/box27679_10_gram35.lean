module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

/-! # Gram checks for row 27679 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_10_gram35_run : box27679_10_gram15_right.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram15_right :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram15_right

private def box27679_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram15_right 0 0 3 4 (91510121394203) false).map Grid.toRows)
private def box27679_10_gram35_left : Option (Grid 12) := box27679_10_gram35_leftRows.map Grid.ofRows
private theorem box27679_10_gram35_left_eq : splitChild? row27679Orientation.signs box27679_10_gram15_right 0 0 3 4 (91510121394203) false = box27679_10_gram35_left := by decide +kernel

private def box27679_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram15_right 0 0 3 4 (91510121394203) true).map Grid.toRows)
private def box27679_10_gram35_right : Option (Grid 12) := box27679_10_gram35_rightRows.map Grid.ofRows
private theorem box27679_10_gram35_right_eq : splitChild? row27679Orientation.signs box27679_10_gram15_right 0 0 3 4 (91510121394203) true = box27679_10_gram35_right := by decide +kernel

private def box27679_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram35_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431))).map Grid.toRows)
private def box27679_10_gram36_run0 : Option (Grid 12) := box27679_10_gram36_run0Rows.map Grid.ofRows
private theorem box27679_10_gram36_run0_eq : (box27679_10_gram35_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431)) = box27679_10_gram36_run0 := by decide +kernel

private theorem box27679_10_gram36_run : box27679_10_gram35_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431) = box27679_10_gram36_run0 :=
  box27679_10_gram36_run0_eq

def box27679_10_gram36 : Tree 12 := .close 7 0x319663b46194b384b64391436431
private theorem box27679_10_gram36_checked : box27679_10_gram36.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram36_run (by decide +kernel)

private def box27679_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram35_right.bind (run row27679Orientation.signs 2 0xb3649143))).map Grid.toRows)
private def box27679_10_gram37_run0 : Option (Grid 12) := box27679_10_gram37_run0Rows.map Grid.ofRows
private theorem box27679_10_gram37_run0_eq : (box27679_10_gram35_right.bind (run row27679Orientation.signs 2 0xb3649143)) = box27679_10_gram37_run0 := by decide +kernel

private theorem box27679_10_gram37_run : box27679_10_gram35_right.bind (run row27679Orientation.signs 2 0xb3649143) = box27679_10_gram37_run0 :=
  box27679_10_gram37_run0_eq

private def box27679_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram37_run0 0 0 1 7 (-42963172597808) false).map Grid.toRows)
private def box27679_10_gram37_left : Option (Grid 12) := box27679_10_gram37_leftRows.map Grid.ofRows
private theorem box27679_10_gram37_left_eq : splitChild? row27679Orientation.signs box27679_10_gram37_run0 0 0 1 7 (-42963172597808) false = box27679_10_gram37_left := by decide +kernel

private def box27679_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram37_run0 0 0 1 7 (-42963172597808) true).map Grid.toRows)
private def box27679_10_gram37_right : Option (Grid 12) := box27679_10_gram37_rightRows.map Grid.ofRows
private theorem box27679_10_gram37_right_eq : splitChild? row27679Orientation.signs box27679_10_gram37_run0 0 0 1 7 (-42963172597808) true = box27679_10_gram37_right := by decide +kernel

private theorem box27679_10_gram38_run : box27679_10_gram37_left.bind (run row27679Orientation.signs 0 0x0) = box27679_10_gram37_left :=
  run_from_zero row27679Orientation.signs 0 box27679_10_gram37_left

private def box27679_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram37_left 0 0 3 4 (109212038486390) false).map Grid.toRows)
private def box27679_10_gram38_left : Option (Grid 12) := box27679_10_gram38_leftRows.map Grid.ofRows
private theorem box27679_10_gram38_left_eq : splitChild? row27679Orientation.signs box27679_10_gram37_left 0 0 3 4 (109212038486390) false = box27679_10_gram38_left := by decide +kernel

private def box27679_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram37_left 0 0 3 4 (109212038486390) true).map Grid.toRows)
private def box27679_10_gram38_right : Option (Grid 12) := box27679_10_gram38_rightRows.map Grid.ofRows
private theorem box27679_10_gram38_right_eq : splitChild? row27679Orientation.signs box27679_10_gram37_left 0 0 3 4 (109212038486390) true = box27679_10_gram38_right := by decide +kernel

private def box27679_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram38_left.bind (run row27679Orientation.signs 32 0x7062768170816081805185ba86b9a8b76194649381939853b78185ba63b9a8b7b596b59381939843b6435043b7819571974175419840b740b19661946094b384b084b36464935493b193b0839143804364314031))).map Grid.toRows)
private def box27679_10_gram39_run0 : Option (Grid 12) := box27679_10_gram39_run0Rows.map Grid.ofRows
private theorem box27679_10_gram39_run0_eq : (box27679_10_gram38_left.bind (run row27679Orientation.signs 32 0x7062768170816081805185ba86b9a8b76194649381939853b78185ba63b9a8b7b596b59381939843b6435043b7819571974175419840b740b19661946094b384b084b36464935493b193b0839143804364314031)) = box27679_10_gram39_run0 := by decide +kernel

private def box27679_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram39_run0.bind (run row27679Orientation.signs 10 0x7062768170816081805185ba86b9a8b761946493))).map Grid.toRows)
private def box27679_10_gram39_run32 : Option (Grid 12) := box27679_10_gram39_run32Rows.map Grid.ofRows
private theorem box27679_10_gram39_run32_eq : (box27679_10_gram39_run0.bind (run row27679Orientation.signs 10 0x7062768170816081805185ba86b9a8b761946493)) = box27679_10_gram39_run32 := by decide +kernel

private theorem box27679_10_gram39_run : box27679_10_gram38_left.bind (run row27679Orientation.signs 42 0x7062768170816081805185ba86b9a8b76194649381939853b78185ba63b9a8b7b596b59381939843b6435043b7819571974175419840b740b19661946094b384b084b36464935493b193b0839143804364314031) = box27679_10_gram39_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0x7062768170816081805185ba86b9a8b76194649381939853b78185ba63b9a8b7b596b59381939843b6435043b7819571974175419840b740b19661946094b384b084b36464935493b193b0839143804364314031 box27679_10_gram39_run0_eq (box27679_10_gram39_run32_eq)

def box27679_10_gram39 : Tree 12 := .close 42 0x7062768170816081805185ba86b9a8b76194649381939853b78185ba63b9a8b7b596b59381939843b6435043b7819571974175419840b740b19661946094b384b084b36464935493b193b0839143804364314031
private theorem box27679_10_gram39_checked : box27679_10_gram39.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram39_run (by decide +kernel)

private def box27679_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram38_right.bind (run row27679Orientation.signs 9 0xa8b7b781b741b193b3849143904350434031))).map Grid.toRows)
private def box27679_10_gram40_run0 : Option (Grid 12) := box27679_10_gram40_run0Rows.map Grid.ofRows
private theorem box27679_10_gram40_run0_eq : (box27679_10_gram38_right.bind (run row27679Orientation.signs 9 0xa8b7b781b741b193b3849143904350434031)) = box27679_10_gram40_run0 := by decide +kernel

private theorem box27679_10_gram40_run : box27679_10_gram38_right.bind (run row27679Orientation.signs 9 0xa8b7b781b741b193b3849143904350434031) = box27679_10_gram40_run0 :=
  box27679_10_gram40_run0_eq

private def box27679_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram40_run0 0 0 1 7 (-52241899464587) false).map Grid.toRows)
private def box27679_10_gram40_left : Option (Grid 12) := box27679_10_gram40_leftRows.map Grid.ofRows
private theorem box27679_10_gram40_left_eq : splitChild? row27679Orientation.signs box27679_10_gram40_run0 0 0 1 7 (-52241899464587) false = box27679_10_gram40_left := by decide +kernel

private def box27679_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram40_run0 0 0 1 7 (-52241899464587) true).map Grid.toRows)
private def box27679_10_gram40_right : Option (Grid 12) := box27679_10_gram40_rightRows.map Grid.ofRows
private theorem box27679_10_gram40_right_eq : splitChild? row27679Orientation.signs box27679_10_gram40_run0 0 0 1 7 (-52241899464587) true = box27679_10_gram40_right := by decide +kernel

private def box27679_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram40_left.bind (run row27679Orientation.signs 27 0xa387a187a8b4a471a187a8b4a471a187a8b4a471a187a8b4a471a187a8b4a471a187a8b4a471a051a397a187a1757563957197417341))).map Grid.toRows)
private def box27679_10_gram41_run0 : Option (Grid 12) := box27679_10_gram41_run0Rows.map Grid.ofRows
private theorem box27679_10_gram41_run0_eq : (box27679_10_gram40_left.bind (run row27679Orientation.signs 27 0xa387a187a8b4a471a187a8b4a471a187a8b4a471a187a8b4a471a187a8b4a471a187a8b4a471a051a397a187a1757563957197417341)) = box27679_10_gram41_run0 := by decide +kernel

private theorem box27679_10_gram41_run : box27679_10_gram40_left.bind (run row27679Orientation.signs 27 0xa387a187a8b4a471a187a8b4a471a187a8b4a471a187a8b4a471a187a8b4a471a187a8b4a471a051a397a187a1757563957197417341) = box27679_10_gram41_run0 :=
  box27679_10_gram41_run0_eq

private def box27679_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram41_run0 0 0 3 4 (118062997032484) false).map Grid.toRows)
private def box27679_10_gram41_left : Option (Grid 12) := box27679_10_gram41_leftRows.map Grid.ofRows
private theorem box27679_10_gram41_left_eq : splitChild? row27679Orientation.signs box27679_10_gram41_run0 0 0 3 4 (118062997032484) false = box27679_10_gram41_left := by decide +kernel

private def box27679_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram41_run0 0 0 3 4 (118062997032484) true).map Grid.toRows)
private def box27679_10_gram41_right : Option (Grid 12) := box27679_10_gram41_rightRows.map Grid.ofRows
private theorem box27679_10_gram41_right_eq : splitChild? row27679Orientation.signs box27679_10_gram41_run0 0 0 3 4 (118062997032484) true = box27679_10_gram41_right := by decide +kernel

private def box27679_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram41_left.bind (run row27679Orientation.signs 32 0x861086b99853984380436072768185ba86b9b5a984a761a5a695a174b59381939843b643a971a871957197417031a490a8409840a187a087a095b36464939143814390438043a9717341704164314031))).map Grid.toRows)
private def box27679_10_gram42_run0 : Option (Grid 12) := box27679_10_gram42_run0Rows.map Grid.ofRows
private theorem box27679_10_gram42_run0_eq : (box27679_10_gram41_left.bind (run row27679Orientation.signs 32 0x861086b99853984380436072768185ba86b9b5a984a761a5a695a174b59381939843b643a971a871957197417031a490a8409840a187a087a095b36464939143814390438043a9717341704164314031)) = box27679_10_gram42_run0 := by decide +kernel

private def box27679_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram42_run0.bind (run row27679Orientation.signs 8 0x861086b99853984380436072768185ba))).map Grid.toRows)
private def box27679_10_gram42_run32 : Option (Grid 12) := box27679_10_gram42_run32Rows.map Grid.ofRows
private theorem box27679_10_gram42_run32_eq : (box27679_10_gram42_run0.bind (run row27679Orientation.signs 8 0x861086b99853984380436072768185ba)) = box27679_10_gram42_run32 := by decide +kernel

private theorem box27679_10_gram42_run : box27679_10_gram41_left.bind (run row27679Orientation.signs 40 0x861086b99853984380436072768185ba86b9b5a984a761a5a695a174b59381939843b643a971a871957197417031a490a8409840a187a087a095b36464939143814390438043a9717341704164314031) = box27679_10_gram42_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0x861086b99853984380436072768185ba86b9b5a984a761a5a695a174b59381939843b643a971a871957197417031a490a8409840a187a087a095b36464939143814390438043a9717341704164314031 box27679_10_gram42_run0_eq (box27679_10_gram42_run32_eq)

def box27679_10_gram42 : Tree 12 := .close 40 0x861086b99853984380436072768185ba86b9b5a984a761a5a695a174b59381939843b643a971a871957197417031a490a8409840a187a087a095b36464939143814390438043a9717341704164314031
private theorem box27679_10_gram42_checked : box27679_10_gram42.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram42_run (by decide +kernel)

private def box27679_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram41_right.bind (run row27679Orientation.signs 32 0x106360727681608186b961a58695a1748193984380438471a49084a7a1878193a6539843a043a490984084a7a387a087a695a0958043a971a87195718571974190317031a490a187a087a095a175a8b475a381738073b643914390438043a971a471734170414031))).map Grid.toRows)
private def box27679_10_gram43_run0 : Option (Grid 12) := box27679_10_gram43_run0Rows.map Grid.ofRows
private theorem box27679_10_gram43_run0_eq : (box27679_10_gram41_right.bind (run row27679Orientation.signs 32 0x106360727681608186b961a58695a1748193984380438471a49084a7a1878193a6539843a043a490984084a7a387a087a695a0958043a971a87195718571974190317031a490a187a087a095a175a8b475a381738073b643914390438043a971a471734170414031)) = box27679_10_gram43_run0 := by decide +kernel

private def box27679_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram43_run0.bind (run row27679Orientation.signs 20 0x106360727681608186b961a58695a1748193984380438471a49084a7a1878193a6539843a043a490))).map Grid.toRows)
private def box27679_10_gram43_run32 : Option (Grid 12) := box27679_10_gram43_run32Rows.map Grid.ofRows
private theorem box27679_10_gram43_run32_eq : (box27679_10_gram43_run0.bind (run row27679Orientation.signs 20 0x106360727681608186b961a58695a1748193984380438471a49084a7a1878193a6539843a043a490)) = box27679_10_gram43_run32 := by decide +kernel

private theorem box27679_10_gram43_run : box27679_10_gram41_right.bind (run row27679Orientation.signs 52 0x106360727681608186b961a58695a1748193984380438471a49084a7a1878193a6539843a043a490984084a7a387a087a695a0958043a971a87195718571974190317031a490a187a087a095a175a8b475a381738073b643914390438043a971a471734170414031) = box27679_10_gram43_run32 :=
  run_from_eq row27679Orientation.signs 32 20 0x106360727681608186b961a58695a1748193984380438471a49084a7a1878193a6539843a043a490984084a7a387a087a695a0958043a971a87195718571974190317031a490a187a087a095a175a8b475a381738073b643914390438043a971a471734170414031 box27679_10_gram43_run0_eq (box27679_10_gram43_run32_eq)

def box27679_10_gram43 : Tree 12 := .close 52 0x106360727681608186b961a58695a1748193984380438471a49084a7a1878193a6539843a043a490984084a7a387a087a695a0958043a971a87195718571974190317031a490a187a087a095a175a8b475a381738073b643914390438043a971a471734170414031
private theorem box27679_10_gram43_checked : box27679_10_gram43.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram43_run (by decide +kernel)

def box27679_10_gram41 : Tree 12 := .split 27 0xa387a187a8b4a471a187a8b4a471a187a8b4a471a187a8b4a471a187a8b4a471a187a8b4a471a051a397a187a1757563957197417341 3 4 (118062997032484) box27679_10_gram42 box27679_10_gram43
private theorem box27679_10_gram41_checked : box27679_10_gram41.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram41_run box27679_10_gram41_left_eq box27679_10_gram41_right_eq box27679_10_gram42_checked box27679_10_gram43_checked

private def box27679_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram40_right.bind (run row27679Orientation.signs 26 0x50435471a05184a7a17575a3a471a490a091a051a387a187a395a175b781a9717031a8b7a397a187b174b7819571974175417341))).map Grid.toRows)
private def box27679_10_gram44_run0 : Option (Grid 12) := box27679_10_gram44_run0Rows.map Grid.ofRows
private theorem box27679_10_gram44_run0_eq : (box27679_10_gram40_right.bind (run row27679Orientation.signs 26 0x50435471a05184a7a17575a3a471a490a091a051a387a187a395a175b781a9717031a8b7a397a187b174b7819571974175417341)) = box27679_10_gram44_run0 := by decide +kernel

private theorem box27679_10_gram44_run : box27679_10_gram40_right.bind (run row27679Orientation.signs 26 0x50435471a05184a7a17575a3a471a490a091a051a387a187a395a175b781a9717031a8b7a397a187b174b7819571974175417341) = box27679_10_gram44_run0 :=
  box27679_10_gram44_run0_eq

private def box27679_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram44_run0 0 0 3 4 (118062997032484) false).map Grid.toRows)
private def box27679_10_gram44_left : Option (Grid 12) := box27679_10_gram44_leftRows.map Grid.ofRows
private theorem box27679_10_gram44_left_eq : splitChild? row27679Orientation.signs box27679_10_gram44_run0 0 0 3 4 (118062997032484) false = box27679_10_gram44_left := by decide +kernel

private def box27679_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram44_run0 0 0 3 4 (118062997032484) true).map Grid.toRows)
private def box27679_10_gram44_right : Option (Grid 12) := box27679_10_gram44_rightRows.map Grid.ofRows
private theorem box27679_10_gram44_right_eq : splitChild? row27679Orientation.signs box27679_10_gram44_run0 0 0 3 4 (118062997032484) true = box27679_10_gram44_right := by decide +kernel

private def box27679_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram44_left.bind (run row27679Orientation.signs 18 0x706276816081867186b961a5a69581939843804398719571847197417653b64391438143))).map Grid.toRows)
private def box27679_10_gram45_run0 : Option (Grid 12) := box27679_10_gram45_run0Rows.map Grid.ofRows
private theorem box27679_10_gram45_run0_eq : (box27679_10_gram44_left.bind (run row27679Orientation.signs 18 0x706276816081867186b961a5a69581939843804398719571847197417653b64391438143)) = box27679_10_gram45_run0 := by decide +kernel

private theorem box27679_10_gram45_run : box27679_10_gram44_left.bind (run row27679Orientation.signs 18 0x706276816081867186b961a5a69581939843804398719571847197417653b64391438143) = box27679_10_gram45_run0 :=
  box27679_10_gram45_run0_eq

def box27679_10_gram45 : Tree 12 := .close 18 0x706276816081867186b961a5a69581939843804398719571847197417653b64391438143
private theorem box27679_10_gram45_checked : box27679_10_gram45.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram45_run (by decide +kernel)

private def box27679_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram44_right.bind (run row27679Orientation.signs 32 0x861086b960a981749853984380436072768185ba86b9b5a984a761a5a695a19381939853a65386539843b643a971b571957197417031a490984085ba84a7a387a087a39575a36493b193914390438043a871b5718571a0517341534170414031a490a940))).map Grid.toRows)
private def box27679_10_gram46_run0 : Option (Grid 12) := box27679_10_gram46_run0Rows.map Grid.ofRows
private theorem box27679_10_gram46_run0_eq : (box27679_10_gram44_right.bind (run row27679Orientation.signs 32 0x861086b960a981749853984380436072768185ba86b9b5a984a761a5a695a19381939853a65386539843b643a971b571957197417031a490984085ba84a7a387a087a39575a36493b193914390438043a871b5718571a0517341534170414031a490a940)) = box27679_10_gram46_run0 := by decide +kernel

private def box27679_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram46_run0.bind (run row27679Orientation.signs 18 0x861086b960a981749853984380436072768185ba86b9b5a984a761a5a695a19381939853))).map Grid.toRows)
private def box27679_10_gram46_run32 : Option (Grid 12) := box27679_10_gram46_run32Rows.map Grid.ofRows
private theorem box27679_10_gram46_run32_eq : (box27679_10_gram46_run0.bind (run row27679Orientation.signs 18 0x861086b960a981749853984380436072768185ba86b9b5a984a761a5a695a19381939853)) = box27679_10_gram46_run32 := by decide +kernel

private theorem box27679_10_gram46_run : box27679_10_gram44_right.bind (run row27679Orientation.signs 50 0x861086b960a981749853984380436072768185ba86b9b5a984a761a5a695a19381939853a65386539843b643a971b571957197417031a490984085ba84a7a387a087a39575a36493b193914390438043a871b5718571a0517341534170414031a490a940) = box27679_10_gram46_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0x861086b960a981749853984380436072768185ba86b9b5a984a761a5a695a19381939853a65386539843b643a971b571957197417031a490984085ba84a7a387a087a39575a36493b193914390438043a871b5718571a0517341534170414031a490a940 box27679_10_gram46_run0_eq (box27679_10_gram46_run32_eq)

def box27679_10_gram46 : Tree 12 := .close 50 0x861086b960a981749853984380436072768185ba86b9b5a984a761a5a695a19381939853a65386539843b643a971b571957197417031a490984085ba84a7a387a087a39575a36493b193914390438043a871b5718571a0517341534170414031a490a940
private theorem box27679_10_gram46_checked : box27679_10_gram46.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram46_run (by decide +kernel)

def box27679_10_gram44 : Tree 12 := .split 26 0x50435471a05184a7a17575a3a471a490a091a051a387a187a395a175b781a9717031a8b7a397a187b174b7819571974175417341 3 4 (118062997032484) box27679_10_gram45 box27679_10_gram46
private theorem box27679_10_gram44_checked : box27679_10_gram44.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram44_run box27679_10_gram44_left_eq box27679_10_gram44_right_eq box27679_10_gram45_checked box27679_10_gram46_checked

def box27679_10_gram40 : Tree 12 := .split 9 0xa8b7b781b741b193b3849143904350434031 1 7 (-52241899464587) box27679_10_gram41 box27679_10_gram44
private theorem box27679_10_gram40_checked : box27679_10_gram40.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram40_run box27679_10_gram40_left_eq box27679_10_gram40_right_eq box27679_10_gram41_checked box27679_10_gram44_checked

def box27679_10_gram38 : Tree 12 := .split 0 0x0 3 4 (109212038486390) box27679_10_gram39 box27679_10_gram40
private theorem box27679_10_gram38_checked : box27679_10_gram38.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram38_run box27679_10_gram38_left_eq box27679_10_gram38_right_eq box27679_10_gram39_checked box27679_10_gram40_checked

private def box27679_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram37_right.bind (run row27679Orientation.signs 32 0x7385a471a051805185baa175b083b57185718051504375815481857185bab571a8b7b1a775a1b781a187a8b4b184b193a471847182718541a187a8b4b384b174a1748174a471847154717341))).map Grid.toRows)
private def box27679_10_gram47_run0 : Option (Grid 12) := box27679_10_gram47_run0Rows.map Grid.ofRows
private theorem box27679_10_gram47_run0_eq : (box27679_10_gram37_right.bind (run row27679Orientation.signs 32 0x7385a471a051805185baa175b083b57185718051504375815481857185bab571a8b7b1a775a1b781a187a8b4b184b193a471847182718541a187a8b4b384b174a1748174a471847154717341)) = box27679_10_gram47_run0 := by decide +kernel

private def box27679_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram47_run0.bind (run row27679Orientation.signs 6 0x7385a471a051805185baa175))).map Grid.toRows)
private def box27679_10_gram47_run32 : Option (Grid 12) := box27679_10_gram47_run32Rows.map Grid.ofRows
private theorem box27679_10_gram47_run32_eq : (box27679_10_gram47_run0.bind (run row27679Orientation.signs 6 0x7385a471a051805185baa175)) = box27679_10_gram47_run32 := by decide +kernel

private theorem box27679_10_gram47_run : box27679_10_gram37_right.bind (run row27679Orientation.signs 38 0x7385a471a051805185baa175b083b57185718051504375815481857185bab571a8b7b1a775a1b781a187a8b4b184b193a471847182718541a187a8b4b384b174a1748174a471847154717341) = box27679_10_gram47_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0x7385a471a051805185baa175b083b57185718051504375815481857185bab571a8b7b1a775a1b781a187a8b4b184b193a471847182718541a187a8b4b384b174a1748174a471847154717341 box27679_10_gram47_run0_eq (box27679_10_gram47_run32_eq)

private def box27679_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram47_run32 0 0 3 4 (109212038486390) false).map Grid.toRows)
private def box27679_10_gram47_left : Option (Grid 12) := box27679_10_gram47_leftRows.map Grid.ofRows
private theorem box27679_10_gram47_left_eq : splitChild? row27679Orientation.signs box27679_10_gram47_run32 0 0 3 4 (109212038486390) false = box27679_10_gram47_left := by decide +kernel

private def box27679_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram47_run32 0 0 3 4 (109212038486390) true).map Grid.toRows)
private def box27679_10_gram47_right : Option (Grid 12) := box27679_10_gram47_rightRows.map Grid.ofRows
private theorem box27679_10_gram47_right_eq : splitChild? row27679Orientation.signs box27679_10_gram47_run32 0 0 3 4 (109212038486390) true = box27679_10_gram47_right := by decide +kernel

private def box27679_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram47_left.bind (run row27679Orientation.signs 32 0x10b8b1a781a7a187b176718580b46194a174b06464938193985398436043607276b1b78175816471954170317621a49021808270984063b9b1a7a187a08773856194b3845384b084b364649370837653b643854391438143904380437341704164314031))).map Grid.toRows)
private def box27679_10_gram48_run0 : Option (Grid 12) := box27679_10_gram48_run0Rows.map Grid.ofRows
private theorem box27679_10_gram48_run0_eq : (box27679_10_gram47_left.bind (run row27679Orientation.signs 32 0x10b8b1a781a7a187b176718580b46194a174b06464938193985398436043607276b1b78175816471954170317621a49021808270984063b9b1a7a187a08773856194b3845384b084b364649370837653b643854391438143904380437341704164314031)) = box27679_10_gram48_run0 := by decide +kernel

private def box27679_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram48_run0.bind (run row27679Orientation.signs 18 0x10b8b1a781a7a187b176718580b46194a174b06464938193985398436043607276b1b781))).map Grid.toRows)
private def box27679_10_gram48_run32 : Option (Grid 12) := box27679_10_gram48_run32Rows.map Grid.ofRows
private theorem box27679_10_gram48_run32_eq : (box27679_10_gram48_run0.bind (run row27679Orientation.signs 18 0x10b8b1a781a7a187b176718580b46194a174b06464938193985398436043607276b1b781)) = box27679_10_gram48_run32 := by decide +kernel

private theorem box27679_10_gram48_run : box27679_10_gram47_left.bind (run row27679Orientation.signs 50 0x10b8b1a781a7a187b176718580b46194a174b06464938193985398436043607276b1b78175816471954170317621a49021808270984063b9b1a7a187a08773856194b3845384b084b364649370837653b643854391438143904380437341704164314031) = box27679_10_gram48_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0x10b8b1a781a7a187b176718580b46194a174b06464938193985398436043607276b1b78175816471954170317621a49021808270984063b9b1a7a187a08773856194b3845384b084b364649370837653b643854391438143904380437341704164314031 box27679_10_gram48_run0_eq (box27679_10_gram48_run32_eq)

def box27679_10_gram48 : Tree 12 := .close 50 0x10b8b1a781a7a187b176718580b46194a174b06464938193985398436043607276b1b78175816471954170317621a49021808270984063b9b1a7a187a08773856194b3845384b084b364649370837653b643854391438143904380437341704164314031
private theorem box27679_10_gram48_checked : box27679_10_gram48.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram48_run (by decide +kernel)

private def box27679_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram47_right.bind (run row27679Orientation.signs 32 0x406360727062768170818031813086b9648598539843b64380319840817480436043805185bab5a984a78174504354819571a490a94084a797a1a05197415031a490648564936193865391439043504353414031))).map Grid.toRows)
private def box27679_10_gram49_run0 : Option (Grid 12) := box27679_10_gram49_run0Rows.map Grid.ofRows
private theorem box27679_10_gram49_run0_eq : (box27679_10_gram47_right.bind (run row27679Orientation.signs 32 0x406360727062768170818031813086b9648598539843b64380319840817480436043805185bab5a984a78174504354819571a490a94084a797a1a05197415031a490648564936193865391439043504353414031)) = box27679_10_gram49_run0 := by decide +kernel

private def box27679_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram49_run0.bind (run row27679Orientation.signs 10 0x406360727062768170818031813086b964859853))).map Grid.toRows)
private def box27679_10_gram49_run32 : Option (Grid 12) := box27679_10_gram49_run32Rows.map Grid.ofRows
private theorem box27679_10_gram49_run32_eq : (box27679_10_gram49_run0.bind (run row27679Orientation.signs 10 0x406360727062768170818031813086b964859853)) = box27679_10_gram49_run32 := by decide +kernel

private theorem box27679_10_gram49_run : box27679_10_gram47_right.bind (run row27679Orientation.signs 42 0x406360727062768170818031813086b9648598539843b64380319840817480436043805185bab5a984a78174504354819571a490a94084a797a1a05197415031a490648564936193865391439043504353414031) = box27679_10_gram49_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0x406360727062768170818031813086b9648598539843b64380319840817480436043805185bab5a984a78174504354819571a490a94084a797a1a05197415031a490648564936193865391439043504353414031 box27679_10_gram49_run0_eq (box27679_10_gram49_run32_eq)

def box27679_10_gram49 : Tree 12 := .close 42 0x406360727062768170818031813086b9648598539843b64380319840817480436043805185bab5a984a78174504354819571a490a94084a797a1a05197415031a490648564936193865391439043504353414031
private theorem box27679_10_gram49_checked : box27679_10_gram49.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram49_run (by decide +kernel)

def box27679_10_gram47 : Tree 12 := .split 38 0x7385a471a051805185baa175b083b57185718051504375815481857185bab571a8b7b1a775a1b781a187a8b4b184b193a471847182718541a187a8b4b384b174a1748174a471847154717341 3 4 (109212038486390) box27679_10_gram48 box27679_10_gram49
private theorem box27679_10_gram47_checked : box27679_10_gram47.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram47_run box27679_10_gram47_left_eq box27679_10_gram47_right_eq box27679_10_gram48_checked box27679_10_gram49_checked

def box27679_10_gram37 : Tree 12 := .split 2 0xb3649143 1 7 (-42963172597808) box27679_10_gram38 box27679_10_gram47
private theorem box27679_10_gram37_checked : box27679_10_gram37.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram37_run box27679_10_gram37_left_eq box27679_10_gram37_right_eq box27679_10_gram38_checked box27679_10_gram47_checked

def box27679_10_gram35 : Tree 12 := .split 0 0x0 3 4 (91510121394203) box27679_10_gram36 box27679_10_gram37
theorem box27679_10_gram35_checked : box27679_10_gram35.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram35_run box27679_10_gram35_left_eq box27679_10_gram35_right_eq box27679_10_gram36_checked box27679_10_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
