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
private def box27679_10_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram219_right.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031))).map Grid.toRows)
private def box27679_10_gram235_run0 : Option (Grid 12) := box27679_10_gram235_run0Rows.map Grid.ofRows
private theorem box27679_10_gram235_run0_eq : (box27679_10_gram219_right.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031)) = box27679_10_gram235_run0 := by decide +kernel

private theorem box27679_10_gram235_run : box27679_10_gram219_right.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031) = box27679_10_gram235_run0 :=
  box27679_10_gram235_run0_eq

private def box27679_10_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram235_run0 0 0 1 7 (-42963172597808) false).map Grid.toRows)
private def box27679_10_gram235_left : Option (Grid 12) := box27679_10_gram235_leftRows.map Grid.ofRows
private theorem box27679_10_gram235_left_eq : splitChild? row27679Orientation.signs box27679_10_gram235_run0 0 0 1 7 (-42963172597808) false = box27679_10_gram235_left := by decide +kernel

private def box27679_10_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram235_run0 0 0 1 7 (-42963172597808) true).map Grid.toRows)
private def box27679_10_gram235_right : Option (Grid 12) := box27679_10_gram235_rightRows.map Grid.ofRows
private theorem box27679_10_gram235_right_eq : splitChild? row27679Orientation.signs box27679_10_gram235_run0 0 0 1 7 (-42963172597808) true = box27679_10_gram235_right := by decide +kernel

private def box27679_10_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram235_left.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_10_gram236_run0 : Option (Grid 12) := box27679_10_gram236_run0Rows.map Grid.ofRows
private theorem box27679_10_gram236_run0_eq : (box27679_10_gram235_left.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_10_gram236_run0 := by decide +kernel

private theorem box27679_10_gram236_run : box27679_10_gram235_left.bind (run row27679Orientation.signs 2 0x70317341) = box27679_10_gram236_run0 :=
  box27679_10_gram236_run0_eq

private def box27679_10_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram236_run0 0 0 3 4 (156392964869026) false).map Grid.toRows)
private def box27679_10_gram236_left : Option (Grid 12) := box27679_10_gram236_leftRows.map Grid.ofRows
private theorem box27679_10_gram236_left_eq : splitChild? row27679Orientation.signs box27679_10_gram236_run0 0 0 3 4 (156392964869026) false = box27679_10_gram236_left := by decide +kernel

private def box27679_10_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram236_run0 0 0 3 4 (156392964869026) true).map Grid.toRows)
private def box27679_10_gram236_right : Option (Grid 12) := box27679_10_gram236_rightRows.map Grid.ofRows
private theorem box27679_10_gram236_right_eq : splitChild? row27679Orientation.signs box27679_10_gram236_run0 0 0 3 4 (156392964869026) true = box27679_10_gram236_right := by decide +kernel

private def box27679_10_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram236_left.bind (run row27679Orientation.signs 14 0xa174a490a187a8b7a074a091b781b184819376539843914390434031))).map Grid.toRows)
private def box27679_10_gram237_run0 : Option (Grid 12) := box27679_10_gram237_run0Rows.map Grid.ofRows
private theorem box27679_10_gram237_run0_eq : (box27679_10_gram236_left.bind (run row27679Orientation.signs 14 0xa174a490a187a8b7a074a091b781b184819376539843914390434031)) = box27679_10_gram237_run0 := by decide +kernel

private theorem box27679_10_gram237_run : box27679_10_gram236_left.bind (run row27679Orientation.signs 14 0xa174a490a187a8b7a074a091b781b184819376539843914390434031) = box27679_10_gram237_run0 :=
  box27679_10_gram237_run0_eq

private def box27679_10_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram237_run0 0 0 1 7 (-52241899464587) false).map Grid.toRows)
private def box27679_10_gram237_left : Option (Grid 12) := box27679_10_gram237_leftRows.map Grid.ofRows
private theorem box27679_10_gram237_left_eq : splitChild? row27679Orientation.signs box27679_10_gram237_run0 0 0 1 7 (-52241899464587) false = box27679_10_gram237_left := by decide +kernel

private def box27679_10_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram237_run0 0 0 1 7 (-52241899464587) true).map Grid.toRows)
private def box27679_10_gram237_right : Option (Grid 12) := box27679_10_gram237_rightRows.map Grid.ofRows
private theorem box27679_10_gram237_right_eq : splitChild? row27679Orientation.signs box27679_10_gram237_run0 0 0 1 7 (-52241899464587) true = box27679_10_gram237_right := by decide +kernel

private def box27679_10_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram237_left.bind (run row27679Orientation.signs 17 0xa187a871a8b4a174a4715341a4903270a397a097a187a08780735471974173417041))).map Grid.toRows)
private def box27679_10_gram238_run0 : Option (Grid 12) := box27679_10_gram238_run0Rows.map Grid.ofRows
private theorem box27679_10_gram238_run0_eq : (box27679_10_gram237_left.bind (run row27679Orientation.signs 17 0xa187a871a8b4a174a4715341a4903270a397a097a187a08780735471974173417041)) = box27679_10_gram238_run0 := by decide +kernel

private theorem box27679_10_gram238_run : box27679_10_gram237_left.bind (run row27679Orientation.signs 17 0xa187a871a8b4a174a4715341a4903270a397a097a187a08780735471974173417041) = box27679_10_gram238_run0 :=
  box27679_10_gram238_run0_eq

private def box27679_10_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram238_run0 0 0 3 4 (151479796653951) false).map Grid.toRows)
private def box27679_10_gram238_left : Option (Grid 12) := box27679_10_gram238_leftRows.map Grid.ofRows
private theorem box27679_10_gram238_left_eq : splitChild? row27679Orientation.signs box27679_10_gram238_run0 0 0 3 4 (151479796653951) false = box27679_10_gram238_left := by decide +kernel

private def box27679_10_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram238_run0 0 0 3 4 (151479796653951) true).map Grid.toRows)
private def box27679_10_gram238_right : Option (Grid 12) := box27679_10_gram238_rightRows.map Grid.ofRows
private theorem box27679_10_gram238_right_eq : splitChild? row27679Orientation.signs box27679_10_gram238_run0 0 0 3 4 (151479796653951) true = box27679_10_gram238_right := by decide +kernel

private def box27679_10_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram238_left.bind (run row27679Orientation.signs 26 0x10636043607276536371534161a575a3a673647154715341a365a67361737563763254713270a397a38775637632734170414031))).map Grid.toRows)
private def box27679_10_gram239_run0 : Option (Grid 12) := box27679_10_gram239_run0Rows.map Grid.ofRows
private theorem box27679_10_gram239_run0_eq : (box27679_10_gram238_left.bind (run row27679Orientation.signs 26 0x10636043607276536371534161a575a3a673647154715341a365a67361737563763254713270a397a38775637632734170414031)) = box27679_10_gram239_run0 := by decide +kernel

private theorem box27679_10_gram239_run : box27679_10_gram238_left.bind (run row27679Orientation.signs 26 0x10636043607276536371534161a575a3a673647154715341a365a67361737563763254713270a397a38775637632734170414031) = box27679_10_gram239_run0 :=
  box27679_10_gram239_run0_eq

def box27679_10_gram239 : Tree 12 := .close 26 0x10636043607276536371534161a575a3a673647154715341a365a67361737563763254713270a397a38775637632734170414031
private theorem box27679_10_gram239_checked : box27679_10_gram239.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram238_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram239_run (by decide +kernel)

private def box27679_10_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram238_right.bind (run row27679Orientation.signs 32 0x70626091763160b961a5a673b671a341a490a09761a5a175b08475a36173756376329741a341327084a7a087a365a67391439043804360727632a471a3417341534170414031))).map Grid.toRows)
private def box27679_10_gram240_run0 : Option (Grid 12) := box27679_10_gram240_run0Rows.map Grid.ofRows
private theorem box27679_10_gram240_run0_eq : (box27679_10_gram238_right.bind (run row27679Orientation.signs 32 0x70626091763160b961a5a673b671a341a490a09761a5a175b08475a36173756376329741a341327084a7a087a365a67391439043804360727632a471a3417341534170414031)) = box27679_10_gram240_run0 := by decide +kernel

private def box27679_10_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram240_run0.bind (run row27679Orientation.signs 3 0x706260917631))).map Grid.toRows)
private def box27679_10_gram240_run32 : Option (Grid 12) := box27679_10_gram240_run32Rows.map Grid.ofRows
private theorem box27679_10_gram240_run32_eq : (box27679_10_gram240_run0.bind (run row27679Orientation.signs 3 0x706260917631)) = box27679_10_gram240_run32 := by decide +kernel

private theorem box27679_10_gram240_run : box27679_10_gram238_right.bind (run row27679Orientation.signs 35 0x70626091763160b961a5a673b671a341a490a09761a5a175b08475a36173756376329741a341327084a7a087a365a67391439043804360727632a471a3417341534170414031) = box27679_10_gram240_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x70626091763160b961a5a673b671a341a490a09761a5a175b08475a36173756376329741a341327084a7a087a365a67391439043804360727632a471a3417341534170414031 box27679_10_gram240_run0_eq (box27679_10_gram240_run32_eq)

def box27679_10_gram240 : Tree 12 := .close 35 0x70626091763160b961a5a673b671a341a490a09761a5a175b08475a36173756376329741a341327084a7a087a365a67391439043804360727632a471a3417341534170414031
private theorem box27679_10_gram240_checked : box27679_10_gram240.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram238_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram240_run (by decide +kernel)

def box27679_10_gram238 : Tree 12 := .split 17 0xa187a871a8b4a174a4715341a4903270a397a097a187a08780735471974173417041 3 4 (151479796653951) box27679_10_gram239 box27679_10_gram240
private theorem box27679_10_gram238_checked : box27679_10_gram238.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram237_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram238_run box27679_10_gram238_left_eq box27679_10_gram238_right_eq box27679_10_gram239_checked box27679_10_gram240_checked

private def box27679_10_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram237_right.bind (run row27679Orientation.signs 32 0x1063607260a961a5a6736173a65376537632a341a187a39575a3a971a871a471a3415341a4903270a397a097a187a087a8b4a1749571a47154719741734170417031))).map Grid.toRows)
private def box27679_10_gram241_run0 : Option (Grid 12) := box27679_10_gram241_run0Rows.map Grid.ofRows
private theorem box27679_10_gram241_run0_eq : (box27679_10_gram237_right.bind (run row27679Orientation.signs 32 0x1063607260a961a5a6736173a65376537632a341a187a39575a3a971a871a471a3415341a4903270a397a097a187a087a8b4a1749571a47154719741734170417031)) = box27679_10_gram241_run0 := by decide +kernel

private def box27679_10_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram241_run0.bind (run row27679Orientation.signs 1 0x1063))).map Grid.toRows)
private def box27679_10_gram241_run32 : Option (Grid 12) := box27679_10_gram241_run32Rows.map Grid.ofRows
private theorem box27679_10_gram241_run32_eq : (box27679_10_gram241_run0.bind (run row27679Orientation.signs 1 0x1063)) = box27679_10_gram241_run32 := by decide +kernel

private theorem box27679_10_gram241_run : box27679_10_gram237_right.bind (run row27679Orientation.signs 33 0x1063607260a961a5a6736173a65376537632a341a187a39575a3a971a871a471a3415341a4903270a397a097a187a087a8b4a1749571a47154719741734170417031) = box27679_10_gram241_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x1063607260a961a5a6736173a65376537632a341a187a39575a3a971a871a471a3415341a4903270a397a097a187a087a8b4a1749571a47154719741734170417031 box27679_10_gram241_run0_eq (box27679_10_gram241_run32_eq)

def box27679_10_gram241 : Tree 12 := .close 33 0x1063607260a961a5a6736173a65376537632a341a187a39575a3a971a871a471a3415341a4903270a397a097a187a087a8b4a1749571a47154719741734170417031
private theorem box27679_10_gram241_checked : box27679_10_gram241.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram237_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram241_run (by decide +kernel)

def box27679_10_gram237 : Tree 12 := .split 14 0xa174a490a187a8b7a074a091b781b184819376539843914390434031 1 7 (-52241899464587) box27679_10_gram238 box27679_10_gram241
private theorem box27679_10_gram237_checked : box27679_10_gram237.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram236_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram237_run box27679_10_gram237_left_eq box27679_10_gram237_right_eq box27679_10_gram238_checked box27679_10_gram241_checked

private def box27679_10_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram236_right.bind (run row27679Orientation.signs 32 0x21303210a187a087a175a07475a3a3415341a4902130a8b7a187a087a1752173b781a47154713270a3977094b184a074974197317031914084308193984391439043804373414031))).map Grid.toRows)
private def box27679_10_gram242_run0 : Option (Grid 12) := box27679_10_gram242_run0Rows.map Grid.ofRows
private theorem box27679_10_gram242_run0_eq : (box27679_10_gram236_right.bind (run row27679Orientation.signs 32 0x21303210a187a087a175a07475a3a3415341a4902130a8b7a187a087a1752173b781a47154713270a3977094b184a074974197317031914084308193984391439043804373414031)) = box27679_10_gram242_run0 := by decide +kernel

private def box27679_10_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram242_run0.bind (run row27679Orientation.signs 4 0x21303210a187a087))).map Grid.toRows)
private def box27679_10_gram242_run32 : Option (Grid 12) := box27679_10_gram242_run32Rows.map Grid.ofRows
private theorem box27679_10_gram242_run32_eq : (box27679_10_gram242_run0.bind (run row27679Orientation.signs 4 0x21303210a187a087)) = box27679_10_gram242_run32 := by decide +kernel

private theorem box27679_10_gram242_run : box27679_10_gram236_right.bind (run row27679Orientation.signs 36 0x21303210a187a087a175a07475a3a3415341a4902130a8b7a187a087a1752173b781a47154713270a3977094b184a074974197317031914084308193984391439043804373414031) = box27679_10_gram242_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0x21303210a187a087a175a07475a3a3415341a4902130a8b7a187a087a1752173b781a47154713270a3977094b184a074974197317031914084308193984391439043804373414031 box27679_10_gram242_run0_eq (box27679_10_gram242_run32_eq)

private def box27679_10_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram242_run32 0 0 1 7 (-52241899464587) false).map Grid.toRows)
private def box27679_10_gram242_left : Option (Grid 12) := box27679_10_gram242_leftRows.map Grid.ofRows
private theorem box27679_10_gram242_left_eq : splitChild? row27679Orientation.signs box27679_10_gram242_run32 0 0 1 7 (-52241899464587) false = box27679_10_gram242_left := by decide +kernel

private def box27679_10_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram242_run32 0 0 1 7 (-52241899464587) true).map Grid.toRows)
private def box27679_10_gram242_right : Option (Grid 12) := box27679_10_gram242_rightRows.map Grid.ofRows
private theorem box27679_10_gram242_right_eq : splitChild? row27679Orientation.signs box27679_10_gram242_run32 0 0 1 7 (-52241899464587) true = box27679_10_gram242_right := by decide +kernel

private def box27679_10_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram242_left.bind (run row27679Orientation.signs 30 0x70627631603161a5a67361737632a3413210a365a165a673617321737632a471a3415341327021303210a397a1872173a871a4715471974173417041))).map Grid.toRows)
private def box27679_10_gram243_run0 : Option (Grid 12) := box27679_10_gram243_run0Rows.map Grid.ofRows
private theorem box27679_10_gram243_run0_eq : (box27679_10_gram242_left.bind (run row27679Orientation.signs 30 0x70627631603161a5a67361737632a3413210a365a165a673617321737632a471a3415341327021303210a397a1872173a871a4715471974173417041)) = box27679_10_gram243_run0 := by decide +kernel

private theorem box27679_10_gram243_run : box27679_10_gram242_left.bind (run row27679Orientation.signs 30 0x70627631603161a5a67361737632a3413210a365a165a673617321737632a471a3415341327021303210a397a1872173a871a4715471974173417041) = box27679_10_gram243_run0 :=
  box27679_10_gram243_run0_eq

def box27679_10_gram243 : Tree 12 := .close 30 0x70627631603161a5a67361737632a3413210a365a165a673617321737632a471a3415341327021303210a397a1872173a871a4715471974173417041
private theorem box27679_10_gram243_checked : box27679_10_gram243.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram242_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram243_run (by decide +kernel)

private def box27679_10_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram242_right.bind (run row27679Orientation.signs 20 0x716575a361737632a34153413210a397a187a1742173a871a4715471974173419731a49021303210))).map Grid.toRows)
private def box27679_10_gram244_run0 : Option (Grid 12) := box27679_10_gram244_run0Rows.map Grid.ofRows
private theorem box27679_10_gram244_run0_eq : (box27679_10_gram242_right.bind (run row27679Orientation.signs 20 0x716575a361737632a34153413210a397a187a1742173a871a4715471974173419731a49021303210)) = box27679_10_gram244_run0 := by decide +kernel

private theorem box27679_10_gram244_run : box27679_10_gram242_right.bind (run row27679Orientation.signs 20 0x716575a361737632a34153413210a397a187a1742173a871a4715471974173419731a49021303210) = box27679_10_gram244_run0 :=
  box27679_10_gram244_run0_eq

def box27679_10_gram244 : Tree 12 := .close 20 0x716575a361737632a34153413210a397a187a1742173a871a4715471974173419731a49021303210
private theorem box27679_10_gram244_checked : box27679_10_gram244.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram242_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram244_run (by decide +kernel)

def box27679_10_gram242 : Tree 12 := .split 36 0x21303210a187a087a175a07475a3a3415341a4902130a8b7a187a087a1752173b781a47154713270a3977094b184a074974197317031914084308193984391439043804373414031 1 7 (-52241899464587) box27679_10_gram243 box27679_10_gram244
private theorem box27679_10_gram242_checked : box27679_10_gram242.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram236_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram242_run box27679_10_gram242_left_eq box27679_10_gram242_right_eq box27679_10_gram243_checked box27679_10_gram244_checked

def box27679_10_gram236 : Tree 12 := .split 2 0x70317341 3 4 (156392964869026) box27679_10_gram237 box27679_10_gram242
private theorem box27679_10_gram236_checked : box27679_10_gram236.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram235_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram236_run box27679_10_gram236_left_eq box27679_10_gram236_right_eq box27679_10_gram237_checked box27679_10_gram242_checked

private def box27679_10_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram235_right.bind (run row27679Orientation.signs 32 0x31203265527321737581857153418531321085baa8b75493b573217375a1b7815341327021303210a187a8b47094b384b174a1748174a4715471974173419731))).map Grid.toRows)
private def box27679_10_gram245_run0 : Option (Grid 12) := box27679_10_gram245_run0Rows.map Grid.ofRows
private theorem box27679_10_gram245_run0_eq : (box27679_10_gram235_right.bind (run row27679Orientation.signs 32 0x31203265527321737581857153418531321085baa8b75493b573217375a1b7815341327021303210a187a8b47094b384b174a1748174a4715471974173419731)) = box27679_10_gram245_run0 := by decide +kernel

private theorem box27679_10_gram245_run : box27679_10_gram235_right.bind (run row27679Orientation.signs 32 0x31203265527321737581857153418531321085baa8b75493b573217375a1b7815341327021303210a187a8b47094b384b174a1748174a4715471974173419731) = box27679_10_gram245_run0 :=
  box27679_10_gram245_run0_eq

def box27679_10_gram245 : Tree 12 := .close 32 0x31203265527321737581857153418531321085baa8b75493b573217375a1b7815341327021303210a187a8b47094b384b174a1748174a4715471974173419731
private theorem box27679_10_gram245_checked : box27679_10_gram245.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram235_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram245_run (by decide +kernel)

def box27679_10_gram235 : Tree 12 := .split 8 0xa187a8b7b781b741b193914390434031 1 7 (-42963172597808) box27679_10_gram236 box27679_10_gram245
theorem box27679_10_gram235_checked : box27679_10_gram235.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram219_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram235_run box27679_10_gram235_left_eq box27679_10_gram235_right_eq box27679_10_gram236_checked box27679_10_gram245_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
