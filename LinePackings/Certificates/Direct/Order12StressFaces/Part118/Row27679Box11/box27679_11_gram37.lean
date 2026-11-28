module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

/-! # Gram checks for row 27679 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_11_gram37_run : box27679_11_gram15_right.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram15_right :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram15_right

private def box27679_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram15_right 0 0 3 4 (93047422955997) false).map Grid.toRows)
private def box27679_11_gram37_left : Option (Grid 12) := box27679_11_gram37_leftRows.map Grid.ofRows
private theorem box27679_11_gram37_left_eq : splitChild? row27679Orientation.signs box27679_11_gram15_right 0 0 3 4 (93047422955997) false = box27679_11_gram37_left := by decide +kernel

private def box27679_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram15_right 0 0 3 4 (93047422955997) true).map Grid.toRows)
private def box27679_11_gram37_right : Option (Grid 12) := box27679_11_gram37_rightRows.map Grid.ofRows
private theorem box27679_11_gram37_right_eq : splitChild? row27679Orientation.signs box27679_11_gram15_right 0 0 3 4 (93047422955997) true = box27679_11_gram37_right := by decide +kernel

private def box27679_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram37_left.bind (run row27679Orientation.signs 3 0x419591435431))).map Grid.toRows)
private def box27679_11_gram38_run0 : Option (Grid 12) := box27679_11_gram38_run0Rows.map Grid.ofRows
private theorem box27679_11_gram38_run0_eq : (box27679_11_gram37_left.bind (run row27679Orientation.signs 3 0x419591435431)) = box27679_11_gram38_run0 := by decide +kernel

private theorem box27679_11_gram38_run : box27679_11_gram37_left.bind (run row27679Orientation.signs 3 0x419591435431) = box27679_11_gram38_run0 :=
  box27679_11_gram38_run0_eq

def box27679_11_gram38 : Tree 12 := .close 3 0x419591435431
private theorem box27679_11_gram38_checked : box27679_11_gram38.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram38_run (by decide +kernel)

private def box27679_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram37_right.bind (run row27679Orientation.signs 4 0xb193b36464939143))).map Grid.toRows)
private def box27679_11_gram39_run0 : Option (Grid 12) := box27679_11_gram39_run0Rows.map Grid.ofRows
private theorem box27679_11_gram39_run0_eq : (box27679_11_gram37_right.bind (run row27679Orientation.signs 4 0xb193b36464939143)) = box27679_11_gram39_run0 := by decide +kernel

private theorem box27679_11_gram39_run : box27679_11_gram37_right.bind (run row27679Orientation.signs 4 0xb193b36464939143) = box27679_11_gram39_run0 :=
  box27679_11_gram39_run0_eq

private def box27679_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram39_run0 0 0 1 7 (-43655630713225) false).map Grid.toRows)
private def box27679_11_gram39_left : Option (Grid 12) := box27679_11_gram39_leftRows.map Grid.ofRows
private theorem box27679_11_gram39_left_eq : splitChild? row27679Orientation.signs box27679_11_gram39_run0 0 0 1 7 (-43655630713225) false = box27679_11_gram39_left := by decide +kernel

private def box27679_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram39_run0 0 0 1 7 (-43655630713225) true).map Grid.toRows)
private def box27679_11_gram39_right : Option (Grid 12) := box27679_11_gram39_rightRows.map Grid.ofRows
private theorem box27679_11_gram39_right_eq : splitChild? row27679Orientation.signs box27679_11_gram39_run0 0 0 1 7 (-43655630713225) true = box27679_11_gram39_right := by decide +kernel

private theorem box27679_11_gram40_run : box27679_11_gram39_left.bind (run row27679Orientation.signs 0 0x0) = box27679_11_gram39_left :=
  run_from_zero row27679Orientation.signs 0 box27679_11_gram39_left

private def box27679_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram39_left 0 0 3 4 (109943829159339) false).map Grid.toRows)
private def box27679_11_gram40_left : Option (Grid 12) := box27679_11_gram40_leftRows.map Grid.ofRows
private theorem box27679_11_gram40_left_eq : splitChild? row27679Orientation.signs box27679_11_gram39_left 0 0 3 4 (109943829159339) false = box27679_11_gram40_left := by decide +kernel

private def box27679_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram39_left 0 0 3 4 (109943829159339) true).map Grid.toRows)
private def box27679_11_gram40_right : Option (Grid 12) := box27679_11_gram40_rightRows.map Grid.ofRows
private theorem box27679_11_gram40_right_eq : splitChild? row27679Orientation.signs box27679_11_gram39_left 0 0 3 4 (109943829159339) true = box27679_11_gram40_right := by decide +kernel

private def box27679_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram40_left.bind (run row27679Orientation.signs 32 0x706276816081705186b9619481939853758185baa8b7b596b59381939843b6438543b78195719741754153419840b7408510b196b384b084b36464935493b1936193b08391438043504364314031))).map Grid.toRows)
private def box27679_11_gram41_run0 : Option (Grid 12) := box27679_11_gram41_run0Rows.map Grid.ofRows
private theorem box27679_11_gram41_run0_eq : (box27679_11_gram40_left.bind (run row27679Orientation.signs 32 0x706276816081705186b9619481939853758185baa8b7b596b59381939843b6438543b78195719741754153419840b7408510b196b384b084b36464935493b1936193b08391438043504364314031)) = box27679_11_gram41_run0 := by decide +kernel

private def box27679_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram41_run0.bind (run row27679Orientation.signs 7 0x706276816081705186b961948193))).map Grid.toRows)
private def box27679_11_gram41_run32 : Option (Grid 12) := box27679_11_gram41_run32Rows.map Grid.ofRows
private theorem box27679_11_gram41_run32_eq : (box27679_11_gram41_run0.bind (run row27679Orientation.signs 7 0x706276816081705186b961948193)) = box27679_11_gram41_run32 := by decide +kernel

private theorem box27679_11_gram41_run : box27679_11_gram40_left.bind (run row27679Orientation.signs 39 0x706276816081705186b9619481939853758185baa8b7b596b59381939843b6438543b78195719741754153419840b7408510b196b384b084b36464935493b1936193b08391438043504364314031) = box27679_11_gram41_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x706276816081705186b9619481939853758185baa8b7b596b59381939843b6438543b78195719741754153419840b7408510b196b384b084b36464935493b1936193b08391438043504364314031 box27679_11_gram41_run0_eq (box27679_11_gram41_run32_eq)

def box27679_11_gram41 : Tree 12 := .close 39 0x706276816081705186b9619481939853758185baa8b7b596b59381939843b6438543b78195719741754153419840b7408510b196b384b084b36464935493b1936193b08391438043504364314031
private theorem box27679_11_gram41_checked : box27679_11_gram41.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram41_run (by decide +kernel)

private def box27679_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram40_right.bind (run row27679Orientation.signs 10 0xa8b7b193b781b741b384b1939143904350434031))).map Grid.toRows)
private def box27679_11_gram42_run0 : Option (Grid 12) := box27679_11_gram42_run0Rows.map Grid.ofRows
private theorem box27679_11_gram42_run0_eq : (box27679_11_gram40_right.bind (run row27679Orientation.signs 10 0xa8b7b193b781b741b384b1939143904350434031)) = box27679_11_gram42_run0 := by decide +kernel

private theorem box27679_11_gram42_run : box27679_11_gram40_right.bind (run row27679Orientation.signs 10 0xa8b7b193b781b741b384b1939143904350434031) = box27679_11_gram42_run0 :=
  box27679_11_gram42_run0_eq

private def box27679_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram42_run0 0 0 1 7 (-52735460867288) false).map Grid.toRows)
private def box27679_11_gram42_left : Option (Grid 12) := box27679_11_gram42_leftRows.map Grid.ofRows
private theorem box27679_11_gram42_left_eq : splitChild? row27679Orientation.signs box27679_11_gram42_run0 0 0 1 7 (-52735460867288) false = box27679_11_gram42_left := by decide +kernel

private def box27679_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram42_run0 0 0 1 7 (-52735460867288) true).map Grid.toRows)
private def box27679_11_gram42_right : Option (Grid 12) := box27679_11_gram42_rightRows.map Grid.ofRows
private theorem box27679_11_gram42_right_eq : splitChild? row27679Orientation.signs box27679_11_gram42_run0 0 0 1 7 (-52735460867288) true = box27679_11_gram42_right := by decide +kernel

private def box27679_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram42_left.bind (run row27679Orientation.signs 13 0xa387a187a8b4a471a0517031a397a187a1759571974175417341))).map Grid.toRows)
private def box27679_11_gram43_run0 : Option (Grid 12) := box27679_11_gram43_run0Rows.map Grid.ofRows
private theorem box27679_11_gram43_run0_eq : (box27679_11_gram42_left.bind (run row27679Orientation.signs 13 0xa387a187a8b4a471a0517031a397a187a1759571974175417341)) = box27679_11_gram43_run0 := by decide +kernel

private theorem box27679_11_gram43_run : box27679_11_gram42_left.bind (run row27679Orientation.signs 13 0xa387a187a8b4a471a0517031a397a187a1759571974175417341) = box27679_11_gram43_run0 :=
  box27679_11_gram43_run0_eq

private def box27679_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram43_run0 0 0 3 4 (118392032261010) false).map Grid.toRows)
private def box27679_11_gram43_left : Option (Grid 12) := box27679_11_gram43_leftRows.map Grid.ofRows
private theorem box27679_11_gram43_left_eq : splitChild? row27679Orientation.signs box27679_11_gram43_run0 0 0 3 4 (118392032261010) false = box27679_11_gram43_left := by decide +kernel

private def box27679_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram43_run0 0 0 3 4 (118392032261010) true).map Grid.toRows)
private def box27679_11_gram43_right : Option (Grid 12) := box27679_11_gram43_rightRows.map Grid.ofRows
private theorem box27679_11_gram43_right_eq : splitChild? row27679Orientation.signs box27679_11_gram43_run0 0 0 3 4 (118392032261010) true = box27679_11_gram43_right := by decide +kernel

private def box27679_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram43_left.bind (run row27679Orientation.signs 32 0x861086b99853984380436072768185ba86b9b5a984a761a5a695b593a1938193a9539843a971a871957197417031a4909840a397a387a087a095a175a8b4b36475a3649381737563b643914390438043a971a4717341704164314031))).map Grid.toRows)
private def box27679_11_gram44_run0 : Option (Grid 12) := box27679_11_gram44_run0Rows.map Grid.ofRows
private theorem box27679_11_gram44_run0_eq : (box27679_11_gram43_left.bind (run row27679Orientation.signs 32 0x861086b99853984380436072768185ba86b9b5a984a761a5a695b593a1938193a9539843a971a871957197417031a4909840a397a387a087a095a175a8b4b36475a3649381737563b643914390438043a971a4717341704164314031)) = box27679_11_gram44_run0 := by decide +kernel

private def box27679_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram44_run0.bind (run row27679Orientation.signs 14 0x861086b99853984380436072768185ba86b9b5a984a761a5a695b593))).map Grid.toRows)
private def box27679_11_gram44_run32 : Option (Grid 12) := box27679_11_gram44_run32Rows.map Grid.ofRows
private theorem box27679_11_gram44_run32_eq : (box27679_11_gram44_run0.bind (run row27679Orientation.signs 14 0x861086b99853984380436072768185ba86b9b5a984a761a5a695b593)) = box27679_11_gram44_run32 := by decide +kernel

private theorem box27679_11_gram44_run : box27679_11_gram43_left.bind (run row27679Orientation.signs 46 0x861086b99853984380436072768185ba86b9b5a984a761a5a695b593a1938193a9539843a971a871957197417031a4909840a397a387a087a095a175a8b4b36475a3649381737563b643914390438043a971a4717341704164314031) = box27679_11_gram44_run32 :=
  run_from_eq row27679Orientation.signs 32 14 0x861086b99853984380436072768185ba86b9b5a984a761a5a695b593a1938193a9539843a971a871957197417031a4909840a397a387a087a095a175a8b4b36475a3649381737563b643914390438043a971a4717341704164314031 box27679_11_gram44_run0_eq (box27679_11_gram44_run32_eq)

def box27679_11_gram44 : Tree 12 := .close 46 0x861086b99853984380436072768185ba86b9b5a984a761a5a695b593a1938193a9539843a971a871957197417031a4909840a397a387a087a095a175a8b4b36475a3649381737563b643914390438043a971a4717341704164314031
private theorem box27679_11_gram44_checked : box27679_11_gram44.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram44_run (by decide +kernel)

private def box27679_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram43_right.bind (run row27679Orientation.signs 32 0x706276816081618086b981939843804360727681847186b984a761a5a1938193a95386539843a490984084a7a387a695a395a095a043a091a971a8719571857197417031a490a387a087a095a17575a38073b6439143904380436043a971734170414031))).map Grid.toRows)
private def box27679_11_gram45_run0 : Option (Grid 12) := box27679_11_gram45_run0Rows.map Grid.ofRows
private theorem box27679_11_gram45_run0_eq : (box27679_11_gram43_right.bind (run row27679Orientation.signs 32 0x706276816081618086b981939843804360727681847186b984a761a5a1938193a95386539843a490984084a7a387a695a395a095a043a091a971a8719571857197417031a490a387a087a095a17575a38073b6439143904380436043a971734170414031)) = box27679_11_gram45_run0 := by decide +kernel

private def box27679_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram45_run0.bind (run row27679Orientation.signs 18 0x706276816081618086b981939843804360727681847186b984a761a5a1938193a9538653))).map Grid.toRows)
private def box27679_11_gram45_run32 : Option (Grid 12) := box27679_11_gram45_run32Rows.map Grid.ofRows
private theorem box27679_11_gram45_run32_eq : (box27679_11_gram45_run0.bind (run row27679Orientation.signs 18 0x706276816081618086b981939843804360727681847186b984a761a5a1938193a9538653)) = box27679_11_gram45_run32 := by decide +kernel

private theorem box27679_11_gram45_run : box27679_11_gram43_right.bind (run row27679Orientation.signs 50 0x706276816081618086b981939843804360727681847186b984a761a5a1938193a95386539843a490984084a7a387a695a395a095a043a091a971a8719571857197417031a490a387a087a095a17575a38073b6439143904380436043a971734170414031) = box27679_11_gram45_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0x706276816081618086b981939843804360727681847186b984a761a5a1938193a95386539843a490984084a7a387a695a395a095a043a091a971a8719571857197417031a490a387a087a095a17575a38073b6439143904380436043a971734170414031 box27679_11_gram45_run0_eq (box27679_11_gram45_run32_eq)

def box27679_11_gram45 : Tree 12 := .close 50 0x706276816081618086b981939843804360727681847186b984a761a5a1938193a95386539843a490984084a7a387a695a395a095a043a091a971a8719571857197417031a490a387a087a095a17575a38073b6439143904380436043a971734170414031
private theorem box27679_11_gram45_checked : box27679_11_gram45.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram45_run (by decide +kernel)

def box27679_11_gram43 : Tree 12 := .split 13 0xa387a187a8b4a471a0517031a397a187a1759571974175417341 3 4 (118392032261010) box27679_11_gram44 box27679_11_gram45
private theorem box27679_11_gram43_checked : box27679_11_gram43.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram43_run box27679_11_gram43_left_eq box27679_11_gram43_right_eq box27679_11_gram44_checked box27679_11_gram45_checked

private def box27679_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram42_right.bind (run row27679Orientation.signs 25 0x84a7a490a471a0515043b5715471a17575a3a091a387a187a395b781a971a8717031a397a187a175b1749571974175417341))).map Grid.toRows)
private def box27679_11_gram46_run0 : Option (Grid 12) := box27679_11_gram46_run0Rows.map Grid.ofRows
private theorem box27679_11_gram46_run0_eq : (box27679_11_gram42_right.bind (run row27679Orientation.signs 25 0x84a7a490a471a0515043b5715471a17575a3a091a387a187a395b781a971a8717031a397a187a175b1749571974175417341)) = box27679_11_gram46_run0 := by decide +kernel

private theorem box27679_11_gram46_run : box27679_11_gram42_right.bind (run row27679Orientation.signs 25 0x84a7a490a471a0515043b5715471a17575a3a091a387a187a395b781a971a8717031a397a187a175b1749571974175417341) = box27679_11_gram46_run0 :=
  box27679_11_gram46_run0_eq

private def box27679_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram46_run0 0 0 3 4 (118392032261010) false).map Grid.toRows)
private def box27679_11_gram46_left : Option (Grid 12) := box27679_11_gram46_leftRows.map Grid.ofRows
private theorem box27679_11_gram46_left_eq : splitChild? row27679Orientation.signs box27679_11_gram46_run0 0 0 3 4 (118392032261010) false = box27679_11_gram46_left := by decide +kernel

private def box27679_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram46_run0 0 0 3 4 (118392032261010) true).map Grid.toRows)
private def box27679_11_gram46_right : Option (Grid 12) := box27679_11_gram46_rightRows.map Grid.ofRows
private theorem box27679_11_gram46_right_eq : splitChild? row27679Orientation.signs box27679_11_gram46_run0 0 0 3 4 (118392032261010) true = box27679_11_gram46_right := by decide +kernel

private def box27679_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram46_left.bind (run row27679Orientation.signs 17 0x70627681608186b961a5a69581939843b64380436043987195718471974191438143))).map Grid.toRows)
private def box27679_11_gram47_run0 : Option (Grid 12) := box27679_11_gram47_run0Rows.map Grid.ofRows
private theorem box27679_11_gram47_run0_eq : (box27679_11_gram46_left.bind (run row27679Orientation.signs 17 0x70627681608186b961a5a69581939843b64380436043987195718471974191438143)) = box27679_11_gram47_run0 := by decide +kernel

private theorem box27679_11_gram47_run : box27679_11_gram46_left.bind (run row27679Orientation.signs 17 0x70627681608186b961a5a69581939843b64380436043987195718471974191438143) = box27679_11_gram47_run0 :=
  box27679_11_gram47_run0_eq

def box27679_11_gram47 : Tree 12 := .close 17 0x70627681608186b961a5a69581939843b64380436043987195718471974191438143
private theorem box27679_11_gram47_checked : box27679_11_gram47.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram47_run (by decide +kernel)

private def box27679_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram46_right.bind (run row27679Orientation.signs 32 0x861086b981749853984380436072768185ba86b9b5a984a761a5a6958695a193819398539843b643a971a871b571957197417031a490984085baa387a087a395a17575a3b1939143904380436043a8717341534170414031))).map Grid.toRows)
private def box27679_11_gram48_run0 : Option (Grid 12) := box27679_11_gram48_run0Rows.map Grid.ofRows
private theorem box27679_11_gram48_run0_eq : (box27679_11_gram46_right.bind (run row27679Orientation.signs 32 0x861086b981749853984380436072768185ba86b9b5a984a761a5a6958695a193819398539843b643a971a871b571957197417031a490984085baa387a087a395a17575a3b1939143904380436043a8717341534170414031)) = box27679_11_gram48_run0 := by decide +kernel

private def box27679_11_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram48_run0.bind (run row27679Orientation.signs 12 0x861086b981749853984380436072768185ba86b9b5a984a7))).map Grid.toRows)
private def box27679_11_gram48_run32 : Option (Grid 12) := box27679_11_gram48_run32Rows.map Grid.ofRows
private theorem box27679_11_gram48_run32_eq : (box27679_11_gram48_run0.bind (run row27679Orientation.signs 12 0x861086b981749853984380436072768185ba86b9b5a984a7)) = box27679_11_gram48_run32 := by decide +kernel

private theorem box27679_11_gram48_run : box27679_11_gram46_right.bind (run row27679Orientation.signs 44 0x861086b981749853984380436072768185ba86b9b5a984a761a5a6958695a193819398539843b643a971a871b571957197417031a490984085baa387a087a395a17575a3b1939143904380436043a8717341534170414031) = box27679_11_gram48_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0x861086b981749853984380436072768185ba86b9b5a984a761a5a6958695a193819398539843b643a971a871b571957197417031a490984085baa387a087a395a17575a3b1939143904380436043a8717341534170414031 box27679_11_gram48_run0_eq (box27679_11_gram48_run32_eq)

def box27679_11_gram48 : Tree 12 := .close 44 0x861086b981749853984380436072768185ba86b9b5a984a761a5a6958695a193819398539843b643a971a871b571957197417031a490984085baa387a087a395a17575a3b1939143904380436043a8717341534170414031
private theorem box27679_11_gram48_checked : box27679_11_gram48.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram48_run (by decide +kernel)

def box27679_11_gram46 : Tree 12 := .split 25 0x84a7a490a471a0515043b5715471a17575a3a091a387a187a395b781a971a8717031a397a187a175b1749571974175417341 3 4 (118392032261010) box27679_11_gram47 box27679_11_gram48
private theorem box27679_11_gram46_checked : box27679_11_gram46.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram46_run box27679_11_gram46_left_eq box27679_11_gram46_right_eq box27679_11_gram47_checked box27679_11_gram48_checked

def box27679_11_gram42 : Tree 12 := .split 10 0xa8b7b193b781b741b384b1939143904350434031 1 7 (-52735460867288) box27679_11_gram43 box27679_11_gram46
private theorem box27679_11_gram42_checked : box27679_11_gram42.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram42_run box27679_11_gram42_left_eq box27679_11_gram42_right_eq box27679_11_gram43_checked box27679_11_gram46_checked

def box27679_11_gram40 : Tree 12 := .split 0 0x0 3 4 (109943829159339) box27679_11_gram41 box27679_11_gram42
private theorem box27679_11_gram40_checked : box27679_11_gram40.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram40_run box27679_11_gram40_left_eq box27679_11_gram40_right_eq box27679_11_gram41_checked box27679_11_gram42_checked

private def box27679_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram39_right.bind (run row27679Orientation.signs 32 0x7541548185bab5717541548185ba5043b5717541548185bab5717541548185bab57175a1a971a8b7b1a7a187a8b4b781a4718541a187a8b4b184b174a1748174a47184715471))).map Grid.toRows)
private def box27679_11_gram49_run0 : Option (Grid 12) := box27679_11_gram49_run0Rows.map Grid.ofRows
private theorem box27679_11_gram49_run0_eq : (box27679_11_gram39_right.bind (run row27679Orientation.signs 32 0x7541548185bab5717541548185ba5043b5717541548185bab5717541548185bab57175a1a971a8b7b1a7a187a8b4b781a4718541a187a8b4b184b174a1748174a47184715471)) = box27679_11_gram49_run0 := by decide +kernel

private def box27679_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram49_run0.bind (run row27679Orientation.signs 3 0x7541548185ba))).map Grid.toRows)
private def box27679_11_gram49_run32 : Option (Grid 12) := box27679_11_gram49_run32Rows.map Grid.ofRows
private theorem box27679_11_gram49_run32_eq : (box27679_11_gram49_run0.bind (run row27679Orientation.signs 3 0x7541548185ba)) = box27679_11_gram49_run32 := by decide +kernel

private theorem box27679_11_gram49_run : box27679_11_gram39_right.bind (run row27679Orientation.signs 35 0x7541548185bab5717541548185ba5043b5717541548185bab5717541548185bab57175a1a971a8b7b1a7a187a8b4b781a4718541a187a8b4b184b174a1748174a47184715471) = box27679_11_gram49_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x7541548185bab5717541548185ba5043b5717541548185bab5717541548185bab57175a1a971a8b7b1a7a187a8b4b781a4718541a187a8b4b184b174a1748174a47184715471 box27679_11_gram49_run0_eq (box27679_11_gram49_run32_eq)

private def box27679_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram49_run32 0 0 3 4 (109943829159339) false).map Grid.toRows)
private def box27679_11_gram49_left : Option (Grid 12) := box27679_11_gram49_leftRows.map Grid.ofRows
private theorem box27679_11_gram49_left_eq : splitChild? row27679Orientation.signs box27679_11_gram49_run32 0 0 3 4 (109943829159339) false = box27679_11_gram49_left := by decide +kernel

private def box27679_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram49_run32 0 0 3 4 (109943829159339) true).map Grid.toRows)
private def box27679_11_gram49_right : Option (Grid 12) := box27679_11_gram49_rightRows.map Grid.ofRows
private theorem box27679_11_gram49_right_eq : splitChild? row27679Orientation.signs box27679_11_gram49_run32 0 0 3 4 (109943829159339) true = box27679_11_gram49_right := by decide +kernel

private def box27679_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram49_left.bind (run row27679Orientation.signs 27 0x854185bab5a984a7819398539843b5719571a490a9409840a098b1a7a187a0879853954391438143804375818571a471a05170414031))).map Grid.toRows)
private def box27679_11_gram50_run0 : Option (Grid 12) := box27679_11_gram50_run0Rows.map Grid.ofRows
private theorem box27679_11_gram50_run0_eq : (box27679_11_gram49_left.bind (run row27679Orientation.signs 27 0x854185bab5a984a7819398539843b5719571a490a9409840a098b1a7a187a0879853954391438143804375818571a471a05170414031)) = box27679_11_gram50_run0 := by decide +kernel

private theorem box27679_11_gram50_run : box27679_11_gram49_left.bind (run row27679Orientation.signs 27 0x854185bab5a984a7819398539843b5719571a490a9409840a098b1a7a187a0879853954391438143804375818571a471a05170414031) = box27679_11_gram50_run0 :=
  box27679_11_gram50_run0_eq

def box27679_11_gram50 : Tree 12 := .close 27 0x854185bab5a984a7819398539843b5719571a490a9409840a098b1a7a187a0879853954391438143804375818571a471a05170414031
private theorem box27679_11_gram50_checked : box27679_11_gram50.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram50_run (by decide +kernel)

private def box27679_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram49_right.bind (run row27679Orientation.signs 32 0x4063604360727062768170818031813086b96485985386539843b64380438031984085bab5a984a78174804360438051a490a94085bab5a984a7817450435481b57195718571a051a490a94084a7a095a174504397a1a09175819571857197415031a490a940b3846493619391439043a471a05153414031))).map Grid.toRows)
private def box27679_11_gram51_run0 : Option (Grid 12) := box27679_11_gram51_run0Rows.map Grid.ofRows
private theorem box27679_11_gram51_run0_eq : (box27679_11_gram49_right.bind (run row27679Orientation.signs 32 0x4063604360727062768170818031813086b96485985386539843b64380438031984085bab5a984a78174804360438051a490a94085bab5a984a7817450435481b57195718571a051a490a94084a7a095a174504397a1a09175819571857197415031a490a940b3846493619391439043a471a05153414031)) = box27679_11_gram51_run0 := by decide +kernel

private def box27679_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram51_run0.bind (run row27679Orientation.signs 28 0x4063604360727062768170818031813086b96485985386539843b64380438031984085bab5a984a78174804360438051a490a94085bab5a9))).map Grid.toRows)
private def box27679_11_gram51_run32 : Option (Grid 12) := box27679_11_gram51_run32Rows.map Grid.ofRows
private theorem box27679_11_gram51_run32_eq : (box27679_11_gram51_run0.bind (run row27679Orientation.signs 28 0x4063604360727062768170818031813086b96485985386539843b64380438031984085bab5a984a78174804360438051a490a94085bab5a9)) = box27679_11_gram51_run32 := by decide +kernel

private theorem box27679_11_gram51_run : box27679_11_gram49_right.bind (run row27679Orientation.signs 60 0x4063604360727062768170818031813086b96485985386539843b64380438031984085bab5a984a78174804360438051a490a94085bab5a984a7817450435481b57195718571a051a490a94084a7a095a174504397a1a09175819571857197415031a490a940b3846493619391439043a471a05153414031) = box27679_11_gram51_run32 :=
  run_from_eq row27679Orientation.signs 32 28 0x4063604360727062768170818031813086b96485985386539843b64380438031984085bab5a984a78174804360438051a490a94085bab5a984a7817450435481b57195718571a051a490a94084a7a095a174504397a1a09175819571857197415031a490a940b3846493619391439043a471a05153414031 box27679_11_gram51_run0_eq (box27679_11_gram51_run32_eq)

def box27679_11_gram51 : Tree 12 := .close 60 0x4063604360727062768170818031813086b96485985386539843b64380438031984085bab5a984a78174804360438051a490a94085bab5a984a7817450435481b57195718571a051a490a94084a7a095a174504397a1a09175819571857197415031a490a940b3846493619391439043a471a05153414031
private theorem box27679_11_gram51_checked : box27679_11_gram51.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram51_run (by decide +kernel)

def box27679_11_gram49 : Tree 12 := .split 35 0x7541548185bab5717541548185ba5043b5717541548185bab5717541548185bab57175a1a971a8b7b1a7a187a8b4b781a4718541a187a8b4b184b174a1748174a47184715471 3 4 (109943829159339) box27679_11_gram50 box27679_11_gram51
private theorem box27679_11_gram49_checked : box27679_11_gram49.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram49_run box27679_11_gram49_left_eq box27679_11_gram49_right_eq box27679_11_gram50_checked box27679_11_gram51_checked

def box27679_11_gram39 : Tree 12 := .split 4 0xb193b36464939143 1 7 (-43655630713225) box27679_11_gram40 box27679_11_gram49
private theorem box27679_11_gram39_checked : box27679_11_gram39.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram39_run box27679_11_gram39_left_eq box27679_11_gram39_right_eq box27679_11_gram40_checked box27679_11_gram49_checked

def box27679_11_gram37 : Tree 12 := .split 0 0x0 3 4 (93047422955997) box27679_11_gram38 box27679_11_gram39
theorem box27679_11_gram37_checked : box27679_11_gram37.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram37_run box27679_11_gram37_left_eq box27679_11_gram37_right_eq box27679_11_gram38_checked box27679_11_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
