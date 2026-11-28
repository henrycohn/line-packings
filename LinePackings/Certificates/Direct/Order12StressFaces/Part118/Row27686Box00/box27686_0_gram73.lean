module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_0_gram73_run : box27686_0_gram72_left.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram72_left :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram72_left

private def box27686_0_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram72_left 0 0 1 7 (-156381920337463) false).map Grid.toRows)
private def box27686_0_gram73_left : Option (Grid 12) := box27686_0_gram73_leftRows.map Grid.ofRows
private theorem box27686_0_gram73_left_eq : splitChild? row27686Orientation.signs box27686_0_gram72_left 0 0 1 7 (-156381920337463) false = box27686_0_gram73_left := by decide +kernel

private def box27686_0_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram72_left 0 0 1 7 (-156381920337463) true).map Grid.toRows)
private def box27686_0_gram73_right : Option (Grid 12) := box27686_0_gram73_rightRows.map Grid.ofRows
private theorem box27686_0_gram73_right_eq : splitChild? row27686Orientation.signs box27686_0_gram72_left 0 0 1 7 (-156381920337463) true = box27686_0_gram73_right := by decide +kernel

private def box27686_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram73_left.bind (run row27686Orientation.signs 13 0x4391917373414391917373414391917391749740a47175417031))).map Grid.toRows)
private def box27686_0_gram74_run0 : Option (Grid 12) := box27686_0_gram74_run0Rows.map Grid.ofRows
private theorem box27686_0_gram74_run0_eq : (box27686_0_gram73_left.bind (run row27686Orientation.signs 13 0x4391917373414391917373414391917391749740a47175417031)) = box27686_0_gram74_run0 := by decide +kernel

private theorem box27686_0_gram74_run : box27686_0_gram73_left.bind (run row27686Orientation.signs 13 0x4391917373414391917373414391917391749740a47175417031) = box27686_0_gram74_run0 :=
  box27686_0_gram74_run0_eq

private def box27686_0_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram74_run0 0 0 1 10 (156381920337462) false).map Grid.toRows)
private def box27686_0_gram74_left : Option (Grid 12) := box27686_0_gram74_leftRows.map Grid.ofRows
private theorem box27686_0_gram74_left_eq : splitChild? row27686Orientation.signs box27686_0_gram74_run0 0 0 1 10 (156381920337462) false = box27686_0_gram74_left := by decide +kernel

private def box27686_0_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram74_run0 0 0 1 10 (156381920337462) true).map Grid.toRows)
private def box27686_0_gram74_right : Option (Grid 12) := box27686_0_gram74_rightRows.map Grid.ofRows
private theorem box27686_0_gram74_right_eq : splitChild? row27686Orientation.signs box27686_0_gram74_run0 0 0 1 10 (156381920337462) true = box27686_0_gram74_right := by decide +kernel

private def box27686_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram74_left.bind (run row27686Orientation.signs 5 0x43919173734197407031))).map Grid.toRows)
private def box27686_0_gram75_run0 : Option (Grid 12) := box27686_0_gram75_run0Rows.map Grid.ofRows
private theorem box27686_0_gram75_run0_eq : (box27686_0_gram74_left.bind (run row27686Orientation.signs 5 0x43919173734197407031)) = box27686_0_gram75_run0 := by decide +kernel

private theorem box27686_0_gram75_run : box27686_0_gram74_left.bind (run row27686Orientation.signs 5 0x43919173734197407031) = box27686_0_gram75_run0 :=
  box27686_0_gram75_run0_eq

private def box27686_0_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram75_run0 0 0 1 7 (-180177260714722) false).map Grid.toRows)
private def box27686_0_gram75_left : Option (Grid 12) := box27686_0_gram75_leftRows.map Grid.ofRows
private theorem box27686_0_gram75_left_eq : splitChild? row27686Orientation.signs box27686_0_gram75_run0 0 0 1 7 (-180177260714722) false = box27686_0_gram75_left := by decide +kernel

private def box27686_0_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram75_run0 0 0 1 7 (-180177260714722) true).map Grid.toRows)
private def box27686_0_gram75_right : Option (Grid 12) := box27686_0_gram75_rightRows.map Grid.ofRows
private theorem box27686_0_gram75_right_eq : splitChild? row27686Orientation.signs box27686_0_gram75_run0 0 0 1 7 (-180177260714722) true = box27686_0_gram75_right := by decide +kernel

private def box27686_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram75_left.bind (run row27686Orientation.signs 30 0x73a8a354879354714371754173419821a47071309273917382713271a0517341a04170414031502192709740321021a775a1a4714371a27170312170))).map Grid.toRows)
private def box27686_0_gram76_run0 : Option (Grid 12) := box27686_0_gram76_run0Rows.map Grid.ofRows
private theorem box27686_0_gram76_run0_eq : (box27686_0_gram75_left.bind (run row27686Orientation.signs 30 0x73a8a354879354714371754173419821a47071309273917382713271a0517341a04170414031502192709740321021a775a1a4714371a27170312170)) = box27686_0_gram76_run0 := by decide +kernel

private theorem box27686_0_gram76_run : box27686_0_gram75_left.bind (run row27686Orientation.signs 30 0x73a8a354879354714371754173419821a47071309273917382713271a0517341a04170414031502192709740321021a775a1a4714371a27170312170) = box27686_0_gram76_run0 :=
  box27686_0_gram76_run0_eq

def box27686_0_gram76 : Tree 12 := .close 30 0x73a8a354879354714371754173419821a47071309273917382713271a0517341a04170414031502192709740321021a775a1a4714371a27170312170
private theorem box27686_0_gram76_checked : box27686_0_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram75_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram76_run (by decide +kernel)

private def box27686_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram75_right.bind (run row27686Orientation.signs 17 0x73a88793983173a88793917398319740914091737031403197409073437173417031))).map Grid.toRows)
private def box27686_0_gram77_run0 : Option (Grid 12) := box27686_0_gram77_run0Rows.map Grid.ofRows
private theorem box27686_0_gram77_run0_eq : (box27686_0_gram75_right.bind (run row27686Orientation.signs 17 0x73a88793983173a88793917398319740914091737031403197409073437173417031)) = box27686_0_gram77_run0 := by decide +kernel

private theorem box27686_0_gram77_run : box27686_0_gram75_right.bind (run row27686Orientation.signs 17 0x73a88793983173a88793917398319740914091737031403197409073437173417031) = box27686_0_gram77_run0 :=
  box27686_0_gram77_run0_eq

def box27686_0_gram77 : Tree 12 := .close 17 0x73a88793983173a88793917398319740914091737031403197409073437173417031
private theorem box27686_0_gram77_checked : box27686_0_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram75_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram77_run (by decide +kernel)

def box27686_0_gram75 : Tree 12 := .split 5 0x43919173734197407031 1 7 (-180177260714722) box27686_0_gram76 box27686_0_gram77
private theorem box27686_0_gram75_checked : box27686_0_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram74_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram75_run box27686_0_gram75_left_eq box27686_0_gram75_right_eq box27686_0_gram76_checked box27686_0_gram77_checked

private def box27686_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram74_right.bind (run row27686Orientation.signs 32 0xb1a8ba98b198b1949174a9839783a9739873974073a8a38787a387939073703140319870974073a8437575a387937031974073a88793703140319870974080a34371734170314031a9704375a974a07487a375a3a07354a1a471a451a3517341a041))).map Grid.toRows)
private def box27686_0_gram78_run0 : Option (Grid 12) := box27686_0_gram78_run0Rows.map Grid.ofRows
private theorem box27686_0_gram78_run0_eq : (box27686_0_gram74_right.bind (run row27686Orientation.signs 32 0xb1a8ba98b198b1949174a9839783a9739873974073a8a38787a387939073703140319870974073a8437575a387937031974073a88793703140319870974080a34371734170314031a9704375a974a07487a375a3a07354a1a471a451a3517341a041)) = box27686_0_gram78_run0 := by decide +kernel

private def box27686_0_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram78_run0.bind (run row27686Orientation.signs 17 0xb1a8ba98b198b1949174a9839783a9739873974073a8a38787a38793907370314031))).map Grid.toRows)
private def box27686_0_gram78_run32 : Option (Grid 12) := box27686_0_gram78_run32Rows.map Grid.ofRows
private theorem box27686_0_gram78_run32_eq : (box27686_0_gram78_run0.bind (run row27686Orientation.signs 17 0xb1a8ba98b198b1949174a9839783a9739873974073a8a38787a38793907370314031)) = box27686_0_gram78_run32 := by decide +kernel

private theorem box27686_0_gram78_run : box27686_0_gram74_right.bind (run row27686Orientation.signs 49 0xb1a8ba98b198b1949174a9839783a9739873974073a8a38787a387939073703140319870974073a8437575a387937031974073a88793703140319870974080a34371734170314031a9704375a974a07487a375a3a07354a1a471a451a3517341a041) = box27686_0_gram78_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xb1a8ba98b198b1949174a9839783a9739873974073a8a38787a387939073703140319870974073a8437575a387937031974073a88793703140319870974080a34371734170314031a9704375a974a07487a375a3a07354a1a471a451a3517341a041 box27686_0_gram78_run0_eq (box27686_0_gram78_run32_eq)

def box27686_0_gram78 : Tree 12 := .close 49 0xb1a8ba98b198b1949174a9839783a9739873974073a8a38787a387939073703140319870974073a8437575a387937031974073a88793703140319870974080a34371734170314031a9704375a974a07487a375a3a07354a1a471a451a3517341a041
private theorem box27686_0_gram78_checked : box27686_0_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram74_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram78_run (by decide +kernel)

def box27686_0_gram74 : Tree 12 := .split 13 0x4391917373414391917373414391917391749740a47175417031 1 10 (156381920337462) box27686_0_gram75 box27686_0_gram78
private theorem box27686_0_gram74_checked : box27686_0_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram73_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram74_run box27686_0_gram74_left_eq box27686_0_gram74_right_eq box27686_0_gram75_checked box27686_0_gram78_checked

private theorem box27686_0_gram79_run : box27686_0_gram73_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram73_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram73_right

private def box27686_0_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram73_right 0 0 1 10 (156381920337462) false).map Grid.toRows)
private def box27686_0_gram79_left : Option (Grid 12) := box27686_0_gram79_leftRows.map Grid.ofRows
private theorem box27686_0_gram79_left_eq : splitChild? row27686Orientation.signs box27686_0_gram73_right 0 0 1 10 (156381920337462) false = box27686_0_gram79_left := by decide +kernel

private def box27686_0_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram73_right 0 0 1 10 (156381920337462) true).map Grid.toRows)
private def box27686_0_gram79_right : Option (Grid 12) := box27686_0_gram79_rightRows.map Grid.ofRows
private theorem box27686_0_gram79_right_eq : splitChild? row27686Orientation.signs box27686_0_gram73_right 0 0 1 10 (156381920337462) true = box27686_0_gram79_right := by decide +kernel

private def box27686_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram79_left.bind (run row27686Orientation.signs 7 0x417343717341437575a154a1a471))).map Grid.toRows)
private def box27686_0_gram80_run0 : Option (Grid 12) := box27686_0_gram80_run0Rows.map Grid.ofRows
private theorem box27686_0_gram80_run0_eq : (box27686_0_gram79_left.bind (run row27686Orientation.signs 7 0x417343717341437575a154a1a471)) = box27686_0_gram80_run0 := by decide +kernel

private theorem box27686_0_gram80_run : box27686_0_gram79_left.bind (run row27686Orientation.signs 7 0x417343717341437575a154a1a471) = box27686_0_gram80_run0 :=
  box27686_0_gram80_run0_eq

def box27686_0_gram80 : Tree 12 := .close 7 0x417343717341437575a154a1a471
private theorem box27686_0_gram80_checked : box27686_0_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram79_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram80_run (by decide +kernel)

private def box27686_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram79_right.bind (run row27686Orientation.signs 7 0x417343717341437575a154a1a451))).map Grid.toRows)
private def box27686_0_gram81_run0 : Option (Grid 12) := box27686_0_gram81_run0Rows.map Grid.ofRows
private theorem box27686_0_gram81_run0_eq : (box27686_0_gram79_right.bind (run row27686Orientation.signs 7 0x417343717341437575a154a1a451)) = box27686_0_gram81_run0 := by decide +kernel

private theorem box27686_0_gram81_run : box27686_0_gram79_right.bind (run row27686Orientation.signs 7 0x417343717341437575a154a1a451) = box27686_0_gram81_run0 :=
  box27686_0_gram81_run0_eq

def box27686_0_gram81 : Tree 12 := .close 7 0x417343717341437575a154a1a451
private theorem box27686_0_gram81_checked : box27686_0_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram79_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram81_run (by decide +kernel)

def box27686_0_gram79 : Tree 12 := .split 0 0x0 1 10 (156381920337462) box27686_0_gram80 box27686_0_gram81
private theorem box27686_0_gram79_checked : box27686_0_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram73_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram79_run box27686_0_gram79_left_eq box27686_0_gram79_right_eq box27686_0_gram80_checked box27686_0_gram81_checked

def box27686_0_gram73 : Tree 12 := .split 0 0x0 1 7 (-156381920337463) box27686_0_gram74 box27686_0_gram79
theorem box27686_0_gram73_checked : box27686_0_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram72_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram73_run box27686_0_gram73_left_eq box27686_0_gram73_right_eq box27686_0_gram74_checked box27686_0_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
