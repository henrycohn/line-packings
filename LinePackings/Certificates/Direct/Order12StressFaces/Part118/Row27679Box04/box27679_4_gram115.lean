module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

/-! # Gram checks for row 27679 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_4_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram71_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_4_gram115_run0 : Option (Grid 12) := box27679_4_gram115_run0Rows.map Grid.ofRows
private theorem box27679_4_gram115_run0_eq : (box27679_4_gram71_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_4_gram115_run0 := by decide +kernel

private theorem box27679_4_gram115_run : box27679_4_gram71_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_4_gram115_run0 :=
  box27679_4_gram115_run0_eq

private def box27679_4_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram115_run0 0 0 1 7 (-80229805682049) false).map Grid.toRows)
private def box27679_4_gram115_left : Option (Grid 12) := box27679_4_gram115_leftRows.map Grid.ofRows
private theorem box27679_4_gram115_left_eq : splitChild? row27679Orientation.signs box27679_4_gram115_run0 0 0 1 7 (-80229805682049) false = box27679_4_gram115_left := by decide +kernel

private def box27679_4_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram115_run0 0 0 1 7 (-80229805682049) true).map Grid.toRows)
private def box27679_4_gram115_right : Option (Grid 12) := box27679_4_gram115_rightRows.map Grid.ofRows
private theorem box27679_4_gram115_right_eq : splitChild? row27679Orientation.signs box27679_4_gram115_run0 0 0 1 7 (-80229805682049) true = box27679_4_gram115_right := by decide +kernel

private theorem box27679_4_gram116_run : box27679_4_gram115_left.bind (run row27679Orientation.signs 0 0x0) = box27679_4_gram115_left :=
  run_from_zero row27679Orientation.signs 0 box27679_4_gram115_left

private def box27679_4_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram115_left 0 0 3 4 (181617530578805) false).map Grid.toRows)
private def box27679_4_gram116_left : Option (Grid 12) := box27679_4_gram116_leftRows.map Grid.ofRows
private theorem box27679_4_gram116_left_eq : splitChild? row27679Orientation.signs box27679_4_gram115_left 0 0 3 4 (181617530578805) false = box27679_4_gram116_left := by decide +kernel

private def box27679_4_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram115_left 0 0 3 4 (181617530578805) true).map Grid.toRows)
private def box27679_4_gram116_right : Option (Grid 12) := box27679_4_gram116_rightRows.map Grid.ofRows
private theorem box27679_4_gram116_right_eq : splitChild? row27679Orientation.signs box27679_4_gram115_left 0 0 3 4 (181617530578805) true = box27679_4_gram116_right := by decide +kernel

private def box27679_4_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram116_left.bind (run row27679Orientation.signs 6 0x9140b0839143904380434031))).map Grid.toRows)
private def box27679_4_gram117_run0 : Option (Grid 12) := box27679_4_gram117_run0Rows.map Grid.ofRows
private theorem box27679_4_gram117_run0_eq : (box27679_4_gram116_left.bind (run row27679Orientation.signs 6 0x9140b0839143904380434031)) = box27679_4_gram117_run0 := by decide +kernel

private theorem box27679_4_gram117_run : box27679_4_gram116_left.bind (run row27679Orientation.signs 6 0x9140b0839143904380434031) = box27679_4_gram117_run0 :=
  box27679_4_gram117_run0_eq

private def box27679_4_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram117_run0 0 0 1 7 (-90617283307739) false).map Grid.toRows)
private def box27679_4_gram117_left : Option (Grid 12) := box27679_4_gram117_leftRows.map Grid.ofRows
private theorem box27679_4_gram117_left_eq : splitChild? row27679Orientation.signs box27679_4_gram117_run0 0 0 1 7 (-90617283307739) false = box27679_4_gram117_left := by decide +kernel

private def box27679_4_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram117_run0 0 0 1 7 (-90617283307739) true).map Grid.toRows)
private def box27679_4_gram117_right : Option (Grid 12) := box27679_4_gram117_rightRows.map Grid.ofRows
private theorem box27679_4_gram117_right_eq : splitChild? row27679Orientation.signs box27679_4_gram117_run0 0 0 1 7 (-90617283307739) true = box27679_4_gram117_right := by decide +kernel

private def box27679_4_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram117_left.bind (run row27679Orientation.signs 9 0x5471b490756376323270a387974173417041))).map Grid.toRows)
private def box27679_4_gram118_run0 : Option (Grid 12) := box27679_4_gram118_run0Rows.map Grid.ofRows
private theorem box27679_4_gram118_run0_eq : (box27679_4_gram117_left.bind (run row27679Orientation.signs 9 0x5471b490756376323270a387974173417041)) = box27679_4_gram118_run0 := by decide +kernel

private theorem box27679_4_gram118_run : box27679_4_gram117_left.bind (run row27679Orientation.signs 9 0x5471b490756376323270a387974173417041) = box27679_4_gram118_run0 :=
  box27679_4_gram118_run0_eq

private def box27679_4_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram118_run0 0 0 3 4 (173390656446864) false).map Grid.toRows)
private def box27679_4_gram118_left : Option (Grid 12) := box27679_4_gram118_leftRows.map Grid.ofRows
private theorem box27679_4_gram118_left_eq : splitChild? row27679Orientation.signs box27679_4_gram118_run0 0 0 3 4 (173390656446864) false = box27679_4_gram118_left := by decide +kernel

private def box27679_4_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram118_run0 0 0 3 4 (173390656446864) true).map Grid.toRows)
private def box27679_4_gram118_right : Option (Grid 12) := box27679_4_gram118_rightRows.map Grid.ofRows
private theorem box27679_4_gram118_right_eq : splitChild? row27679Orientation.signs box27679_4_gram118_run0 0 0 3 4 (173390656446864) true = box27679_4_gram118_right := by decide +kernel

private def box27679_4_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram118_left.bind (run row27679Orientation.signs 32 0x7043735275a152a1537175baa18775965296a165b584a854a67395718571a4715471a37175ba85a7a365a16575a3a673b571a821a321b19075baa165b084a673a132b781b571b790b490b1909270a3976197b184b0848273217375637632b78184719741b4903270b7409740b184b084b193819384739843b54391439043804370414031))).map Grid.toRows)
private def box27679_4_gram119_run0 : Option (Grid 12) := box27679_4_gram119_run0Rows.map Grid.ofRows
private theorem box27679_4_gram119_run0_eq : (box27679_4_gram118_left.bind (run row27679Orientation.signs 32 0x7043735275a152a1537175baa18775965296a165b584a854a67395718571a4715471a37175ba85a7a365a16575a3a673b571a821a321b19075baa165b084a673a132b781b571b790b490b1909270a3976197b184b0848273217375637632b78184719741b4903270b7409740b184b084b193819384739843b54391439043804370414031)) = box27679_4_gram119_run0 := by decide +kernel

private def box27679_4_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram119_run0.bind (run row27679Orientation.signs 32 0x7043735275a152a1537175baa18775965296a165b584a854a67395718571a4715471a37175ba85a7a365a16575a3a673b571a821a321b19075baa165b084a673a132b781))).map Grid.toRows)
private def box27679_4_gram119_run32 : Option (Grid 12) := box27679_4_gram119_run32Rows.map Grid.ofRows
private theorem box27679_4_gram119_run32_eq : (box27679_4_gram119_run0.bind (run row27679Orientation.signs 32 0x7043735275a152a1537175baa18775965296a165b584a854a67395718571a4715471a37175ba85a7a365a16575a3a673b571a821a321b19075baa165b084a673a132b781)) = box27679_4_gram119_run32 := by decide +kernel

private def box27679_4_gram119_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram119_run32.bind (run row27679Orientation.signs 2 0x70437352))).map Grid.toRows)
private def box27679_4_gram119_run64 : Option (Grid 12) := box27679_4_gram119_run64Rows.map Grid.ofRows
private theorem box27679_4_gram119_run64_eq : (box27679_4_gram119_run32.bind (run row27679Orientation.signs 2 0x70437352)) = box27679_4_gram119_run64 := by decide +kernel

private theorem box27679_4_gram119_run : box27679_4_gram118_left.bind (run row27679Orientation.signs 66 0x7043735275a152a1537175baa18775965296a165b584a854a67395718571a4715471a37175ba85a7a365a16575a3a673b571a821a321b19075baa165b084a673a132b781b571b790b490b1909270a3976197b184b0848273217375637632b78184719741b4903270b7409740b184b084b193819384739843b54391439043804370414031) = box27679_4_gram119_run64 :=
  run_from_eq row27679Orientation.signs 32 34 0x7043735275a152a1537175baa18775965296a165b584a854a67395718571a4715471a37175ba85a7a365a16575a3a673b571a821a321b19075baa165b084a673a132b781b571b790b490b1909270a3976197b184b0848273217375637632b78184719741b4903270b7409740b184b084b193819384739843b54391439043804370414031 box27679_4_gram119_run0_eq (run_from_eq row27679Orientation.signs 32 2 0x7043735275a152a1537175baa18775965296a165b584a854a67395718571a4715471a37175ba85a7a365a16575a3a673b571a821a321b19075baa165b084a673a132b781 box27679_4_gram119_run32_eq (box27679_4_gram119_run64_eq))

def box27679_4_gram119 : Tree 12 := .close 66 0x7043735275a152a1537175baa18775965296a165b584a854a67395718571a4715471a37175ba85a7a365a16575a3a673b571a821a321b19075baa165b084a673a132b781b571b790b490b1909270a3976197b184b0848273217375637632b78184719741b4903270b7409740b184b084b193819384739843b54391439043804370414031
private theorem box27679_4_gram119_checked : box27679_4_gram119.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram118_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram119_run (by decide +kernel)

private def box27679_4_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram118_right.bind (run row27679Orientation.signs 32 0xb1a7a165a6737632b781a321b1903270a3976197a165b184b084a67361732173763297317031b49032709740a397b084b1938193847398439743914390438043734170414031))).map Grid.toRows)
private def box27679_4_gram120_run0 : Option (Grid 12) := box27679_4_gram120_run0Rows.map Grid.ofRows
private theorem box27679_4_gram120_run0_eq : (box27679_4_gram118_right.bind (run row27679Orientation.signs 32 0xb1a7a165a6737632b781a321b1903270a3976197a165b184b084a67361732173763297317031b49032709740a397b084b1938193847398439743914390438043734170414031)) = box27679_4_gram120_run0 := by decide +kernel

private def box27679_4_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram120_run0.bind (run row27679Orientation.signs 3 0xb1a7a165a673))).map Grid.toRows)
private def box27679_4_gram120_run32 : Option (Grid 12) := box27679_4_gram120_run32Rows.map Grid.ofRows
private theorem box27679_4_gram120_run32_eq : (box27679_4_gram120_run0.bind (run row27679Orientation.signs 3 0xb1a7a165a673)) = box27679_4_gram120_run32 := by decide +kernel

private theorem box27679_4_gram120_run : box27679_4_gram118_right.bind (run row27679Orientation.signs 35 0xb1a7a165a6737632b781a321b1903270a3976197a165b184b084a67361732173763297317031b49032709740a397b084b1938193847398439743914390438043734170414031) = box27679_4_gram120_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0xb1a7a165a6737632b781a321b1903270a3976197a165b184b084a67361732173763297317031b49032709740a397b084b1938193847398439743914390438043734170414031 box27679_4_gram120_run0_eq (box27679_4_gram120_run32_eq)

def box27679_4_gram120 : Tree 12 := .close 35 0xb1a7a165a6737632b781a321b1903270a3976197a165b184b084a67361732173763297317031b49032709740a397b084b1938193847398439743914390438043734170414031
private theorem box27679_4_gram120_checked : box27679_4_gram120.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram118_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram120_run (by decide +kernel)

def box27679_4_gram118 : Tree 12 := .split 9 0x5471b490756376323270a387974173417041 3 4 (173390656446864) box27679_4_gram119 box27679_4_gram120
private theorem box27679_4_gram118_checked : box27679_4_gram118.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram117_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram118_run box27679_4_gram118_left_eq box27679_4_gram118_right_eq box27679_4_gram119_checked box27679_4_gram120_checked

private def box27679_4_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram117_right.bind (run row27679Orientation.signs 4 0xa397a38797417341))).map Grid.toRows)
private def box27679_4_gram121_run0 : Option (Grid 12) := box27679_4_gram121_run0Rows.map Grid.ofRows
private theorem box27679_4_gram121_run0_eq : (box27679_4_gram117_right.bind (run row27679Orientation.signs 4 0xa397a38797417341)) = box27679_4_gram121_run0 := by decide +kernel

private theorem box27679_4_gram121_run : box27679_4_gram117_right.bind (run row27679Orientation.signs 4 0xa397a38797417341) = box27679_4_gram121_run0 :=
  box27679_4_gram121_run0_eq

private def box27679_4_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram121_run0 0 0 3 4 (173390656446864) false).map Grid.toRows)
private def box27679_4_gram121_left : Option (Grid 12) := box27679_4_gram121_leftRows.map Grid.ofRows
private theorem box27679_4_gram121_left_eq : splitChild? row27679Orientation.signs box27679_4_gram121_run0 0 0 3 4 (173390656446864) false = box27679_4_gram121_left := by decide +kernel

private def box27679_4_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram121_run0 0 0 3 4 (173390656446864) true).map Grid.toRows)
private def box27679_4_gram121_right : Option (Grid 12) := box27679_4_gram121_rightRows.map Grid.ofRows
private theorem box27679_4_gram121_right_eq : splitChild? row27679Orientation.signs box27679_4_gram121_run0 0 0 3 4 (173390656446864) true = box27679_4_gram121_right := by decide +kernel

private def box27679_4_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram121_left.bind (run row27679Orientation.signs 32 0x735275a152a17381537121a081a7a187a087a16575a3a6737563a891a091a971a3715341a9b0a087a365a165b084a6735471a071a821a321b490a165b084a673a132a39761972173756352637632a971847197419831b490327091408193984391439043804370414031))).map Grid.toRows)
private def box27679_4_gram122_run0 : Option (Grid 12) := box27679_4_gram122_run0Rows.map Grid.ofRows
private theorem box27679_4_gram122_run0_eq : (box27679_4_gram121_left.bind (run row27679Orientation.signs 32 0x735275a152a17381537121a081a7a187a087a16575a3a6737563a891a091a971a3715341a9b0a087a365a165b084a6735471a071a821a321b490a165b084a673a132a39761972173756352637632a971847197419831b490327091408193984391439043804370414031)) = box27679_4_gram122_run0 := by decide +kernel

private def box27679_4_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram122_run0.bind (run row27679Orientation.signs 21 0x735275a152a17381537121a081a7a187a087a16575a3a6737563a891a091a971a3715341a9b0a087a365))).map Grid.toRows)
private def box27679_4_gram122_run32 : Option (Grid 12) := box27679_4_gram122_run32Rows.map Grid.ofRows
private theorem box27679_4_gram122_run32_eq : (box27679_4_gram122_run0.bind (run row27679Orientation.signs 21 0x735275a152a17381537121a081a7a187a087a16575a3a6737563a891a091a971a3715341a9b0a087a365)) = box27679_4_gram122_run32 := by decide +kernel

private theorem box27679_4_gram122_run : box27679_4_gram121_left.bind (run row27679Orientation.signs 53 0x735275a152a17381537121a081a7a187a087a16575a3a6737563a891a091a971a3715341a9b0a087a365a165b084a6735471a071a821a321b490a165b084a673a132a39761972173756352637632a971847197419831b490327091408193984391439043804370414031) = box27679_4_gram122_run32 :=
  run_from_eq row27679Orientation.signs 32 21 0x735275a152a17381537121a081a7a187a087a16575a3a6737563a891a091a971a3715341a9b0a087a365a165b084a6735471a071a821a321b490a165b084a673a132a39761972173756352637632a971847197419831b490327091408193984391439043804370414031 box27679_4_gram122_run0_eq (box27679_4_gram122_run32_eq)

def box27679_4_gram122 : Tree 12 := .close 53 0x735275a152a17381537121a081a7a187a087a16575a3a6737563a891a091a971a3715341a9b0a087a365a165b084a6735471a071a821a321b490a165b084a673a132a39761972173756352637632a971847197419831b490327091408193984391439043804370414031
private theorem box27679_4_gram122_checked : box27679_4_gram122.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram121_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram122_run (by decide +kernel)

private def box27679_4_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram121_right.bind (run row27679Orientation.signs 18 0x719661a5a673a173a371a321a165a67361732173763297413270a3879143734170414031))).map Grid.toRows)
private def box27679_4_gram123_run0 : Option (Grid 12) := box27679_4_gram123_run0Rows.map Grid.ofRows
private theorem box27679_4_gram123_run0_eq : (box27679_4_gram121_right.bind (run row27679Orientation.signs 18 0x719661a5a673a173a371a321a165a67361732173763297413270a3879143734170414031)) = box27679_4_gram123_run0 := by decide +kernel

private theorem box27679_4_gram123_run : box27679_4_gram121_right.bind (run row27679Orientation.signs 18 0x719661a5a673a173a371a321a165a67361732173763297413270a3879143734170414031) = box27679_4_gram123_run0 :=
  box27679_4_gram123_run0_eq

def box27679_4_gram123 : Tree 12 := .close 18 0x719661a5a673a173a371a321a165a67361732173763297413270a3879143734170414031
private theorem box27679_4_gram123_checked : box27679_4_gram123.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram121_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram123_run (by decide +kernel)

def box27679_4_gram121 : Tree 12 := .split 4 0xa397a38797417341 3 4 (173390656446864) box27679_4_gram122 box27679_4_gram123
private theorem box27679_4_gram121_checked : box27679_4_gram121.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram117_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram121_run box27679_4_gram121_left_eq box27679_4_gram121_right_eq box27679_4_gram122_checked box27679_4_gram123_checked

def box27679_4_gram117 : Tree 12 := .split 6 0x9140b0839143904380434031 1 7 (-90617283307739) box27679_4_gram118 box27679_4_gram121
private theorem box27679_4_gram117_checked : box27679_4_gram117.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram116_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram117_run box27679_4_gram117_left_eq box27679_4_gram117_right_eq box27679_4_gram118_checked box27679_4_gram121_checked

private def box27679_4_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram116_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_4_gram124_run0 : Option (Grid 12) := box27679_4_gram124_run0Rows.map Grid.ofRows
private theorem box27679_4_gram124_run0_eq : (box27679_4_gram116_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_4_gram124_run0 := by decide +kernel

private theorem box27679_4_gram124_run : box27679_4_gram116_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_4_gram124_run0 :=
  box27679_4_gram124_run0_eq

def box27679_4_gram124 : Tree 12 := .close 1 0x7043
private theorem box27679_4_gram124_checked : box27679_4_gram124.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram116_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram124_run (by decide +kernel)

def box27679_4_gram116 : Tree 12 := .split 0 0x0 3 4 (181617530578805) box27679_4_gram117 box27679_4_gram124
private theorem box27679_4_gram116_checked : box27679_4_gram116.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram115_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram116_run box27679_4_gram116_left_eq box27679_4_gram116_right_eq box27679_4_gram117_checked box27679_4_gram124_checked

private def box27679_4_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram115_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_4_gram125_run0 : Option (Grid 12) := box27679_4_gram125_run0Rows.map Grid.ofRows
private theorem box27679_4_gram125_run0_eq : (box27679_4_gram115_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_4_gram125_run0 := by decide +kernel

private theorem box27679_4_gram125_run : box27679_4_gram115_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_4_gram125_run0 :=
  box27679_4_gram125_run0_eq

private def box27679_4_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram125_run0 0 0 3 4 (180949087464410) false).map Grid.toRows)
private def box27679_4_gram125_left : Option (Grid 12) := box27679_4_gram125_leftRows.map Grid.ofRows
private theorem box27679_4_gram125_left_eq : splitChild? row27679Orientation.signs box27679_4_gram125_run0 0 0 3 4 (180949087464410) false = box27679_4_gram125_left := by decide +kernel

private def box27679_4_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram125_run0 0 0 3 4 (180949087464410) true).map Grid.toRows)
private def box27679_4_gram125_right : Option (Grid 12) := box27679_4_gram125_rightRows.map Grid.ofRows
private theorem box27679_4_gram125_right_eq : splitChild? row27679Orientation.signs box27679_4_gram125_run0 0 0 3 4 (180949087464410) true = box27679_4_gram125_right := by decide +kernel

private def box27679_4_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram125_left.bind (run row27679Orientation.signs 4 0x3270914091434031))).map Grid.toRows)
private def box27679_4_gram126_run0 : Option (Grid 12) := box27679_4_gram126_run0Rows.map Grid.ofRows
private theorem box27679_4_gram126_run0_eq : (box27679_4_gram125_left.bind (run row27679Orientation.signs 4 0x3270914091434031)) = box27679_4_gram126_run0 := by decide +kernel

private theorem box27679_4_gram126_run : box27679_4_gram125_left.bind (run row27679Orientation.signs 4 0x3270914091434031) = box27679_4_gram126_run0 :=
  box27679_4_gram126_run0_eq

private def box27679_4_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram126_run0 0 0 1 7 (-69842328056359) false).map Grid.toRows)
private def box27679_4_gram126_left : Option (Grid 12) := box27679_4_gram126_leftRows.map Grid.ofRows
private theorem box27679_4_gram126_left_eq : splitChild? row27679Orientation.signs box27679_4_gram126_run0 0 0 1 7 (-69842328056359) false = box27679_4_gram126_left := by decide +kernel

private def box27679_4_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram126_run0 0 0 1 7 (-69842328056359) true).map Grid.toRows)
private def box27679_4_gram126_right : Option (Grid 12) := box27679_4_gram126_rightRows.map Grid.ofRows
private theorem box27679_4_gram126_right_eq : splitChild? row27679Orientation.signs box27679_4_gram126_run0 0 0 1 7 (-69842328056359) true = box27679_4_gram126_right := by decide +kernel

private def box27679_4_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram126_left.bind (run row27679Orientation.signs 7 0x763232707031a397a38797417341))).map Grid.toRows)
private def box27679_4_gram127_run0 : Option (Grid 12) := box27679_4_gram127_run0Rows.map Grid.ofRows
private theorem box27679_4_gram127_run0_eq : (box27679_4_gram126_left.bind (run row27679Orientation.signs 7 0x763232707031a397a38797417341)) = box27679_4_gram127_run0 := by decide +kernel

private theorem box27679_4_gram127_run : box27679_4_gram126_left.bind (run row27679Orientation.signs 7 0x763232707031a397a38797417341) = box27679_4_gram127_run0 :=
  box27679_4_gram127_run0_eq

private def box27679_4_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram127_run0 0 0 3 4 (173056434889667) false).map Grid.toRows)
private def box27679_4_gram127_left : Option (Grid 12) := box27679_4_gram127_leftRows.map Grid.ofRows
private theorem box27679_4_gram127_left_eq : splitChild? row27679Orientation.signs box27679_4_gram127_run0 0 0 3 4 (173056434889667) false = box27679_4_gram127_left := by decide +kernel

private def box27679_4_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram127_run0 0 0 3 4 (173056434889667) true).map Grid.toRows)
private def box27679_4_gram127_right : Option (Grid 12) := box27679_4_gram127_rightRows.map Grid.ofRows
private theorem box27679_4_gram127_right_eq : splitChild? row27679Orientation.signs box27679_4_gram127_run0 0 0 3 4 (173056434889667) true = box27679_4_gram127_right := by decide +kernel

private def box27679_4_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram127_left.bind (run row27679Orientation.signs 32 0xa187a165a673a871a371a821a190a087a365a165a673a821a9b0a397a097a087a165b084a973a67382736173217376329741b4908270327084308193b083984391439043804370414031))).map Grid.toRows)
private def box27679_4_gram128_run0 : Option (Grid 12) := box27679_4_gram128_run0Rows.map Grid.ofRows
private theorem box27679_4_gram128_run0_eq : (box27679_4_gram127_left.bind (run row27679Orientation.signs 32 0xa187a165a673a871a371a821a190a087a365a165a673a821a9b0a397a097a087a165b084a973a67382736173217376329741b4908270327084308193b083984391439043804370414031)) = box27679_4_gram128_run0 := by decide +kernel

private def box27679_4_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram128_run0.bind (run row27679Orientation.signs 5 0xa187a165a673a871a371))).map Grid.toRows)
private def box27679_4_gram128_run32 : Option (Grid 12) := box27679_4_gram128_run32Rows.map Grid.ofRows
private theorem box27679_4_gram128_run32_eq : (box27679_4_gram128_run0.bind (run row27679Orientation.signs 5 0xa187a165a673a871a371)) = box27679_4_gram128_run32 := by decide +kernel

private theorem box27679_4_gram128_run : box27679_4_gram127_left.bind (run row27679Orientation.signs 37 0xa187a165a673a871a371a821a190a087a365a165a673a821a9b0a397a097a087a165b084a973a67382736173217376329741b4908270327084308193b083984391439043804370414031) = box27679_4_gram128_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0xa187a165a673a871a371a821a190a087a365a165a673a821a9b0a397a097a087a165b084a973a67382736173217376329741b4908270327084308193b083984391439043804370414031 box27679_4_gram128_run0_eq (box27679_4_gram128_run32_eq)

def box27679_4_gram128 : Tree 12 := .close 37 0xa187a165a673a871a371a821a190a087a365a165a673a821a9b0a397a097a087a165b084a973a67382736173217376329741b4908270327084308193b083984391439043804370414031
private theorem box27679_4_gram128_checked : box27679_4_gram128.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram127_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram128_run (by decide +kernel)

private def box27679_4_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram127_right.bind (run row27679Orientation.signs 16 0xa187a165a67361737632a821a32182703270a387a165a6736173217380437341))).map Grid.toRows)
private def box27679_4_gram129_run0 : Option (Grid 12) := box27679_4_gram129_run0Rows.map Grid.ofRows
private theorem box27679_4_gram129_run0_eq : (box27679_4_gram127_right.bind (run row27679Orientation.signs 16 0xa187a165a67361737632a821a32182703270a387a165a6736173217380437341)) = box27679_4_gram129_run0 := by decide +kernel

private theorem box27679_4_gram129_run : box27679_4_gram127_right.bind (run row27679Orientation.signs 16 0xa187a165a67361737632a821a32182703270a387a165a6736173217380437341) = box27679_4_gram129_run0 :=
  box27679_4_gram129_run0_eq

def box27679_4_gram129 : Tree 12 := .close 16 0xa187a165a67361737632a821a32182703270a387a165a6736173217380437341
private theorem box27679_4_gram129_checked : box27679_4_gram129.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram127_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram129_run (by decide +kernel)

def box27679_4_gram127 : Tree 12 := .split 7 0x763232707031a397a38797417341 3 4 (173056434889667) box27679_4_gram128 box27679_4_gram129
private theorem box27679_4_gram127_checked : box27679_4_gram127.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram126_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram127_run box27679_4_gram127_left_eq box27679_4_gram127_right_eq box27679_4_gram128_checked box27679_4_gram129_checked

private def box27679_4_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram126_right.bind (run row27679Orientation.signs 29 0xa781a87181a7a187a165a67361737632a821a321827021303210a165a67382736173217380737632327021303210a397a3872173974173417031))).map Grid.toRows)
private def box27679_4_gram130_run0 : Option (Grid 12) := box27679_4_gram130_run0Rows.map Grid.ofRows
private theorem box27679_4_gram130_run0_eq : (box27679_4_gram126_right.bind (run row27679Orientation.signs 29 0xa781a87181a7a187a165a67361737632a821a321827021303210a165a67382736173217380737632327021303210a397a3872173974173417031)) = box27679_4_gram130_run0 := by decide +kernel

private theorem box27679_4_gram130_run : box27679_4_gram126_right.bind (run row27679Orientation.signs 29 0xa781a87181a7a187a165a67361737632a821a321827021303210a165a67382736173217380737632327021303210a397a3872173974173417031) = box27679_4_gram130_run0 :=
  box27679_4_gram130_run0_eq

def box27679_4_gram130 : Tree 12 := .close 29 0xa781a87181a7a187a165a67361737632a821a321827021303210a165a67382736173217380737632327021303210a397a3872173974173417031
private theorem box27679_4_gram130_checked : box27679_4_gram130.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram126_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram130_run (by decide +kernel)

def box27679_4_gram126 : Tree 12 := .split 4 0x3270914091434031 1 7 (-69842328056359) box27679_4_gram127 box27679_4_gram130
private theorem box27679_4_gram126_checked : box27679_4_gram126.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram125_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram126_run box27679_4_gram126_left_eq box27679_4_gram126_right_eq box27679_4_gram127_checked box27679_4_gram130_checked

private def box27679_4_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram125_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_4_gram131_run0 : Option (Grid 12) := box27679_4_gram131_run0Rows.map Grid.ofRows
private theorem box27679_4_gram131_run0_eq : (box27679_4_gram125_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_4_gram131_run0 := by decide +kernel

private theorem box27679_4_gram131_run : box27679_4_gram125_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_4_gram131_run0 :=
  box27679_4_gram131_run0_eq

def box27679_4_gram131 : Tree 12 := .close 1 0x7043
private theorem box27679_4_gram131_checked : box27679_4_gram131.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram125_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram131_run (by decide +kernel)

def box27679_4_gram125 : Tree 12 := .split 2 0x70317341 3 4 (180949087464410) box27679_4_gram126 box27679_4_gram131
private theorem box27679_4_gram125_checked : box27679_4_gram125.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram115_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram125_run box27679_4_gram125_left_eq box27679_4_gram125_right_eq box27679_4_gram126_checked box27679_4_gram131_checked

def box27679_4_gram115 : Tree 12 := .split 1 0xb384 1 7 (-80229805682049) box27679_4_gram116 box27679_4_gram125
theorem box27679_4_gram115_checked : box27679_4_gram115.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram71_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram115_run box27679_4_gram115_left_eq box27679_4_gram115_right_eq box27679_4_gram116_checked box27679_4_gram125_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
