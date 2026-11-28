module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1810_right.bind (run row27686Orientation.signs 5 0x954175a154a1a471a351))).map Grid.toRows)
private def box27686_23_gram1858_run0 : Option (Grid 12) := box27686_23_gram1858_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1858_run0_eq : (box27686_23_gram1810_right.bind (run row27686Orientation.signs 5 0x954175a154a1a471a351)) = box27686_23_gram1858_run0 := by decide +kernel

private theorem box27686_23_gram1858_run : box27686_23_gram1810_right.bind (run row27686Orientation.signs 5 0x954175a154a1a471a351) = box27686_23_gram1858_run0 :=
  box27686_23_gram1858_run0_eq

private def box27686_23_gram1858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1858_run0 0 0 3 7 (89859350602758) false).map Grid.toRows)
private def box27686_23_gram1858_left : Option (Grid 12) := box27686_23_gram1858_leftRows.map Grid.ofRows
private theorem box27686_23_gram1858_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1858_run0 0 0 3 7 (89859350602758) false = box27686_23_gram1858_left := by decide +kernel

private def box27686_23_gram1858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1858_run0 0 0 3 7 (89859350602758) true).map Grid.toRows)
private def box27686_23_gram1858_right : Option (Grid 12) := box27686_23_gram1858_rightRows.map Grid.ofRows
private theorem box27686_23_gram1858_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1858_run0 0 0 3 7 (89859350602758) true = box27686_23_gram1858_right := by decide +kernel

private def box27686_23_gram1859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1858_left.bind (run row27686Orientation.signs 3 0x5073705175a3))).map Grid.toRows)
private def box27686_23_gram1859_run0 : Option (Grid 12) := box27686_23_gram1859_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1859_run0_eq : (box27686_23_gram1858_left.bind (run row27686Orientation.signs 3 0x5073705175a3)) = box27686_23_gram1859_run0 := by decide +kernel

private theorem box27686_23_gram1859_run : box27686_23_gram1858_left.bind (run row27686Orientation.signs 3 0x5073705175a3) = box27686_23_gram1859_run0 :=
  box27686_23_gram1859_run0_eq

private def box27686_23_gram1859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1859_run0 0 0 1 10 (185448702706801) false).map Grid.toRows)
private def box27686_23_gram1859_left : Option (Grid 12) := box27686_23_gram1859_leftRows.map Grid.ofRows
private theorem box27686_23_gram1859_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1859_run0 0 0 1 10 (185448702706801) false = box27686_23_gram1859_left := by decide +kernel

private def box27686_23_gram1859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1859_run0 0 0 1 10 (185448702706801) true).map Grid.toRows)
private def box27686_23_gram1859_right : Option (Grid 12) := box27686_23_gram1859_rightRows.map Grid.ofRows
private theorem box27686_23_gram1859_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1859_run0 0 0 1 10 (185448702706801) true = box27686_23_gram1859_right := by decide +kernel

private def box27686_23_gram1860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1859_left.bind (run row27686Orientation.signs 7 0x75a3a351534143a780a15471a051))).map Grid.toRows)
private def box27686_23_gram1860_run0 : Option (Grid 12) := box27686_23_gram1860_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1860_run0_eq : (box27686_23_gram1859_left.bind (run row27686Orientation.signs 7 0x75a3a351534143a780a15471a051)) = box27686_23_gram1860_run0 := by decide +kernel

private theorem box27686_23_gram1860_run : box27686_23_gram1859_left.bind (run row27686Orientation.signs 7 0x75a3a351534143a780a15471a051) = box27686_23_gram1860_run0 :=
  box27686_23_gram1860_run0_eq

private def box27686_23_gram1860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1860_run0 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram1860_left : Option (Grid 12) := box27686_23_gram1860_leftRows.map Grid.ofRows
private theorem box27686_23_gram1860_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1860_run0 0 0 1 7 (-94359057447180) false = box27686_23_gram1860_left := by decide +kernel

private def box27686_23_gram1860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1860_run0 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram1860_right : Option (Grid 12) := box27686_23_gram1860_rightRows.map Grid.ofRows
private theorem box27686_23_gram1860_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1860_run0 0 0 1 7 (-94359057447180) true = box27686_23_gram1860_right := by decide +kernel

private def box27686_23_gram1861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1860_left.bind (run row27686Orientation.signs 4 0xa573537173517531))).map Grid.toRows)
private def box27686_23_gram1861_run0 : Option (Grid 12) := box27686_23_gram1861_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1861_run0_eq : (box27686_23_gram1860_left.bind (run row27686Orientation.signs 4 0xa573537173517531)) = box27686_23_gram1861_run0 := by decide +kernel

private theorem box27686_23_gram1861_run : box27686_23_gram1860_left.bind (run row27686Orientation.signs 4 0xa573537173517531) = box27686_23_gram1861_run0 :=
  box27686_23_gram1861_run0_eq

def box27686_23_gram1861 : Tree 12 := .close 4 0xa573537173517531
private theorem box27686_23_gram1861_checked : box27686_23_gram1861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1860_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1861_run (by decide +kernel)

private def box27686_23_gram1862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1860_right.bind (run row27686Orientation.signs 17 0x75a35371a35175a397535371a35175a35371a35175a35371327075a3a35153717051))).map Grid.toRows)
private def box27686_23_gram1862_run0 : Option (Grid 12) := box27686_23_gram1862_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1862_run0_eq : (box27686_23_gram1860_right.bind (run row27686Orientation.signs 17 0x75a35371a35175a397535371a35175a35371a35175a35371327075a3a35153717051)) = box27686_23_gram1862_run0 := by decide +kernel

private theorem box27686_23_gram1862_run : box27686_23_gram1860_right.bind (run row27686Orientation.signs 17 0x75a35371a35175a397535371a35175a35371a35175a35371327075a3a35153717051) = box27686_23_gram1862_run0 :=
  box27686_23_gram1862_run0_eq

private def box27686_23_gram1862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1862_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
private def box27686_23_gram1862_left : Option (Grid 12) := box27686_23_gram1862_leftRows.map Grid.ofRows
private theorem box27686_23_gram1862_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1862_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1862_left := by decide +kernel

private def box27686_23_gram1862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1862_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
private def box27686_23_gram1862_right : Option (Grid 12) := box27686_23_gram1862_rightRows.map Grid.ofRows
private theorem box27686_23_gram1862_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1862_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1862_right := by decide +kernel

private def box27686_23_gram1863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1862_left.bind (run row27686Orientation.signs 32 0x32a775a3a27352735371a35132a032a775a3a2735371a351a051503132a075a3a2735371a351a05132a032a775a3a2735371a35175a35371a351503132a075a3a2735371a35132a075a3a27363725371a35132a032a7a67575a3a27376a25371a35132a775a3a2735371a35132a075a3a2735371a35132a775a35371a35132a075a3a2735371a351))).map Grid.toRows)
private def box27686_23_gram1863_run0 : Option (Grid 12) := box27686_23_gram1863_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1863_run0_eq : (box27686_23_gram1862_left.bind (run row27686Orientation.signs 32 0x32a775a3a27352735371a35132a032a775a3a2735371a351a051503132a075a3a2735371a351a05132a032a775a3a2735371a35175a35371a351503132a075a3a2735371a35132a075a3a27363725371a35132a032a7a67575a3a27376a25371a35132a775a3a2735371a35132a075a3a2735371a35132a775a35371a35132a075a3a2735371a351)) = box27686_23_gram1863_run0 := by decide +kernel

private def box27686_23_gram1863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1863_run0.bind (run row27686Orientation.signs 32 0x32a775a3a27352735371a35132a032a775a3a2735371a351a051503132a075a3a2735371a351a05132a032a775a3a2735371a35175a35371a351503132a075a3a2735371a35132a0))).map Grid.toRows)
private def box27686_23_gram1863_run32 : Option (Grid 12) := box27686_23_gram1863_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1863_run32_eq : (box27686_23_gram1863_run0.bind (run row27686Orientation.signs 32 0x32a775a3a27352735371a35132a032a775a3a2735371a351a051503132a075a3a2735371a351a05132a032a775a3a2735371a35175a35371a351503132a075a3a2735371a35132a0)) = box27686_23_gram1863_run32 := by decide +kernel

private def box27686_23_gram1863_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1863_run32.bind (run row27686Orientation.signs 4 0x32a775a3a2735273))).map Grid.toRows)
private def box27686_23_gram1863_run64 : Option (Grid 12) := box27686_23_gram1863_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1863_run64_eq : (box27686_23_gram1863_run32.bind (run row27686Orientation.signs 4 0x32a775a3a2735273)) = box27686_23_gram1863_run64 := by decide +kernel

private theorem box27686_23_gram1863_run : box27686_23_gram1862_left.bind (run row27686Orientation.signs 68 0x32a775a3a27352735371a35132a032a775a3a2735371a351a051503132a075a3a2735371a351a05132a032a775a3a2735371a35175a35371a351503132a075a3a2735371a35132a075a3a27363725371a35132a032a7a67575a3a27376a25371a35132a775a3a2735371a35132a075a3a2735371a35132a775a35371a35132a075a3a2735371a351) = box27686_23_gram1863_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x32a775a3a27352735371a35132a032a775a3a2735371a351a051503132a075a3a2735371a351a05132a032a775a3a2735371a35175a35371a351503132a075a3a2735371a35132a075a3a27363725371a35132a032a7a67575a3a27376a25371a35132a775a3a2735371a35132a075a3a2735371a35132a775a35371a35132a075a3a2735371a351 box27686_23_gram1863_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x32a775a3a27352735371a35132a032a775a3a2735371a351a051503132a075a3a2735371a351a05132a032a775a3a2735371a35175a35371a351503132a075a3a2735371a35132a0 box27686_23_gram1863_run32_eq (box27686_23_gram1863_run64_eq))

private def box27686_23_gram1863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1863_run64 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1863_left : Option (Grid 12) := box27686_23_gram1863_leftRows.map Grid.ofRows
private theorem box27686_23_gram1863_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1863_run64 0 0 1 7 (-82972851789727) false = box27686_23_gram1863_left := by decide +kernel

private def box27686_23_gram1863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1863_run64 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1863_right : Option (Grid 12) := box27686_23_gram1863_rightRows.map Grid.ofRows
private theorem box27686_23_gram1863_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1863_run64 0 0 1 7 (-82972851789727) true = box27686_23_gram1863_right := by decide +kernel

private def box27686_23_gram1864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1863_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_23_gram1864_run0 : Option (Grid 12) := box27686_23_gram1864_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1864_run0_eq : (box27686_23_gram1863_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_23_gram1864_run0 := by decide +kernel

private theorem box27686_23_gram1864_run : box27686_23_gram1863_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_23_gram1864_run0 :=
  box27686_23_gram1864_run0_eq

def box27686_23_gram1864 : Tree 12 := .close 2 0xa1757531
private theorem box27686_23_gram1864_checked : box27686_23_gram1864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1863_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1864_run (by decide +kernel)

private def box27686_23_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1863_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637575a3954354715371a3518621762198409740213086b996b843a732a798b695769675617575a381a380a3a2738273954380a1847154715371a351a0515031403186217621327098409740213086b943a732a795769675617587a375a381a380a3a27382739543a07280a1847154715371a351a051705154315031403176213270984097409540213043a732a761a587a375a381a380a3a273a6537653a07284715371a351a0517051543150314031a6213270213084a743a732a761a587a375a381a3a273a6536352a471637153714371a3517051703132a0))).map Grid.toRows)
private def box27686_23_gram1865_run0 : Option (Grid 12) := box27686_23_gram1865_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1865_run0_eq : (box27686_23_gram1863_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637575a3954354715371a3518621762198409740213086b996b843a732a798b695769675617575a381a380a3a2738273954380a1847154715371a351a0515031403186217621327098409740213086b943a732a795769675617587a375a381a380a3a27382739543a07280a1847154715371a351a051705154315031403176213270984097409540213043a732a761a587a375a381a380a3a273a6537653a07284715371a351a0517051543150314031a6213270213084a743a732a761a587a375a381a3a273a6536352a471637153714371a3517051703132a0)) = box27686_23_gram1865_run0 := by decide +kernel

private def box27686_23_gram1865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1865_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637575a3954354715371a3518621762198409740213086b996b843a732a798b695769675617575a381a380a3a2738273954380a1847154715371a351a0515031403186217621327098409740213086b943a732a795769675617587a375a381a380a3a27382739543a07280a1847154715371a351a051705154315031403176213270984097409540213043a732a761a587a375a381a380a3a273))).map Grid.toRows)
private def box27686_23_gram1865_run32 : Option (Grid 12) := box27686_23_gram1865_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1865_run32_eq : (box27686_23_gram1865_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637575a3954354715371a3518621762198409740213086b996b843a732a798b695769675617575a381a380a3a2738273954380a1847154715371a351a0515031403186217621327098409740213086b943a732a795769675617587a375a381a380a3a27382739543a07280a1847154715371a351a051705154315031403176213270984097409540213043a732a761a587a375a381a380a3a273)) = box27686_23_gram1865_run32 := by decide +kernel

private def box27686_23_gram1865_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1865_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637575a3954354715371a3518621762198409740213086b996b843a732a798b695769675617575a381a380a3a2738273954380a1847154715371a351a0515031403186217621327098409740213086b943a732a7957696756175))).map Grid.toRows)
private def box27686_23_gram1865_run64 : Option (Grid 12) := box27686_23_gram1865_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1865_run64_eq : (box27686_23_gram1865_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637575a3954354715371a3518621762198409740213086b996b843a732a798b695769675617575a381a380a3a2738273954380a1847154715371a351a0515031403186217621327098409740213086b943a732a7957696756175)) = box27686_23_gram1865_run64 := by decide +kernel

private def box27686_23_gram1865_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1865_run64.bind (run row27686Orientation.signs 18 0x63b996b8b39898b69675637575a3954354715371a3518621762198409740213086b996b8))).map Grid.toRows)
private def box27686_23_gram1865_run96 : Option (Grid 12) := box27686_23_gram1865_run96Rows.map Grid.ofRows
private theorem box27686_23_gram1865_run96_eq : (box27686_23_gram1865_run64.bind (run row27686Orientation.signs 18 0x63b996b8b39898b69675637575a3954354715371a3518621762198409740213086b996b8)) = box27686_23_gram1865_run96 := by decide +kernel

private theorem box27686_23_gram1865_run : box27686_23_gram1863_right.bind (run row27686Orientation.signs 114 0x63b996b8b39898b69675637575a3954354715371a3518621762198409740213086b996b843a732a798b695769675617575a381a380a3a2738273954380a1847154715371a351a0515031403186217621327098409740213086b943a732a795769675617587a375a381a380a3a27382739543a07280a1847154715371a351a051705154315031403176213270984097409540213043a732a761a587a375a381a380a3a273a6537653a07284715371a351a0517051543150314031a6213270213084a743a732a761a587a375a381a3a273a6536352a471637153714371a3517051703132a0) = box27686_23_gram1865_run96 :=
  run_from_eq row27686Orientation.signs 32 82 0x63b996b8b39898b69675637575a3954354715371a3518621762198409740213086b996b843a732a798b695769675617575a381a380a3a2738273954380a1847154715371a351a0515031403186217621327098409740213086b943a732a795769675617587a375a381a380a3a27382739543a07280a1847154715371a351a051705154315031403176213270984097409540213043a732a761a587a375a381a380a3a273a6537653a07284715371a351a0517051543150314031a6213270213084a743a732a761a587a375a381a3a273a6536352a471637153714371a3517051703132a0 box27686_23_gram1865_run0_eq (run_from_eq row27686Orientation.signs 32 50 0x63b996b8b39898b69675637575a3954354715371a3518621762198409740213086b996b843a732a798b695769675617575a381a380a3a2738273954380a1847154715371a351a0515031403186217621327098409740213086b943a732a795769675617587a375a381a380a3a27382739543a07280a1847154715371a351a051705154315031403176213270984097409540213043a732a761a587a375a381a380a3a273 box27686_23_gram1865_run32_eq (run_from_eq row27686Orientation.signs 32 18 0x63b996b8b39898b69675637575a3954354715371a3518621762198409740213086b996b843a732a798b695769675617575a381a380a3a2738273954380a1847154715371a351a0515031403186217621327098409740213086b943a732a7957696756175 box27686_23_gram1865_run64_eq (box27686_23_gram1865_run96_eq)))

def box27686_23_gram1865 : Tree 12 := .close 114 0x63b996b8b39898b69675637575a3954354715371a3518621762198409740213086b996b843a732a798b695769675617575a381a380a3a2738273954380a1847154715371a351a0515031403186217621327098409740213086b943a732a795769675617587a375a381a380a3a27382739543a07280a1847154715371a351a051705154315031403176213270984097409540213043a732a761a587a375a381a380a3a273a6537653a07284715371a351a0517051543150314031a6213270213084a743a732a761a587a375a381a3a273a6536352a471637153714371a3517051703132a0
private theorem box27686_23_gram1865_checked : box27686_23_gram1865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1863_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1865_run (by decide +kernel)

def box27686_23_gram1863 : Tree 12 := .split 68 0x32a775a3a27352735371a35132a032a775a3a2735371a351a051503132a075a3a2735371a351a05132a032a775a3a2735371a35175a35371a351503132a075a3a2735371a35132a075a3a27363725371a35132a032a7a67575a3a27376a25371a35132a775a3a2735371a35132a075a3a2735371a35132a775a35371a35132a075a3a2735371a351 1 7 (-82972851789727) box27686_23_gram1864 box27686_23_gram1865
private theorem box27686_23_gram1863_checked : box27686_23_gram1863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1862_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1863_run box27686_23_gram1863_left_eq box27686_23_gram1863_right_eq box27686_23_gram1864_checked box27686_23_gram1865_checked

private def box27686_23_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1862_right.bind (run row27686Orientation.signs 6 0xa031a37575a35371a3517531))).map Grid.toRows)
private def box27686_23_gram1866_run0 : Option (Grid 12) := box27686_23_gram1866_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1866_run0_eq : (box27686_23_gram1862_right.bind (run row27686Orientation.signs 6 0xa031a37575a35371a3517531)) = box27686_23_gram1866_run0 := by decide +kernel

private theorem box27686_23_gram1866_run : box27686_23_gram1862_right.bind (run row27686Orientation.signs 6 0xa031a37575a35371a3517531) = box27686_23_gram1866_run0 :=
  box27686_23_gram1866_run0_eq

def box27686_23_gram1866 : Tree 12 := .close 6 0xa031a37575a35371a3517531
private theorem box27686_23_gram1866_checked : box27686_23_gram1866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1862_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1866_run (by decide +kernel)

def box27686_23_gram1862 : Tree 12 := .split 17 0x75a35371a35175a397535371a35175a35371a35175a35371327075a3a35153717051 3 7 (78023174260863) box27686_23_gram1863 box27686_23_gram1866
private theorem box27686_23_gram1862_checked : box27686_23_gram1862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1860_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1862_run box27686_23_gram1862_left_eq box27686_23_gram1862_right_eq box27686_23_gram1863_checked box27686_23_gram1866_checked

def box27686_23_gram1860 : Tree 12 := .split 7 0x75a3a351534143a780a15471a051 1 7 (-94359057447180) box27686_23_gram1861 box27686_23_gram1862
private theorem box27686_23_gram1860_checked : box27686_23_gram1860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1859_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1860_run box27686_23_gram1860_left_eq box27686_23_gram1860_right_eq box27686_23_gram1861_checked box27686_23_gram1862_checked

private def box27686_23_gram1867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1859_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_23_gram1867_run0 : Option (Grid 12) := box27686_23_gram1867_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1867_run0_eq : (box27686_23_gram1859_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_23_gram1867_run0 := by decide +kernel

private theorem box27686_23_gram1867_run : box27686_23_gram1859_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_23_gram1867_run0 :=
  box27686_23_gram1867_run0_eq

def box27686_23_gram1867 : Tree 12 := .close 1 0xa031
private theorem box27686_23_gram1867_checked : box27686_23_gram1867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1859_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1867_run (by decide +kernel)

def box27686_23_gram1859 : Tree 12 := .split 3 0x5073705175a3 1 10 (185448702706801) box27686_23_gram1860 box27686_23_gram1867
private theorem box27686_23_gram1859_checked : box27686_23_gram1859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1858_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1859_run box27686_23_gram1859_left_eq box27686_23_gram1859_right_eq box27686_23_gram1860_checked box27686_23_gram1867_checked

private def box27686_23_gram1868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1858_right.bind (run row27686Orientation.signs 3 0xa17575a37531))).map Grid.toRows)
private def box27686_23_gram1868_run0 : Option (Grid 12) := box27686_23_gram1868_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1868_run0_eq : (box27686_23_gram1858_right.bind (run row27686Orientation.signs 3 0xa17575a37531)) = box27686_23_gram1868_run0 := by decide +kernel

private theorem box27686_23_gram1868_run : box27686_23_gram1858_right.bind (run row27686Orientation.signs 3 0xa17575a37531) = box27686_23_gram1868_run0 :=
  box27686_23_gram1868_run0_eq

def box27686_23_gram1868 : Tree 12 := .close 3 0xa17575a37531
private theorem box27686_23_gram1868_checked : box27686_23_gram1868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1858_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1868_run (by decide +kernel)

def box27686_23_gram1858 : Tree 12 := .split 5 0x954175a154a1a471a351 3 7 (89859350602758) box27686_23_gram1859 box27686_23_gram1868
theorem box27686_23_gram1858_checked : box27686_23_gram1858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1810_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1858_run box27686_23_gram1858_left_eq box27686_23_gram1858_right_eq box27686_23_gram1859_checked box27686_23_gram1868_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
