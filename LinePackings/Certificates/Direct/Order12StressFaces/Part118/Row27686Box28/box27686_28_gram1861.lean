module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram1861_run : box27686_28_gram1837_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1837_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1837_right

private def box27686_28_gram1861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1837_right 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1861_left : Option (Grid 12) := box27686_28_gram1861_leftRows.map Grid.ofRows
private theorem box27686_28_gram1861_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1837_right 0 0 1 7 (-39887057426491) false = box27686_28_gram1861_left := by decide +kernel

private def box27686_28_gram1861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1837_right 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1861_right : Option (Grid 12) := box27686_28_gram1861_rightRows.map Grid.ofRows
private theorem box27686_28_gram1861_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1837_right 0 0 1 7 (-39887057426491) true = box27686_28_gram1861_right := by decide +kernel

private def box27686_28_gram1862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1861_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_28_gram1862_run0 : Option (Grid 12) := box27686_28_gram1862_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1862_run0_eq : (box27686_28_gram1861_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_28_gram1862_run0 := by decide +kernel

private theorem box27686_28_gram1862_run : box27686_28_gram1861_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_28_gram1862_run0 :=
  box27686_28_gram1862_run0_eq

private def box27686_28_gram1862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1862_run0 0 0 3 7 (97407459372753) false).map Grid.toRows)
private def box27686_28_gram1862_left : Option (Grid 12) := box27686_28_gram1862_leftRows.map Grid.ofRows
private theorem box27686_28_gram1862_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1862_run0 0 0 3 7 (97407459372753) false = box27686_28_gram1862_left := by decide +kernel

private def box27686_28_gram1862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1862_run0 0 0 3 7 (97407459372753) true).map Grid.toRows)
private def box27686_28_gram1862_right : Option (Grid 12) := box27686_28_gram1862_rightRows.map Grid.ofRows
private theorem box27686_28_gram1862_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1862_run0 0 0 3 7 (97407459372753) true = box27686_28_gram1862_right := by decide +kernel

private def box27686_28_gram1863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1862_left.bind (run row27686Orientation.signs 14 0x6372984084a0217380734031327087a38493a073a072a37143717031))).map Grid.toRows)
private def box27686_28_gram1863_run0 : Option (Grid 12) := box27686_28_gram1863_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1863_run0_eq : (box27686_28_gram1862_left.bind (run row27686Orientation.signs 14 0x6372984084a0217380734031327087a38493a073a072a37143717031)) = box27686_28_gram1863_run0 := by decide +kernel

private theorem box27686_28_gram1863_run : box27686_28_gram1862_left.bind (run row27686Orientation.signs 14 0x6372984084a0217380734031327087a38493a073a072a37143717031) = box27686_28_gram1863_run0 :=
  box27686_28_gram1863_run0_eq

private def box27686_28_gram1863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1863_run0 0 0 1 10 (113325084851051) false).map Grid.toRows)
private def box27686_28_gram1863_left : Option (Grid 12) := box27686_28_gram1863_leftRows.map Grid.ofRows
private theorem box27686_28_gram1863_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1863_run0 0 0 1 10 (113325084851051) false = box27686_28_gram1863_left := by decide +kernel

private def box27686_28_gram1863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1863_run0 0 0 1 10 (113325084851051) true).map Grid.toRows)
private def box27686_28_gram1863_right : Option (Grid 12) := box27686_28_gram1863_rightRows.map Grid.ofRows
private theorem box27686_28_gram1863_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1863_run0 0 0 1 10 (113325084851051) true = box27686_28_gram1863_right := by decide +kernel

private def box27686_28_gram1864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1863_left.bind (run row27686Orientation.signs 32 0x826186b996b896756175867176216175762161a59783a65376536352984063729571954184a021a0849381939783a273827352738073765391436372537132a087a3a073765375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1864_run0 : Option (Grid 12) := box27686_28_gram1864_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1864_run0_eq : (box27686_28_gram1863_left.bind (run row27686Orientation.signs 32 0x826186b996b896756175867176216175762161a59783a65376536352984063729571954184a021a0849381939783a273827352738073765391436372537132a087a3a073765375a154a1a471a371)) = box27686_28_gram1864_run0 := by decide +kernel

private def box27686_28_gram1864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1864_run0.bind (run row27686Orientation.signs 7 0x826186b996b89675617586717621))).map Grid.toRows)
private def box27686_28_gram1864_run32 : Option (Grid 12) := box27686_28_gram1864_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1864_run32_eq : (box27686_28_gram1864_run0.bind (run row27686Orientation.signs 7 0x826186b996b89675617586717621)) = box27686_28_gram1864_run32 := by decide +kernel

private theorem box27686_28_gram1864_run : box27686_28_gram1863_left.bind (run row27686Orientation.signs 39 0x826186b996b896756175867176216175762161a59783a65376536352984063729571954184a021a0849381939783a273827352738073765391436372537132a087a3a073765375a154a1a471a371) = box27686_28_gram1864_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x826186b996b896756175867176216175762161a59783a65376536352984063729571954184a021a0849381939783a273827352738073765391436372537132a087a3a073765375a154a1a471a371 box27686_28_gram1864_run0_eq (box27686_28_gram1864_run32_eq)

def box27686_28_gram1864 : Tree 12 := .close 39 0x826186b996b896756175867176216175762161a59783a65376536352984063729571954184a021a0849381939783a273827352738073765391436372537132a087a3a073765375a154a1a471a371
private theorem box27686_28_gram1864_checked : box27686_28_gram1864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1863_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1864_run (by decide +kernel)

private def box27686_28_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1863_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762186b996b896758675617598a395718621762121a0a94061a59753a65376536352954197838573a2738273527391436372537143a732a787a3a073765375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1865_run0 : Option (Grid 12) := box27686_28_gram1865_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1865_run0_eq : (box27686_28_gram1863_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762186b996b896758675617598a395718621762121a0a94061a59753a65376536352954197838573a2738273527391436372537143a732a787a3a073765375a154a1a471a371)) = box27686_28_gram1865_run0 := by decide +kernel

private def box27686_28_gram1865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1865_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758671762186b996b8))).map Grid.toRows)
private def box27686_28_gram1865_run32 : Option (Grid 12) := box27686_28_gram1865_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1865_run32_eq : (box27686_28_gram1865_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696758671762186b996b8)) = box27686_28_gram1865_run32 := by decide +kernel

private theorem box27686_28_gram1865_run : box27686_28_gram1863_right.bind (run row27686Orientation.signs 40 0x86b996b898b696758671762186b996b896758675617598a395718621762121a0a94061a59753a65376536352954197838573a2738273527391436372537143a732a787a3a073765375a154a1a471a371) = box27686_28_gram1865_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b696758671762186b996b896758675617598a395718621762121a0a94061a59753a65376536352954197838573a2738273527391436372537143a732a787a3a073765375a154a1a471a371 box27686_28_gram1865_run0_eq (box27686_28_gram1865_run32_eq)

def box27686_28_gram1865 : Tree 12 := .close 40 0x86b996b898b696758671762186b996b896758675617598a395718621762121a0a94061a59753a65376536352954197838573a2738273527391436372537143a732a787a3a073765375a154a1a471a371
private theorem box27686_28_gram1865_checked : box27686_28_gram1865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1863_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1865_run (by decide +kernel)

def box27686_28_gram1863 : Tree 12 := .split 14 0x6372984084a0217380734031327087a38493a073a072a37143717031 1 10 (113325084851051) box27686_28_gram1864 box27686_28_gram1865
private theorem box27686_28_gram1863_checked : box27686_28_gram1863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1862_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1863_run box27686_28_gram1863_left_eq box27686_28_gram1863_right_eq box27686_28_gram1864_checked box27686_28_gram1865_checked

private def box27686_28_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1862_right.bind (run row27686Orientation.signs 8 0x765391436372327032a7a072a3717031))).map Grid.toRows)
private def box27686_28_gram1866_run0 : Option (Grid 12) := box27686_28_gram1866_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1866_run0_eq : (box27686_28_gram1862_right.bind (run row27686Orientation.signs 8 0x765391436372327032a7a072a3717031)) = box27686_28_gram1866_run0 := by decide +kernel

private theorem box27686_28_gram1866_run : box27686_28_gram1862_right.bind (run row27686Orientation.signs 8 0x765391436372327032a7a072a3717031) = box27686_28_gram1866_run0 :=
  box27686_28_gram1866_run0_eq

private def box27686_28_gram1866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1866_run0 0 0 1 10 (113325084851051) false).map Grid.toRows)
private def box27686_28_gram1866_left : Option (Grid 12) := box27686_28_gram1866_leftRows.map Grid.ofRows
private theorem box27686_28_gram1866_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1866_run0 0 0 1 10 (113325084851051) false = box27686_28_gram1866_left := by decide +kernel

private def box27686_28_gram1866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1866_run0 0 0 1 10 (113325084851051) true).map Grid.toRows)
private def box27686_28_gram1866_right : Option (Grid 12) := box27686_28_gram1866_rightRows.map Grid.ofRows
private theorem box27686_28_gram1866_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1866_run0 0 0 1 10 (113325084851051) true = box27686_28_gram1866_right := by decide +kernel

private def box27686_28_gram1867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1866_left.bind (run row27686Orientation.signs 17 0x637298407653637284a08493527380735371403143a787a3a073765375a1a471a371))).map Grid.toRows)
private def box27686_28_gram1867_run0 : Option (Grid 12) := box27686_28_gram1867_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1867_run0_eq : (box27686_28_gram1866_left.bind (run row27686Orientation.signs 17 0x637298407653637284a08493527380735371403143a787a3a073765375a1a471a371)) = box27686_28_gram1867_run0 := by decide +kernel

private theorem box27686_28_gram1867_run : box27686_28_gram1866_left.bind (run row27686Orientation.signs 17 0x637298407653637284a08493527380735371403143a787a3a073765375a1a471a371) = box27686_28_gram1867_run0 :=
  box27686_28_gram1867_run0_eq

private def box27686_28_gram1867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1867_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram1867_left : Option (Grid 12) := box27686_28_gram1867_leftRows.map Grid.ofRows
private theorem box27686_28_gram1867_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1867_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram1867_left := by decide +kernel

private def box27686_28_gram1867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1867_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram1867_right : Option (Grid 12) := box27686_28_gram1867_rightRows.map Grid.ofRows
private theorem box27686_28_gram1867_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1867_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram1867_right := by decide +kernel

private def box27686_28_gram1868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1867_left.bind (run row27686Orientation.signs 32 0x93a8a39898b69675867597838573984395718571537197419541762184a021a0a94061a587a38193a983a2732173a0738073a65391439043a072635275a1a4715471a3715371437132717031))).map Grid.toRows)
private def box27686_28_gram1868_run0 : Option (Grid 12) := box27686_28_gram1868_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1868_run0_eq : (box27686_28_gram1867_left.bind (run row27686Orientation.signs 32 0x93a8a39898b69675867597838573984395718571537197419541762184a021a0a94061a587a38193a983a2732173a0738073a65391439043a072635275a1a4715471a3715371437132717031)) = box27686_28_gram1868_run0 := by decide +kernel

private def box27686_28_gram1868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1868_run0.bind (run row27686Orientation.signs 6 0x93a8a39898b6967586759783))).map Grid.toRows)
private def box27686_28_gram1868_run32 : Option (Grid 12) := box27686_28_gram1868_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1868_run32_eq : (box27686_28_gram1868_run0.bind (run row27686Orientation.signs 6 0x93a8a39898b6967586759783)) = box27686_28_gram1868_run32 := by decide +kernel

private theorem box27686_28_gram1868_run : box27686_28_gram1867_left.bind (run row27686Orientation.signs 38 0x93a8a39898b69675867597838573984395718571537197419541762184a021a0a94061a587a38193a983a2732173a0738073a65391439043a072635275a1a4715471a3715371437132717031) = box27686_28_gram1868_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x93a8a39898b69675867597838573984395718571537197419541762184a021a0a94061a587a38193a983a2732173a0738073a65391439043a072635275a1a4715471a3715371437132717031 box27686_28_gram1868_run0_eq (box27686_28_gram1868_run32_eq)

def box27686_28_gram1868 : Tree 12 := .close 38 0x93a8a39898b69675867597838573984395718571537197419541762184a021a0a94061a587a38193a983a2732173a0738073a65391439043a072635275a1a4715471a3715371437132717031
private theorem box27686_28_gram1868_checked : box27686_28_gram1868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1867_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1868_run (by decide +kernel)

private def box27686_28_gram1869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1867_right.bind (run row27686Orientation.signs 32 0x862121a0618086b960a996b89675867561758193978386738573a27382738073984376325371954184a063703270a94032a7a67587a3a073807376539143a072607275a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram1869_run0 : Option (Grid 12) := box27686_28_gram1869_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1869_run0_eq : (box27686_28_gram1867_right.bind (run row27686Orientation.signs 32 0x862121a0618086b960a996b89675867561758193978386738573a27382738073984376325371954184a063703270a94032a7a67587a3a073807376539143a072607275a1a4715471a3716371537143717031)) = box27686_28_gram1869_run0 := by decide +kernel

private def box27686_28_gram1869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1869_run0.bind (run row27686Orientation.signs 9 0x862121a0618086b960a996b8967586756175))).map Grid.toRows)
private def box27686_28_gram1869_run32 : Option (Grid 12) := box27686_28_gram1869_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1869_run32_eq : (box27686_28_gram1869_run0.bind (run row27686Orientation.signs 9 0x862121a0618086b960a996b8967586756175)) = box27686_28_gram1869_run32 := by decide +kernel

private theorem box27686_28_gram1869_run : box27686_28_gram1867_right.bind (run row27686Orientation.signs 41 0x862121a0618086b960a996b89675867561758193978386738573a27382738073984376325371954184a063703270a94032a7a67587a3a073807376539143a072607275a1a4715471a3716371537143717031) = box27686_28_gram1869_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x862121a0618086b960a996b89675867561758193978386738573a27382738073984376325371954184a063703270a94032a7a67587a3a073807376539143a072607275a1a4715471a3716371537143717031 box27686_28_gram1869_run0_eq (box27686_28_gram1869_run32_eq)

def box27686_28_gram1869 : Tree 12 := .close 41 0x862121a0618086b960a996b89675867561758193978386738573a27382738073984376325371954184a063703270a94032a7a67587a3a073807376539143a072607275a1a4715471a3716371537143717031
private theorem box27686_28_gram1869_checked : box27686_28_gram1869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1867_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1869_run (by decide +kernel)

def box27686_28_gram1867 : Tree 12 := .split 17 0x637298407653637284a08493527380735371403143a787a3a073765375a1a471a371 1 7 (-45441405010381) box27686_28_gram1868 box27686_28_gram1869
private theorem box27686_28_gram1867_checked : box27686_28_gram1867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1866_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1867_run box27686_28_gram1867_left_eq box27686_28_gram1867_right_eq box27686_28_gram1868_checked box27686_28_gram1869_checked

private def box27686_28_gram1870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1866_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198406175762184a061a5a653765363529571849352738073975391439043637252a1537195414031213043a732a787a3a0737653637275a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1870_run0 : Option (Grid 12) := box27686_28_gram1870_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1870_run0_eq : (box27686_28_gram1866_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762198406175762184a061a5a653765363529571849352738073975391439043637252a1537195414031213043a732a787a3a0737653637275a154a1a471a371)) = box27686_28_gram1870_run0 := by decide +kernel

private def box27686_28_gram1870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1870_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758671))).map Grid.toRows)
private def box27686_28_gram1870_run32 : Option (Grid 12) := box27686_28_gram1870_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1870_run32_eq : (box27686_28_gram1870_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758671)) = box27686_28_gram1870_run32 := by decide +kernel

private theorem box27686_28_gram1870_run : box27686_28_gram1866_right.bind (run row27686Orientation.signs 37 0x86b996b898b696758671762198406175762184a061a5a653765363529571849352738073975391439043637252a1537195414031213043a732a787a3a0737653637275a154a1a471a371) = box27686_28_gram1870_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b696758671762198406175762184a061a5a653765363529571849352738073975391439043637252a1537195414031213043a732a787a3a0737653637275a154a1a471a371 box27686_28_gram1870_run0_eq (box27686_28_gram1870_run32_eq)

def box27686_28_gram1870 : Tree 12 := .close 37 0x86b996b898b696758671762198406175762184a061a5a653765363529571849352738073975391439043637252a1537195414031213043a732a787a3a0737653637275a154a1a471a371
private theorem box27686_28_gram1870_checked : box27686_28_gram1870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1866_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1870_run (by decide +kernel)

def box27686_28_gram1866 : Tree 12 := .split 8 0x765391436372327032a7a072a3717031 1 10 (113325084851051) box27686_28_gram1867 box27686_28_gram1870
private theorem box27686_28_gram1866_checked : box27686_28_gram1866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1862_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1866_run box27686_28_gram1866_left_eq box27686_28_gram1866_right_eq box27686_28_gram1867_checked box27686_28_gram1870_checked

def box27686_28_gram1862 : Tree 12 := .split 3 0x43a7a471a371 3 7 (97407459372753) box27686_28_gram1863 box27686_28_gram1866
private theorem box27686_28_gram1862_checked : box27686_28_gram1862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1861_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1862_run box27686_28_gram1862_left_eq box27686_28_gram1862_right_eq box27686_28_gram1863_checked box27686_28_gram1866_checked

private def box27686_28_gram1871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1861_right.bind (run row27686Orientation.signs 5 0x507384715471537175a1))).map Grid.toRows)
private def box27686_28_gram1871_run0 : Option (Grid 12) := box27686_28_gram1871_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1871_run0_eq : (box27686_28_gram1861_right.bind (run row27686Orientation.signs 5 0x507384715471537175a1)) = box27686_28_gram1871_run0 := by decide +kernel

private theorem box27686_28_gram1871_run : box27686_28_gram1861_right.bind (run row27686Orientation.signs 5 0x507384715471537175a1) = box27686_28_gram1871_run0 :=
  box27686_28_gram1871_run0_eq

private def box27686_28_gram1871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1871_run0 0 0 3 7 (97407459372753) false).map Grid.toRows)
private def box27686_28_gram1871_left : Option (Grid 12) := box27686_28_gram1871_leftRows.map Grid.ofRows
private theorem box27686_28_gram1871_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1871_run0 0 0 3 7 (97407459372753) false = box27686_28_gram1871_left := by decide +kernel

private def box27686_28_gram1871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1871_run0 0 0 3 7 (97407459372753) true).map Grid.toRows)
private def box27686_28_gram1871_right : Option (Grid 12) := box27686_28_gram1871_rightRows.map Grid.ofRows
private theorem box27686_28_gram1871_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1871_run0 0 0 3 7 (97407459372753) true = box27686_28_gram1871_right := by decide +kernel

private def box27686_28_gram1872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1871_left.bind (run row27686Orientation.signs 14 0x6372405121737653637250a1327032a787a3a073a072a37153717031))).map Grid.toRows)
private def box27686_28_gram1872_run0 : Option (Grid 12) := box27686_28_gram1872_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1872_run0_eq : (box27686_28_gram1871_left.bind (run row27686Orientation.signs 14 0x6372405121737653637250a1327032a787a3a073a072a37153717031)) = box27686_28_gram1872_run0 := by decide +kernel

private theorem box27686_28_gram1872_run : box27686_28_gram1871_left.bind (run row27686Orientation.signs 14 0x6372405121737653637250a1327032a787a3a073a072a37153717031) = box27686_28_gram1872_run0 :=
  box27686_28_gram1872_run0_eq

private def box27686_28_gram1872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1872_run0 0 0 1 10 (113325084851051) false).map Grid.toRows)
private def box27686_28_gram1872_left : Option (Grid 12) := box27686_28_gram1872_leftRows.map Grid.ofRows
private theorem box27686_28_gram1872_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1872_run0 0 0 1 10 (113325084851051) false = box27686_28_gram1872_left := by decide +kernel

private def box27686_28_gram1872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1872_run0 0 0 1 10 (113325084851051) true).map Grid.toRows)
private def box27686_28_gram1872_right : Option (Grid 12) := box27686_28_gram1872_rightRows.map Grid.ofRows
private theorem box27686_28_gram1872_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1872_run0 0 0 1 10 (113325084851051) true = box27686_28_gram1872_right := by decide +kernel

private def box27686_28_gram1873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1872_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984086b996b898b6967561758671762184a098409740617581738073975387a1405195415031762184a061a581738073a6537653914363525371405143a721a787a3a273527375a154a150a1a471a371))).map Grid.toRows)
private def box27686_28_gram1873_run0 : Option (Grid 12) := box27686_28_gram1873_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1873_run0_eq : (box27686_28_gram1872_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671867163717621984086b996b898b6967561758671762184a098409740617581738073975387a1405195415031762184a061a581738073a6537653914363525371405143a721a787a3a273527375a154a150a1a471a371)) = box27686_28_gram1873_run0 := by decide +kernel

private def box27686_28_gram1873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1873_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b69671867163717621984086b996b898b69675617586717621))).map Grid.toRows)
private def box27686_28_gram1873_run32 : Option (Grid 12) := box27686_28_gram1873_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1873_run32_eq : (box27686_28_gram1873_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b69671867163717621984086b996b898b69675617586717621)) = box27686_28_gram1873_run32 := by decide +kernel

private theorem box27686_28_gram1873_run : box27686_28_gram1872_left.bind (run row27686Orientation.signs 48 0x63b996b8b39898b69671867163717621984086b996b898b6967561758671762184a098409740617581738073975387a1405195415031762184a061a581738073a6537653914363525371405143a721a787a3a273527375a154a150a1a471a371) = box27686_28_gram1873_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b996b8b39898b69671867163717621984086b996b898b6967561758671762184a098409740617581738073975387a1405195415031762184a061a581738073a6537653914363525371405143a721a787a3a273527375a154a150a1a471a371 box27686_28_gram1873_run0_eq (box27686_28_gram1873_run32_eq)

def box27686_28_gram1873 : Tree 12 := .close 48 0x63b996b8b39898b69671867163717621984086b996b898b6967561758671762184a098409740617581738073975387a1405195415031762184a061a581738073a6537653914363525371405143a721a787a3a273527375a154a150a1a471a371
private theorem box27686_28_gram1873_checked : box27686_28_gram1873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1872_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1873_run (by decide +kernel)

private def box27686_28_gram1874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1872_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198409740213086b996b821a7967586756175975340519541854150318621762184a032a098409740213061a58573a273827381738073a6539143635287a15371405184a032a043a732a721a787a3a2735273a0738073507375a154a150a1a471a371))).map Grid.toRows)
private def box27686_28_gram1874_run0 : Option (Grid 12) := box27686_28_gram1874_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1874_run0_eq : (box27686_28_gram1872_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762198409740213086b996b821a7967586756175975340519541854150318621762184a032a098409740213061a58573a273827381738073a6539143635287a15371405184a032a043a732a721a787a3a2735273a0738073507375a154a150a1a471a371)) = box27686_28_gram1874_run0 := by decide +kernel

private def box27686_28_gram1874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1874_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b6967563758671762198409740213086b996b821a7967586756175975340519541854150318621762184a0))).map Grid.toRows)
private def box27686_28_gram1874_run32 : Option (Grid 12) := box27686_28_gram1874_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1874_run32_eq : (box27686_28_gram1874_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b6967563758671762198409740213086b996b821a7967586756175975340519541854150318621762184a0)) = box27686_28_gram1874_run32 := by decide +kernel

private theorem box27686_28_gram1874_run : box27686_28_gram1872_right.bind (run row27686Orientation.signs 57 0x63b996b8b39898b6967563758671762198409740213086b996b821a7967586756175975340519541854150318621762184a032a098409740213061a58573a273827381738073a6539143635287a15371405184a032a043a732a721a787a3a2735273a0738073507375a154a150a1a471a371) = box27686_28_gram1874_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x63b996b8b39898b6967563758671762198409740213086b996b821a7967586756175975340519541854150318621762184a032a098409740213061a58573a273827381738073a6539143635287a15371405184a032a043a732a721a787a3a2735273a0738073507375a154a150a1a471a371 box27686_28_gram1874_run0_eq (box27686_28_gram1874_run32_eq)

def box27686_28_gram1874 : Tree 12 := .close 57 0x63b996b8b39898b6967563758671762198409740213086b996b821a7967586756175975340519541854150318621762184a032a098409740213061a58573a273827381738073a6539143635287a15371405184a032a043a732a721a787a3a2735273a0738073507375a154a150a1a471a371
private theorem box27686_28_gram1874_checked : box27686_28_gram1874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1872_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1874_run (by decide +kernel)

def box27686_28_gram1872 : Tree 12 := .split 14 0x6372405121737653637250a1327032a787a3a073a072a37153717031 1 10 (113325084851051) box27686_28_gram1873 box27686_28_gram1874
private theorem box27686_28_gram1872_checked : box27686_28_gram1872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1871_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1872_run box27686_28_gram1872_left_eq box27686_28_gram1872_right_eq box27686_28_gram1873_checked box27686_28_gram1874_checked

private def box27686_28_gram1875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1871_right.bind (run row27686Orientation.signs 16 0x6320602161202130527340515031327032a787a35073a0726072a37153717031))).map Grid.toRows)
private def box27686_28_gram1875_run0 : Option (Grid 12) := box27686_28_gram1875_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1875_run0_eq : (box27686_28_gram1871_right.bind (run row27686Orientation.signs 16 0x6320602161202130527340515031327032a787a35073a0726072a37153717031)) = box27686_28_gram1875_run0 := by decide +kernel

private theorem box27686_28_gram1875_run : box27686_28_gram1871_right.bind (run row27686Orientation.signs 16 0x6320602161202130527340515031327032a787a35073a0726072a37153717031) = box27686_28_gram1875_run0 :=
  box27686_28_gram1875_run0_eq

private def box27686_28_gram1875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1875_run0 0 0 1 10 (113325084851051) false).map Grid.toRows)
private def box27686_28_gram1875_left : Option (Grid 12) := box27686_28_gram1875_leftRows.map Grid.ofRows
private theorem box27686_28_gram1875_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1875_run0 0 0 1 10 (113325084851051) false = box27686_28_gram1875_left := by decide +kernel

private def box27686_28_gram1875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1875_run0 0 0 1 10 (113325084851051) true).map Grid.toRows)
private def box27686_28_gram1875_right : Option (Grid 12) := box27686_28_gram1875_rightRows.map Grid.ofRows
private theorem box27686_28_gram1875_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1875_run0 0 0 1 10 (113325084851051) true = box27686_28_gram1875_right := by decide +kernel

private def box27686_28_gram1876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1875_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582738173975387a1867195417621974098306175817380739143762143a721a761a587a3a273a6537653635287a175a154a152a1a471a371))).map Grid.toRows)
private def box27686_28_gram1876_run0 : Option (Grid 12) := box27686_28_gram1876_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1876_run0_eq : (box27686_28_gram1875_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617582738173975387a1867195417621974098306175817380739143762143a721a761a587a3a273a6537653635287a175a154a152a1a471a371)) = box27686_28_gram1876_run0 := by decide +kernel

private def box27686_28_gram1876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1876_run0.bind (run row27686Orientation.signs 2 0x826186b9))).map Grid.toRows)
private def box27686_28_gram1876_run32 : Option (Grid 12) := box27686_28_gram1876_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1876_run32_eq : (box27686_28_gram1876_run0.bind (run row27686Orientation.signs 2 0x826186b9)) = box27686_28_gram1876_run32 := by decide +kernel

private theorem box27686_28_gram1876_run : box27686_28_gram1875_left.bind (run row27686Orientation.signs 34 0x826186b996b898b69675617582738173975387a1867195417621974098306175817380739143762143a721a761a587a3a273a6537653635287a175a154a152a1a471a371) = box27686_28_gram1876_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x826186b996b898b69675617582738173975387a1867195417621974098306175817380739143762143a721a761a587a3a273a6537653635287a175a154a152a1a471a371 box27686_28_gram1876_run0_eq (box27686_28_gram1876_run32_eq)

def box27686_28_gram1876 : Tree 12 := .close 34 0x826186b996b898b69675617582738173975387a1867195417621974098306175817380739143762143a721a761a587a3a273a6537653635287a175a154a152a1a471a371
private theorem box27686_28_gram1876_checked : box27686_28_gram1876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1875_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1876_run (by decide +kernel)

private def box27686_28_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1875_right.bind (run row27686Orientation.signs 32 0x82612130321086b996b821a798b6967586756175857382738173975387a1a271954185418621762184a082a0984097402130321021a761a581738073a6539143635252a15371a271405184a032a0213043a732a721a787a3a2735273a073807375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1877_run0 : Option (Grid 12) := box27686_28_gram1877_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1877_run0_eq : (box27686_28_gram1875_right.bind (run row27686Orientation.signs 32 0x82612130321086b996b821a798b6967586756175857382738173975387a1a271954185418621762184a082a0984097402130321021a761a581738073a6539143635252a15371a271405184a032a0213043a732a721a787a3a2735273a073807375a154a1a471a371)) = box27686_28_gram1877_run0 := by decide +kernel

private def box27686_28_gram1877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1877_run0.bind (run row27686Orientation.signs 20 0x82612130321086b996b821a798b6967586756175857382738173975387a1a2719541854186217621))).map Grid.toRows)
private def box27686_28_gram1877_run32 : Option (Grid 12) := box27686_28_gram1877_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1877_run32_eq : (box27686_28_gram1877_run0.bind (run row27686Orientation.signs 20 0x82612130321086b996b821a798b6967586756175857382738173975387a1a2719541854186217621)) = box27686_28_gram1877_run32 := by decide +kernel

private theorem box27686_28_gram1877_run : box27686_28_gram1875_right.bind (run row27686Orientation.signs 52 0x82612130321086b996b821a798b6967586756175857382738173975387a1a271954185418621762184a082a0984097402130321021a761a581738073a6539143635252a15371a271405184a032a0213043a732a721a787a3a2735273a073807375a154a1a471a371) = box27686_28_gram1877_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x82612130321086b996b821a798b6967586756175857382738173975387a1a271954185418621762184a082a0984097402130321021a761a581738073a6539143635252a15371a271405184a032a0213043a732a721a787a3a2735273a073807375a154a1a471a371 box27686_28_gram1877_run0_eq (box27686_28_gram1877_run32_eq)

def box27686_28_gram1877 : Tree 12 := .close 52 0x82612130321086b996b821a798b6967586756175857382738173975387a1a271954185418621762184a082a0984097402130321021a761a581738073a6539143635252a15371a271405184a032a0213043a732a721a787a3a2735273a073807375a154a1a471a371
private theorem box27686_28_gram1877_checked : box27686_28_gram1877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1875_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1877_run (by decide +kernel)

def box27686_28_gram1875 : Tree 12 := .split 16 0x6320602161202130527340515031327032a787a35073a0726072a37153717031 1 10 (113325084851051) box27686_28_gram1876 box27686_28_gram1877
private theorem box27686_28_gram1875_checked : box27686_28_gram1875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1871_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1875_run box27686_28_gram1875_left_eq box27686_28_gram1875_right_eq box27686_28_gram1876_checked box27686_28_gram1877_checked

def box27686_28_gram1871 : Tree 12 := .split 5 0x507384715471537175a1 3 7 (97407459372753) box27686_28_gram1872 box27686_28_gram1875
private theorem box27686_28_gram1871_checked : box27686_28_gram1871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1861_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1871_run box27686_28_gram1871_left_eq box27686_28_gram1871_right_eq box27686_28_gram1872_checked box27686_28_gram1875_checked

def box27686_28_gram1861 : Tree 12 := .split 0 0x0 1 7 (-39887057426491) box27686_28_gram1862 box27686_28_gram1871
theorem box27686_28_gram1861_checked : box27686_28_gram1861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1837_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1861_run box27686_28_gram1861_left_eq box27686_28_gram1861_right_eq box27686_28_gram1862_checked box27686_28_gram1871_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
