module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box14.Bounds

/-! # Gram checks for row 21991 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21991_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram4_left.bind (run row21991Orientation.signs 5 0x21533210215332102153))).map Grid.toRows)
private def box21991_14_gram5_run0 : Option (Grid 12) := box21991_14_gram5_run0Rows.map Grid.ofRows
private theorem box21991_14_gram5_run0_eq : (box21991_14_gram4_left.bind (run row21991Orientation.signs 5 0x21533210215332102153)) = box21991_14_gram5_run0 := by decide +kernel

private theorem box21991_14_gram5_run : box21991_14_gram4_left.bind (run row21991Orientation.signs 5 0x21533210215332102153) = box21991_14_gram5_run0 :=
  box21991_14_gram5_run0_eq

private def box21991_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram5_run0 0 0 0 7 (173449165469531) false).map Grid.toRows)
private def box21991_14_gram5_left : Option (Grid 12) := box21991_14_gram5_leftRows.map Grid.ofRows
private theorem box21991_14_gram5_left_eq : splitChild? row21991Orientation.signs box21991_14_gram5_run0 0 0 0 7 (173449165469531) false = box21991_14_gram5_left := by decide +kernel

private def box21991_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram5_run0 0 0 0 7 (173449165469531) true).map Grid.toRows)
private def box21991_14_gram5_right : Option (Grid 12) := box21991_14_gram5_rightRows.map Grid.ofRows
private theorem box21991_14_gram5_right_eq : splitChild? row21991Orientation.signs box21991_14_gram5_run0 0 0 0 7 (173449165469531) true = box21991_14_gram5_right := by decide +kernel

private def box21991_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram5_left.bind (run row21991Orientation.signs 1 0x8270))).map Grid.toRows)
private def box21991_14_gram6_run0 : Option (Grid 12) := box21991_14_gram6_run0Rows.map Grid.ofRows
private theorem box21991_14_gram6_run0_eq : (box21991_14_gram5_left.bind (run row21991Orientation.signs 1 0x8270)) = box21991_14_gram6_run0 := by decide +kernel

private theorem box21991_14_gram6_run : box21991_14_gram5_left.bind (run row21991Orientation.signs 1 0x8270) = box21991_14_gram6_run0 :=
  box21991_14_gram6_run0_eq

private def box21991_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram6_run0 0 0 0 8 (115570253390701) false).map Grid.toRows)
private def box21991_14_gram6_left : Option (Grid 12) := box21991_14_gram6_leftRows.map Grid.ofRows
private theorem box21991_14_gram6_left_eq : splitChild? row21991Orientation.signs box21991_14_gram6_run0 0 0 0 8 (115570253390701) false = box21991_14_gram6_left := by decide +kernel

private def box21991_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram6_run0 0 0 0 8 (115570253390701) true).map Grid.toRows)
private def box21991_14_gram6_right : Option (Grid 12) := box21991_14_gram6_rightRows.map Grid.ofRows
private theorem box21991_14_gram6_right_eq : splitChild? row21991Orientation.signs box21991_14_gram6_run0 0 0 0 8 (115570253390701) true = box21991_14_gram6_right := by decide +kernel

private def box21991_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram6_left.bind (run row21991Orientation.signs 2 0x50212180))).map Grid.toRows)
private def box21991_14_gram7_run0 : Option (Grid 12) := box21991_14_gram7_run0Rows.map Grid.ofRows
private theorem box21991_14_gram7_run0_eq : (box21991_14_gram6_left.bind (run row21991Orientation.signs 2 0x50212180)) = box21991_14_gram7_run0 := by decide +kernel

private theorem box21991_14_gram7_run : box21991_14_gram6_left.bind (run row21991Orientation.signs 2 0x50212180) = box21991_14_gram7_run0 :=
  box21991_14_gram7_run0_eq

def box21991_14_gram7 : Tree 12 := .close 2 0x50212180
private theorem box21991_14_gram7_checked : box21991_14_gram7.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box21991_14_gram7_run (by decide +kernel)

private def box21991_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram6_right.bind (run row21991Orientation.signs 32 0x21809460908321538271984071209460321097b890832153984094a0946032109083984090832153984094a0946053103210b087a087b0835081408121808130))).map Grid.toRows)
private def box21991_14_gram8_run0 : Option (Grid 12) := box21991_14_gram8_run0Rows.map Grid.ofRows
private theorem box21991_14_gram8_run0_eq : (box21991_14_gram6_right.bind (run row21991Orientation.signs 32 0x21809460908321538271984071209460321097b890832153984094a0946032109083984090832153984094a0946053103210b087a087b0835081408121808130)) = box21991_14_gram8_run0 := by decide +kernel

private theorem box21991_14_gram8_run : box21991_14_gram6_right.bind (run row21991Orientation.signs 32 0x21809460908321538271984071209460321097b890832153984094a0946032109083984090832153984094a0946053103210b087a087b0835081408121808130) = box21991_14_gram8_run0 :=
  box21991_14_gram8_run0_eq

private def box21991_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram8_run0 0 0 0 7 (155324319379577) false).map Grid.toRows)
private def box21991_14_gram8_left : Option (Grid 12) := box21991_14_gram8_leftRows.map Grid.ofRows
private theorem box21991_14_gram8_left_eq : splitChild? row21991Orientation.signs box21991_14_gram8_run0 0 0 0 7 (155324319379577) false = box21991_14_gram8_left := by decide +kernel

private def box21991_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram8_run0 0 0 0 7 (155324319379577) true).map Grid.toRows)
private def box21991_14_gram8_right : Option (Grid 12) := box21991_14_gram8_rightRows.map Grid.ofRows
private theorem box21991_14_gram8_right_eq : splitChild? row21991Orientation.signs box21991_14_gram8_run0 0 0 0 7 (155324319379577) true = box21991_14_gram8_right := by decide +kernel

private def box21991_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram8_left.bind (run row21991Orientation.signs 32 0x1063614363a243a2a3826072a362763282717351432143a042a02180a640a240613071208210321063a9a296429692a32153a38260728271532176b094a063a092a032a0b6902180a64071203210a287b087a087b075908342818271218082709840752071208210))).map Grid.toRows)
private def box21991_14_gram9_run0 : Option (Grid 12) := box21991_14_gram9_run0Rows.map Grid.ofRows
private theorem box21991_14_gram9_run0_eq : (box21991_14_gram8_left.bind (run row21991Orientation.signs 32 0x1063614363a243a2a3826072a362763282717351432143a042a02180a640a240613071208210321063a9a296429692a32153a38260728271532176b094a063a092a032a0b6902180a64071203210a287b087a087b075908342818271218082709840752071208210)) = box21991_14_gram9_run0 := by decide +kernel

private def box21991_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram9_run0.bind (run row21991Orientation.signs 20 0x1063614363a243a2a3826072a362763282717351432143a042a02180a640a2406130712082103210))).map Grid.toRows)
private def box21991_14_gram9_run32 : Option (Grid 12) := box21991_14_gram9_run32Rows.map Grid.ofRows
private theorem box21991_14_gram9_run32_eq : (box21991_14_gram9_run0.bind (run row21991Orientation.signs 20 0x1063614363a243a2a3826072a362763282717351432143a042a02180a640a2406130712082103210)) = box21991_14_gram9_run32 := by decide +kernel

private theorem box21991_14_gram9_run : box21991_14_gram8_left.bind (run row21991Orientation.signs 52 0x1063614363a243a2a3826072a362763282717351432143a042a02180a640a240613071208210321063a9a296429692a32153a38260728271532176b094a063a092a032a0b6902180a64071203210a287b087a087b075908342818271218082709840752071208210) = box21991_14_gram9_run32 :=
  run_from_eq row21991Orientation.signs 32 20 0x1063614363a243a2a3826072a362763282717351432143a042a02180a640a240613071208210321063a9a296429692a32153a38260728271532176b094a063a092a032a0b6902180a64071203210a287b087a087b075908342818271218082709840752071208210 box21991_14_gram9_run0_eq (box21991_14_gram9_run32_eq)

def box21991_14_gram9 : Tree 12 := .close 52 0x1063614363a243a2a3826072a362763282717351432143a042a02180a640a240613071208210321063a9a296429692a32153a38260728271532176b094a063a092a032a0b6902180a64071203210a287b087a087b075908342818271218082709840752071208210
private theorem box21991_14_gram9_checked : box21991_14_gram9.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box21991_14_gram9_run (by decide +kernel)

private def box21991_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram8_right.bind (run row21991Orientation.signs 32 0x30414031432143a02130321032a992a6a2964296409692a390a3a2532153607294a092a0a69076902180a960a6403210a5b79083215360728271435176902180984075207120531032109083215354815081827197b076b094a032a0b6902180946098407120321085b7b087a08790832153827194a09840752071203210))).map Grid.toRows)
private def box21991_14_gram10_run0 : Option (Grid 12) := box21991_14_gram10_run0Rows.map Grid.ofRows
private theorem box21991_14_gram10_run0_eq : (box21991_14_gram8_right.bind (run row21991Orientation.signs 32 0x30414031432143a02130321032a992a6a2964296409692a390a3a2532153607294a092a0a69076902180a960a6403210a5b79083215360728271435176902180984075207120531032109083215354815081827197b076b094a032a0b6902180946098407120321085b7b087a08790832153827194a09840752071203210)) = box21991_14_gram10_run0 := by decide +kernel

private def box21991_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram10_run0.bind (run row21991Orientation.signs 31 0x30414031432143a02130321032a992a6a2964296409692a390a3a2532153607294a092a0a69076902180a960a6403210a5b7908321536072827143517690))).map Grid.toRows)
private def box21991_14_gram10_run32 : Option (Grid 12) := box21991_14_gram10_run32Rows.map Grid.ofRows
private theorem box21991_14_gram10_run32_eq : (box21991_14_gram10_run0.bind (run row21991Orientation.signs 31 0x30414031432143a02130321032a992a6a2964296409692a390a3a2532153607294a092a0a69076902180a960a6403210a5b7908321536072827143517690)) = box21991_14_gram10_run32 := by decide +kernel

private theorem box21991_14_gram10_run : box21991_14_gram8_right.bind (run row21991Orientation.signs 63 0x30414031432143a02130321032a992a6a2964296409692a390a3a2532153607294a092a0a69076902180a960a6403210a5b79083215360728271435176902180984075207120531032109083215354815081827197b076b094a032a0b6902180946098407120321085b7b087a08790832153827194a09840752071203210) = box21991_14_gram10_run32 :=
  run_from_eq row21991Orientation.signs 32 31 0x30414031432143a02130321032a992a6a2964296409692a390a3a2532153607294a092a0a69076902180a960a6403210a5b79083215360728271435176902180984075207120531032109083215354815081827197b076b094a032a0b6902180946098407120321085b7b087a08790832153827194a09840752071203210 box21991_14_gram10_run0_eq (box21991_14_gram10_run32_eq)

def box21991_14_gram10 : Tree 12 := .close 63 0x30414031432143a02130321032a992a6a2964296409692a390a3a2532153607294a092a0a69076902180a960a6403210a5b79083215360728271435176902180984075207120531032109083215354815081827197b076b094a032a0b6902180946098407120321085b7b087a08790832153827194a09840752071203210
private theorem box21991_14_gram10_checked : box21991_14_gram10.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box21991_14_gram10_run (by decide +kernel)

def box21991_14_gram8 : Tree 12 := .split 32 0x21809460908321538271984071209460321097b890832153984094a0946032109083984090832153984094a0946053103210b087a087b0835081408121808130 0 7 (155324319379577) box21991_14_gram9 box21991_14_gram10
private theorem box21991_14_gram8_checked : box21991_14_gram8.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box21991_14_gram8_run box21991_14_gram8_left_eq box21991_14_gram8_right_eq box21991_14_gram9_checked box21991_14_gram10_checked

def box21991_14_gram6 : Tree 12 := .split 1 0x8270 0 8 (115570253390701) box21991_14_gram7 box21991_14_gram8
private theorem box21991_14_gram6_checked : box21991_14_gram6.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box21991_14_gram6_run box21991_14_gram6_left_eq box21991_14_gram6_right_eq box21991_14_gram7_checked box21991_14_gram8_checked

private def box21991_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram5_right.bind (run row21991Orientation.signs 3 0x90a3a0878270))).map Grid.toRows)
private def box21991_14_gram11_run0 : Option (Grid 12) := box21991_14_gram11_run0Rows.map Grid.ofRows
private theorem box21991_14_gram11_run0_eq : (box21991_14_gram5_right.bind (run row21991Orientation.signs 3 0x90a3a0878270)) = box21991_14_gram11_run0 := by decide +kernel

private theorem box21991_14_gram11_run : box21991_14_gram5_right.bind (run row21991Orientation.signs 3 0x90a3a0878270) = box21991_14_gram11_run0 :=
  box21991_14_gram11_run0_eq

private def box21991_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram11_run0 0 0 0 8 (115570253390701) false).map Grid.toRows)
private def box21991_14_gram11_left : Option (Grid 12) := box21991_14_gram11_leftRows.map Grid.ofRows
private theorem box21991_14_gram11_left_eq : splitChild? row21991Orientation.signs box21991_14_gram11_run0 0 0 0 8 (115570253390701) false = box21991_14_gram11_left := by decide +kernel

private def box21991_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram11_run0 0 0 0 8 (115570253390701) true).map Grid.toRows)
private def box21991_14_gram11_right : Option (Grid 12) := box21991_14_gram11_rightRows.map Grid.ofRows
private theorem box21991_14_gram11_right_eq : splitChild? row21991Orientation.signs box21991_14_gram11_run0 0 0 0 8 (115570253390701) true = box21991_14_gram11_right := by decide +kernel

private def box21991_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram11_left.bind (run row21991Orientation.signs 3 0x502121808210))).map Grid.toRows)
private def box21991_14_gram12_run0 : Option (Grid 12) := box21991_14_gram12_run0Rows.map Grid.ofRows
private theorem box21991_14_gram12_run0_eq : (box21991_14_gram11_left.bind (run row21991Orientation.signs 3 0x502121808210)) = box21991_14_gram12_run0 := by decide +kernel

private theorem box21991_14_gram12_run : box21991_14_gram11_left.bind (run row21991Orientation.signs 3 0x502121808210) = box21991_14_gram12_run0 :=
  box21991_14_gram12_run0_eq

def box21991_14_gram12 : Tree 12 := .close 3 0x502121808210
private theorem box21991_14_gram12_checked : box21991_14_gram12.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box21991_14_gram12_run (by decide +kernel)

private def box21991_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram11_right.bind (run row21991Orientation.signs 16 0x92a3321097b8a2532153984032102153946053103210b0835081408121808130))).map Grid.toRows)
private def box21991_14_gram13_run0 : Option (Grid 12) := box21991_14_gram13_run0Rows.map Grid.ofRows
private theorem box21991_14_gram13_run0_eq : (box21991_14_gram11_right.bind (run row21991Orientation.signs 16 0x92a3321097b8a2532153984032102153946053103210b0835081408121808130)) = box21991_14_gram13_run0 := by decide +kernel

private theorem box21991_14_gram13_run : box21991_14_gram11_right.bind (run row21991Orientation.signs 16 0x92a3321097b8a2532153984032102153946053103210b0835081408121808130) = box21991_14_gram13_run0 :=
  box21991_14_gram13_run0_eq

private def box21991_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram13_run0 0 0 0 7 (191574011559485) false).map Grid.toRows)
private def box21991_14_gram13_left : Option (Grid 12) := box21991_14_gram13_leftRows.map Grid.ofRows
private theorem box21991_14_gram13_left_eq : splitChild? row21991Orientation.signs box21991_14_gram13_run0 0 0 0 7 (191574011559485) false = box21991_14_gram13_left := by decide +kernel

private def box21991_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram13_run0 0 0 0 7 (191574011559485) true).map Grid.toRows)
private def box21991_14_gram13_right : Option (Grid 12) := box21991_14_gram13_rightRows.map Grid.ofRows
private theorem box21991_14_gram13_right_eq : splitChild? row21991Orientation.signs box21991_14_gram13_run0 0 0 0 7 (191574011559485) true = box21991_14_gram13_right := by decide +kernel

private def box21991_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram13_left.bind (run row21991Orientation.signs 23 0x63a94296a960a640607294a076906072769090836072769098b7908397b098b7b09797b098a063a043a0b087a087))).map Grid.toRows)
private def box21991_14_gram14_run0 : Option (Grid 12) := box21991_14_gram14_run0Rows.map Grid.ofRows
private theorem box21991_14_gram14_run0_eq : (box21991_14_gram13_left.bind (run row21991Orientation.signs 23 0x63a94296a960a640607294a076906072769090836072769098b7908397b098b7b09797b098a063a043a0b087a087)) = box21991_14_gram14_run0 := by decide +kernel

private theorem box21991_14_gram14_run : box21991_14_gram13_left.bind (run row21991Orientation.signs 23 0x63a94296a960a640607294a076906072769090836072769098b7908397b098b7b09797b098a063a043a0b087a087) = box21991_14_gram14_run0 :=
  box21991_14_gram14_run0_eq

private def box21991_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram14_run0 0 0 0 8 (131258354100490) false).map Grid.toRows)
private def box21991_14_gram14_left : Option (Grid 12) := box21991_14_gram14_leftRows.map Grid.ofRows
private theorem box21991_14_gram14_left_eq : splitChild? row21991Orientation.signs box21991_14_gram14_run0 0 0 0 8 (131258354100490) false = box21991_14_gram14_left := by decide +kernel

private def box21991_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram14_run0 0 0 0 8 (131258354100490) true).map Grid.toRows)
private def box21991_14_gram14_right : Option (Grid 12) := box21991_14_gram14_rightRows.map Grid.ofRows
private theorem box21991_14_gram14_right_eq : splitChild? row21991Orientation.signs box21991_14_gram14_run0 0 0 0 8 (131258354100490) true = box21991_14_gram14_right := by decide +kernel

private def box21991_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram14_left.bind (run row21991Orientation.signs 10 0x8243436263424281825132514321218081308510))).map Grid.toRows)
private def box21991_14_gram15_run0 : Option (Grid 12) := box21991_14_gram15_run0Rows.map Grid.ofRows
private theorem box21991_14_gram15_run0_eq : (box21991_14_gram14_left.bind (run row21991Orientation.signs 10 0x8243436263424281825132514321218081308510)) = box21991_14_gram15_run0 := by decide +kernel

private theorem box21991_14_gram15_run : box21991_14_gram14_left.bind (run row21991Orientation.signs 10 0x8243436263424281825132514321218081308510) = box21991_14_gram15_run0 :=
  box21991_14_gram15_run0_eq

def box21991_14_gram15 : Tree 12 := .close 10 0x8243436263424281825132514321218081308510
private theorem box21991_14_gram15_checked : box21991_14_gram15.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box21991_14_gram15_run (by decide +kernel)

private def box21991_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram14_right.bind (run row21991Orientation.signs 23 0x431040a994a690a6a096a694a094a9649083435198a094a043a0a690a9609460a640a08740969083548140818130))).map Grid.toRows)
private def box21991_14_gram16_run0 : Option (Grid 12) := box21991_14_gram16_run0Rows.map Grid.ofRows
private theorem box21991_14_gram16_run0_eq : (box21991_14_gram14_right.bind (run row21991Orientation.signs 23 0x431040a994a690a6a096a694a094a9649083435198a094a043a0a690a9609460a640a08740969083548140818130)) = box21991_14_gram16_run0 := by decide +kernel

private theorem box21991_14_gram16_run : box21991_14_gram14_right.bind (run row21991Orientation.signs 23 0x431040a994a690a6a096a694a094a9649083435198a094a043a0a690a9609460a640a08740969083548140818130) = box21991_14_gram16_run0 :=
  box21991_14_gram16_run0_eq

def box21991_14_gram16 : Tree 12 := .close 23 0x431040a994a690a6a096a694a094a9649083435198a094a043a0a690a9609460a640a08740969083548140818130
private theorem box21991_14_gram16_checked : box21991_14_gram16.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box21991_14_gram16_run (by decide +kernel)

def box21991_14_gram14 : Tree 12 := .split 23 0x63a94296a960a640607294a076906072769090836072769098b7908397b098b7b09797b098a063a043a0b087a087 0 8 (131258354100490) box21991_14_gram15 box21991_14_gram16
private theorem box21991_14_gram14_checked : box21991_14_gram14.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box21991_14_gram14_run box21991_14_gram14_left_eq box21991_14_gram14_right_eq box21991_14_gram15_checked box21991_14_gram16_checked

private def box21991_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram13_right.bind (run row21991Orientation.signs 4 0x98b7b09797b0b087))).map Grid.toRows)
private def box21991_14_gram17_run0 : Option (Grid 12) := box21991_14_gram17_run0Rows.map Grid.ofRows
private theorem box21991_14_gram17_run0_eq : (box21991_14_gram13_right.bind (run row21991Orientation.signs 4 0x98b7b09797b0b087)) = box21991_14_gram17_run0 := by decide +kernel

private theorem box21991_14_gram17_run : box21991_14_gram13_right.bind (run row21991Orientation.signs 4 0x98b7b09797b0b087) = box21991_14_gram17_run0 :=
  box21991_14_gram17_run0_eq

private def box21991_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram17_run0 0 0 0 8 (131258354100490) false).map Grid.toRows)
private def box21991_14_gram17_left : Option (Grid 12) := box21991_14_gram17_leftRows.map Grid.ofRows
private theorem box21991_14_gram17_left_eq : splitChild? row21991Orientation.signs box21991_14_gram17_run0 0 0 0 8 (131258354100490) false = box21991_14_gram17_left := by decide +kernel

private def box21991_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram17_run0 0 0 0 8 (131258354100490) true).map Grid.toRows)
private def box21991_14_gram17_right : Option (Grid 12) := box21991_14_gram17_rightRows.map Grid.ofRows
private theorem box21991_14_gram17_right_eq : splitChild? row21991Orientation.signs box21991_14_gram17_run0 0 0 0 8 (131258354100490) true = box21991_14_gram17_right := by decide +kernel

private def box21991_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram17_left.bind (run row21991Orientation.signs 7 0x85b7753232515321738021808510))).map Grid.toRows)
private def box21991_14_gram18_run0 : Option (Grid 12) := box21991_14_gram18_run0Rows.map Grid.ofRows
private theorem box21991_14_gram18_run0_eq : (box21991_14_gram17_left.bind (run row21991Orientation.signs 7 0x85b7753232515321738021808510)) = box21991_14_gram18_run0 := by decide +kernel

private theorem box21991_14_gram18_run : box21991_14_gram17_left.bind (run row21991Orientation.signs 7 0x85b7753232515321738021808510) = box21991_14_gram18_run0 :=
  box21991_14_gram18_run0_eq

def box21991_14_gram18 : Tree 12 := .close 7 0x85b7753232515321738021808510
private theorem box21991_14_gram18_checked : box21991_14_gram18.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box21991_14_gram18_run (by decide +kernel)

private def box21991_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram17_right.bind (run row21991Orientation.signs 32 0x4321218043104296409621a492839083985343a260a2a04240b1b48142818271b051b4a094a0a640a24082103210a3b8a1b871b895b785b7b1874296b375b17521a492a3a253715275324031432194a053103210a5b875b8a3b8b3874296b37521a44281508143514031432194a092a085baa5b873b8a1874296b37592a39083a2532153a532548194a0321085baa5b8a3b873b871b898b7b387b375b1752153a5324351a9b097b07130851053103210a3b873b8b387b087a087b375908354814381508140817380218082708130))).map Grid.toRows)
private def box21991_14_gram19_run0 : Option (Grid 12) := box21991_14_gram19_run0Rows.map Grid.ofRows
private theorem box21991_14_gram19_run0_eq : (box21991_14_gram17_right.bind (run row21991Orientation.signs 32 0x4321218043104296409621a492839083985343a260a2a04240b1b48142818271b051b4a094a0a640a24082103210a3b8a1b871b895b785b7b1874296b375b17521a492a3a253715275324031432194a053103210a5b875b8a3b8b3874296b37521a44281508143514031432194a092a085baa5b873b8a1874296b37592a39083a2532153a532548194a0321085baa5b8a3b873b871b898b7b387b375b1752153a5324351a9b097b07130851053103210a3b873b8b387b087a087b375908354814381508140817380218082708130)) = box21991_14_gram19_run0 := by decide +kernel

private def box21991_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram19_run0.bind (run row21991Orientation.signs 32 0x4321218043104296409621a492839083985343a260a2a04240b1b48142818271b051b4a094a0a640a24082103210a3b8a1b871b895b785b7b1874296b375b17521a492a3a253715275324031432194a053103210a5b875b8a3b8b3874296b37521a44281508143514031432194a092a085baa5b873b8a1874296b37592a39083a2532153a532548194a0321085ba))).map Grid.toRows)
private def box21991_14_gram19_run32 : Option (Grid 12) := box21991_14_gram19_run32Rows.map Grid.ofRows
private theorem box21991_14_gram19_run32_eq : (box21991_14_gram19_run0.bind (run row21991Orientation.signs 32 0x4321218043104296409621a492839083985343a260a2a04240b1b48142818271b051b4a094a0a640a24082103210a3b8a1b871b895b785b7b1874296b375b17521a492a3a253715275324031432194a053103210a5b875b8a3b8b3874296b37521a44281508143514031432194a092a085baa5b873b8a1874296b37592a39083a2532153a532548194a0321085ba)) = box21991_14_gram19_run32 := by decide +kernel

private def box21991_14_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram19_run32.bind (run row21991Orientation.signs 32 0x4321218043104296409621a492839083985343a260a2a04240b1b48142818271b051b4a094a0a640a24082103210a3b8a1b871b895b785b7b1874296b375b17521a492a3a2537152753240314321))).map Grid.toRows)
private def box21991_14_gram19_run64 : Option (Grid 12) := box21991_14_gram19_run64Rows.map Grid.ofRows
private theorem box21991_14_gram19_run64_eq : (box21991_14_gram19_run32.bind (run row21991Orientation.signs 32 0x4321218043104296409621a492839083985343a260a2a04240b1b48142818271b051b4a094a0a640a24082103210a3b8a1b871b895b785b7b1874296b375b17521a492a3a2537152753240314321)) = box21991_14_gram19_run64 := by decide +kernel

private def box21991_14_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram19_run64.bind (run row21991Orientation.signs 7 0x4321218043104296409621a49283))).map Grid.toRows)
private def box21991_14_gram19_run96 : Option (Grid 12) := box21991_14_gram19_run96Rows.map Grid.ofRows
private theorem box21991_14_gram19_run96_eq : (box21991_14_gram19_run64.bind (run row21991Orientation.signs 7 0x4321218043104296409621a49283)) = box21991_14_gram19_run96 := by decide +kernel

private theorem box21991_14_gram19_run : box21991_14_gram17_right.bind (run row21991Orientation.signs 103 0x4321218043104296409621a492839083985343a260a2a04240b1b48142818271b051b4a094a0a640a24082103210a3b8a1b871b895b785b7b1874296b375b17521a492a3a253715275324031432194a053103210a5b875b8a3b8b3874296b37521a44281508143514031432194a092a085baa5b873b8a1874296b37592a39083a2532153a532548194a0321085baa5b8a3b873b871b898b7b387b375b1752153a5324351a9b097b07130851053103210a3b873b8b387b087a087b375908354814381508140817380218082708130) = box21991_14_gram19_run96 :=
  run_from_eq row21991Orientation.signs 32 71 0x4321218043104296409621a492839083985343a260a2a04240b1b48142818271b051b4a094a0a640a24082103210a3b8a1b871b895b785b7b1874296b375b17521a492a3a253715275324031432194a053103210a5b875b8a3b8b3874296b37521a44281508143514031432194a092a085baa5b873b8a1874296b37592a39083a2532153a532548194a0321085baa5b8a3b873b871b898b7b387b375b1752153a5324351a9b097b07130851053103210a3b873b8b387b087a087b375908354814381508140817380218082708130 box21991_14_gram19_run0_eq (run_from_eq row21991Orientation.signs 32 39 0x4321218043104296409621a492839083985343a260a2a04240b1b48142818271b051b4a094a0a640a24082103210a3b8a1b871b895b785b7b1874296b375b17521a492a3a253715275324031432194a053103210a5b875b8a3b8b3874296b37521a44281508143514031432194a092a085baa5b873b8a1874296b37592a39083a2532153a532548194a0321085ba box21991_14_gram19_run32_eq (run_from_eq row21991Orientation.signs 32 7 0x4321218043104296409621a492839083985343a260a2a04240b1b48142818271b051b4a094a0a640a24082103210a3b8a1b871b895b785b7b1874296b375b17521a492a3a2537152753240314321 box21991_14_gram19_run64_eq (box21991_14_gram19_run96_eq)))

def box21991_14_gram19 : Tree 12 := .close 103 0x4321218043104296409621a492839083985343a260a2a04240b1b48142818271b051b4a094a0a640a24082103210a3b8a1b871b895b785b7b1874296b375b17521a492a3a253715275324031432194a053103210a5b875b8a3b8b3874296b37521a44281508143514031432194a092a085baa5b873b8a1874296b37592a39083a2532153a532548194a0321085baa5b8a3b873b871b898b7b387b375b1752153a5324351a9b097b07130851053103210a3b873b8b387b087a087b375908354814381508140817380218082708130
private theorem box21991_14_gram19_checked : box21991_14_gram19.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box21991_14_gram19_run (by decide +kernel)

def box21991_14_gram17 : Tree 12 := .split 4 0x98b7b09797b0b087 0 8 (131258354100490) box21991_14_gram18 box21991_14_gram19
private theorem box21991_14_gram17_checked : box21991_14_gram17.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box21991_14_gram17_run box21991_14_gram17_left_eq box21991_14_gram17_right_eq box21991_14_gram18_checked box21991_14_gram19_checked

def box21991_14_gram13 : Tree 12 := .split 16 0x92a3321097b8a2532153984032102153946053103210b0835081408121808130 0 7 (191574011559485) box21991_14_gram14 box21991_14_gram17
private theorem box21991_14_gram13_checked : box21991_14_gram13.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box21991_14_gram13_run box21991_14_gram13_left_eq box21991_14_gram13_right_eq box21991_14_gram14_checked box21991_14_gram17_checked

def box21991_14_gram11 : Tree 12 := .split 3 0x90a3a0878270 0 8 (115570253390701) box21991_14_gram12 box21991_14_gram13
private theorem box21991_14_gram11_checked : box21991_14_gram11.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box21991_14_gram11_run box21991_14_gram11_left_eq box21991_14_gram11_right_eq box21991_14_gram12_checked box21991_14_gram13_checked

def box21991_14_gram5 : Tree 12 := .split 5 0x21533210215332102153 0 7 (173449165469531) box21991_14_gram6 box21991_14_gram11
theorem box21991_14_gram5_checked : box21991_14_gram5.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box21991_14_gram5_run box21991_14_gram5_left_eq box21991_14_gram5_right_eq box21991_14_gram6_checked box21991_14_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
