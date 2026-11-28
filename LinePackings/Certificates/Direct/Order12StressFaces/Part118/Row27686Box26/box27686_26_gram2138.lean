module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram2138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2126_right.bind (run row27686Orientation.signs 8 0x6372321043a7217354a1a471a3712130))).map Grid.toRows)
private def box27686_26_gram2138_run0 : Option (Grid 12) := box27686_26_gram2138_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2138_run0_eq : (box27686_26_gram2126_right.bind (run row27686Orientation.signs 8 0x6372321043a7217354a1a471a3712130)) = box27686_26_gram2138_run0 := by decide +kernel

private theorem box27686_26_gram2138_run : box27686_26_gram2126_right.bind (run row27686Orientation.signs 8 0x6372321043a7217354a1a471a3712130) = box27686_26_gram2138_run0 :=
  box27686_26_gram2138_run0_eq

private def box27686_26_gram2138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2138_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram2138_left : Option (Grid 12) := box27686_26_gram2138_leftRows.map Grid.ofRows
private theorem box27686_26_gram2138_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2138_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram2138_left := by decide +kernel

private def box27686_26_gram2138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2138_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram2138_right : Option (Grid 12) := box27686_26_gram2138_rightRows.map Grid.ofRows
private theorem box27686_26_gram2138_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2138_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram2138_right := by decide +kernel

private def box27686_26_gram2139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2138_left.bind (run row27686Orientation.signs 16 0x61a5a6537653635232a0a2735273a073537132709143a07275a1a37143717031))).map Grid.toRows)
private def box27686_26_gram2139_run0 : Option (Grid 12) := box27686_26_gram2139_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2139_run0_eq : (box27686_26_gram2138_left.bind (run row27686Orientation.signs 16 0x61a5a6537653635232a0a2735273a073537132709143a07275a1a37143717031)) = box27686_26_gram2139_run0 := by decide +kernel

private theorem box27686_26_gram2139_run : box27686_26_gram2138_left.bind (run row27686Orientation.signs 16 0x61a5a6537653635232a0a2735273a073537132709143a07275a1a37143717031) = box27686_26_gram2139_run0 :=
  box27686_26_gram2139_run0_eq

private def box27686_26_gram2139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2139_run0 0 0 3 7 (61378247929926) false).map Grid.toRows)
private def box27686_26_gram2139_left : Option (Grid 12) := box27686_26_gram2139_leftRows.map Grid.ofRows
private theorem box27686_26_gram2139_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2139_run0 0 0 3 7 (61378247929926) false = box27686_26_gram2139_left := by decide +kernel

private def box27686_26_gram2139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2139_run0 0 0 3 7 (61378247929926) true).map Grid.toRows)
private def box27686_26_gram2139_right : Option (Grid 12) := box27686_26_gram2139_rightRows.map Grid.ofRows
private theorem box27686_26_gram2139_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2139_run0 0 0 3 7 (61378247929926) true = box27686_26_gram2139_right := by decide +kernel

private def box27686_26_gram2140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2139_left.bind (run row27686Orientation.signs 19 0x762182732173973132a06175a2734031762132a087a3a2732173a0739143a072a37143717031))).map Grid.toRows)
private def box27686_26_gram2140_run0 : Option (Grid 12) := box27686_26_gram2140_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2140_run0_eq : (box27686_26_gram2139_left.bind (run row27686Orientation.signs 19 0x762182732173973132a06175a2734031762132a087a3a2732173a0739143a072a37143717031)) = box27686_26_gram2140_run0 := by decide +kernel

private theorem box27686_26_gram2140_run : box27686_26_gram2139_left.bind (run row27686Orientation.signs 19 0x762182732173973132a06175a2734031762132a087a3a2732173a0739143a072a37143717031) = box27686_26_gram2140_run0 :=
  box27686_26_gram2140_run0_eq

private def box27686_26_gram2140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2140_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram2140_left : Option (Grid 12) := box27686_26_gram2140_leftRows.map Grid.ofRows
private theorem box27686_26_gram2140_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2140_run0 0 0 1 10 (135206246471571) false = box27686_26_gram2140_left := by decide +kernel

private def box27686_26_gram2140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2140_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram2140_right : Option (Grid 12) := box27686_26_gram2140_rightRows.map Grid.ofRows
private theorem box27686_26_gram2140_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2140_run0 0 0 1 10 (135206246471571) true = box27686_26_gram2140_right := by decide +kernel

private def box27686_26_gram2141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2140_left.bind (run row27686Orientation.signs 22 0x8162826186b996b898b68273817396718621984084a7617587a382a380a3a273807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_26_gram2141_run0 : Option (Grid 12) := box27686_26_gram2141_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2141_run0_eq : (box27686_26_gram2140_left.bind (run row27686Orientation.signs 22 0x8162826186b996b898b68273817396718621984084a7617587a382a380a3a273807387a175a182a1a471a371)) = box27686_26_gram2141_run0 := by decide +kernel

private theorem box27686_26_gram2141_run : box27686_26_gram2140_left.bind (run row27686Orientation.signs 22 0x8162826186b996b898b68273817396718621984084a7617587a382a380a3a273807387a175a182a1a471a371) = box27686_26_gram2141_run0 :=
  box27686_26_gram2141_run0_eq

def box27686_26_gram2141 : Tree 12 := .close 22 0x8162826186b996b898b68273817396718621984084a7617587a382a380a3a273807387a175a182a1a471a371
private theorem box27686_26_gram2141_checked : box27686_26_gram2141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2140_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2141_run (by decide +kernel)

private def box27686_26_gram2142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2140_right.bind (run row27686Orientation.signs 32 0x96b898b698a2967182618621762192a0a94086b996b898b6617582a390a3a2738173217387a19671a051973150318621762132a0a940984084a782a390a3a273827381732173a073807397539543914387a153717051403132a0a94043a76175957487a3a2738173a073507387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_26_gram2142_run0 : Option (Grid 12) := box27686_26_gram2142_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2142_run0_eq : (box27686_26_gram2140_right.bind (run row27686Orientation.signs 32 0x96b898b698a2967182618621762192a0a94086b996b898b6617582a390a3a2738173217387a19671a051973150318621762132a0a940984084a782a390a3a273827381732173a073807397539543914387a153717051403132a0a94043a76175957487a3a2738173a073507387a175a154a182a1a471a371)) = box27686_26_gram2142_run0 := by decide +kernel

private def box27686_26_gram2142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2142_run0.bind (run row27686Orientation.signs 28 0x96b898b698a2967182618621762192a0a94086b996b898b6617582a390a3a2738173217387a19671a051973150318621762132a0a9409840))).map Grid.toRows)
private def box27686_26_gram2142_run32 : Option (Grid 12) := box27686_26_gram2142_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2142_run32_eq : (box27686_26_gram2142_run0.bind (run row27686Orientation.signs 28 0x96b898b698a2967182618621762192a0a94086b996b898b6617582a390a3a2738173217387a19671a051973150318621762132a0a9409840)) = box27686_26_gram2142_run32 := by decide +kernel

private theorem box27686_26_gram2142_run : box27686_26_gram2140_right.bind (run row27686Orientation.signs 60 0x96b898b698a2967182618621762192a0a94086b996b898b6617582a390a3a2738173217387a19671a051973150318621762132a0a940984084a782a390a3a273827381732173a073807397539543914387a153717051403132a0a94043a76175957487a3a2738173a073507387a175a154a182a1a471a371) = box27686_26_gram2142_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x96b898b698a2967182618621762192a0a94086b996b898b6617582a390a3a2738173217387a19671a051973150318621762132a0a940984084a782a390a3a273827381732173a073807397539543914387a153717051403132a0a94043a76175957487a3a2738173a073507387a175a154a182a1a471a371 box27686_26_gram2142_run0_eq (box27686_26_gram2142_run32_eq)

def box27686_26_gram2142 : Tree 12 := .close 60 0x96b898b698a2967182618621762192a0a94086b996b898b6617582a390a3a2738173217387a19671a051973150318621762132a0a940984084a782a390a3a273827381732173a073807397539543914387a153717051403132a0a94043a76175957487a3a2738173a073507387a175a154a182a1a471a371
private theorem box27686_26_gram2142_checked : box27686_26_gram2142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2140_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2142_run (by decide +kernel)

def box27686_26_gram2140 : Tree 12 := .split 19 0x762182732173973132a06175a2734031762132a087a3a2732173a0739143a072a37143717031 1 10 (135206246471571) box27686_26_gram2141 box27686_26_gram2142
private theorem box27686_26_gram2140_checked : box27686_26_gram2140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2139_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2140_run box27686_26_gram2140_left_eq box27686_26_gram2140_right_eq box27686_26_gram2141_checked box27686_26_gram2142_checked

private def box27686_26_gram2143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2139_right.bind (run row27686Orientation.signs 30 0x762132a06175a27382738173217387a1762132a0a2732173a073705197315031403132a0957487a3a273a07350739143a072a3715371437197317031))).map Grid.toRows)
private def box27686_26_gram2143_run0 : Option (Grid 12) := box27686_26_gram2143_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2143_run0_eq : (box27686_26_gram2139_right.bind (run row27686Orientation.signs 30 0x762132a06175a27382738173217387a1762132a0a2732173a073705197315031403132a0957487a3a273a07350739143a072a3715371437197317031)) = box27686_26_gram2143_run0 := by decide +kernel

private theorem box27686_26_gram2143_run : box27686_26_gram2139_right.bind (run row27686Orientation.signs 30 0x762132a06175a27382738173217387a1762132a0a2732173a073705197315031403132a0957487a3a273a07350739143a072a3715371437197317031) = box27686_26_gram2143_run0 :=
  box27686_26_gram2143_run0_eq

private def box27686_26_gram2143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2143_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram2143_left : Option (Grid 12) := box27686_26_gram2143_leftRows.map Grid.ofRows
private theorem box27686_26_gram2143_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2143_run0 0 0 1 10 (135206246471571) false = box27686_26_gram2143_left := by decide +kernel

private def box27686_26_gram2143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2143_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram2143_right : Option (Grid 12) := box27686_26_gram2143_rightRows.map Grid.ofRows
private theorem box27686_26_gram2143_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2143_run0 0 0 1 10 (135206246471571) true = box27686_26_gram2143_right := by decide +kernel

private def box27686_26_gram2144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2143_left.bind (run row27686Orientation.signs 24 0x826186b996b898b68273817321739671862132a0984084a7617587a382a380a3a2738173a07387a175a182a1a471a371))).map Grid.toRows)
private def box27686_26_gram2144_run0 : Option (Grid 12) := box27686_26_gram2144_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2144_run0_eq : (box27686_26_gram2143_left.bind (run row27686Orientation.signs 24 0x826186b996b898b68273817321739671862132a0984084a7617587a382a380a3a2738173a07387a175a182a1a471a371)) = box27686_26_gram2144_run0 := by decide +kernel

private theorem box27686_26_gram2144_run : box27686_26_gram2143_left.bind (run row27686Orientation.signs 24 0x826186b996b898b68273817321739671862132a0984084a7617587a382a380a3a2738173a07387a175a182a1a471a371) = box27686_26_gram2144_run0 :=
  box27686_26_gram2144_run0_eq

def box27686_26_gram2144 : Tree 12 := .close 24 0x826186b996b898b68273817321739671862132a0984084a7617587a382a380a3a2738173a07387a175a182a1a471a371
private theorem box27686_26_gram2144_checked : box27686_26_gram2144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2143_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2144_run (by decide +kernel)

private def box27686_26_gram2145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2143_right.bind (run row27686Orientation.signs 32 0x96b898b6967197318621762198a0a94086b996b821a798b682a3a27381732173a073807397539543914387a19671537170514031862132a0984084a743a7617587a382a3a2738173a073807350739753954387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_26_gram2145_run0 : Option (Grid 12) := box27686_26_gram2145_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2145_run0_eq : (box27686_26_gram2143_right.bind (run row27686Orientation.signs 32 0x96b898b6967197318621762198a0a94086b996b821a798b682a3a27381732173a073807397539543914387a19671537170514031862132a0984084a743a7617587a382a3a2738173a073807350739753954387a175a154a182a1a471a371)) = box27686_26_gram2145_run0 := by decide +kernel

private def box27686_26_gram2145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2145_run0.bind (run row27686Orientation.signs 15 0x96b898b6967197318621762198a0a94086b996b821a798b682a3a2738173))).map Grid.toRows)
private def box27686_26_gram2145_run32 : Option (Grid 12) := box27686_26_gram2145_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2145_run32_eq : (box27686_26_gram2145_run0.bind (run row27686Orientation.signs 15 0x96b898b6967197318621762198a0a94086b996b821a798b682a3a2738173)) = box27686_26_gram2145_run32 := by decide +kernel

private theorem box27686_26_gram2145_run : box27686_26_gram2143_right.bind (run row27686Orientation.signs 47 0x96b898b6967197318621762198a0a94086b996b821a798b682a3a27381732173a073807397539543914387a19671537170514031862132a0984084a743a7617587a382a3a2738173a073807350739753954387a175a154a182a1a471a371) = box27686_26_gram2145_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x96b898b6967197318621762198a0a94086b996b821a798b682a3a27381732173a073807397539543914387a19671537170514031862132a0984084a743a7617587a382a3a2738173a073807350739753954387a175a154a182a1a471a371 box27686_26_gram2145_run0_eq (box27686_26_gram2145_run32_eq)

def box27686_26_gram2145 : Tree 12 := .close 47 0x96b898b6967197318621762198a0a94086b996b821a798b682a3a27381732173a073807397539543914387a19671537170514031862132a0984084a743a7617587a382a3a2738173a073807350739753954387a175a154a182a1a471a371
private theorem box27686_26_gram2145_checked : box27686_26_gram2145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2143_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2145_run (by decide +kernel)

def box27686_26_gram2143 : Tree 12 := .split 30 0x762132a06175a27382738173217387a1762132a0a2732173a073705197315031403132a0957487a3a273a07350739143a072a3715371437197317031 1 10 (135206246471571) box27686_26_gram2144 box27686_26_gram2145
private theorem box27686_26_gram2143_checked : box27686_26_gram2143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2139_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2143_run box27686_26_gram2143_left_eq box27686_26_gram2143_right_eq box27686_26_gram2144_checked box27686_26_gram2145_checked

def box27686_26_gram2139 : Tree 12 := .split 16 0x61a5a6537653635232a0a2735273a073537132709143a07275a1a37143717031 3 7 (61378247929926) box27686_26_gram2140 box27686_26_gram2143
private theorem box27686_26_gram2139_checked : box27686_26_gram2139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2138_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2139_run box27686_26_gram2139_left_eq box27686_26_gram2139_right_eq box27686_26_gram2140_checked box27686_26_gram2143_checked

private def box27686_26_gram2146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2138_right.bind (run row27686Orientation.signs 24 0x32a0a27332a061a5a273a65376536352537132a063203210a27352732173a073a072607287a175a15471a37143717031))).map Grid.toRows)
private def box27686_26_gram2146_run0 : Option (Grid 12) := box27686_26_gram2146_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2146_run0_eq : (box27686_26_gram2138_right.bind (run row27686Orientation.signs 24 0x32a0a27332a061a5a273a65376536352537132a063203210a27352732173a073a072607287a175a15471a37143717031)) = box27686_26_gram2146_run0 := by decide +kernel

private theorem box27686_26_gram2146_run : box27686_26_gram2138_right.bind (run row27686Orientation.signs 24 0x32a0a27332a061a5a273a65376536352537132a063203210a27352732173a073a072607287a175a15471a37143717031) = box27686_26_gram2146_run0 :=
  box27686_26_gram2146_run0_eq

private def box27686_26_gram2146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2146_run0 0 0 3 7 (61378247929926) false).map Grid.toRows)
private def box27686_26_gram2146_left : Option (Grid 12) := box27686_26_gram2146_leftRows.map Grid.ofRows
private theorem box27686_26_gram2146_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2146_run0 0 0 3 7 (61378247929926) false = box27686_26_gram2146_left := by decide +kernel

private def box27686_26_gram2146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2146_run0 0 0 3 7 (61378247929926) true).map Grid.toRows)
private def box27686_26_gram2146_right : Option (Grid 12) := box27686_26_gram2146_rightRows.map Grid.ofRows
private theorem box27686_26_gram2146_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2146_run0 0 0 3 7 (61378247929926) true = box27686_26_gram2146_right := by decide +kernel

private def box27686_26_gram2147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2146_left.bind (run row27686Orientation.signs 18 0x76212173973132a06175a27391434031762132a043a787a3a2732173a073a072a3717031))).map Grid.toRows)
private def box27686_26_gram2147_run0 : Option (Grid 12) := box27686_26_gram2147_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2147_run0_eq : (box27686_26_gram2146_left.bind (run row27686Orientation.signs 18 0x76212173973132a06175a27391434031762132a043a787a3a2732173a073a072a3717031)) = box27686_26_gram2147_run0 := by decide +kernel

private theorem box27686_26_gram2147_run : box27686_26_gram2146_left.bind (run row27686Orientation.signs 18 0x76212173973132a06175a27391434031762132a043a787a3a2732173a073a072a3717031) = box27686_26_gram2147_run0 :=
  box27686_26_gram2147_run0_eq

private def box27686_26_gram2147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2147_run0 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram2147_left : Option (Grid 12) := box27686_26_gram2147_leftRows.map Grid.ofRows
private theorem box27686_26_gram2147_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2147_run0 0 0 1 10 (135206246471571) false = box27686_26_gram2147_left := by decide +kernel

private def box27686_26_gram2147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2147_run0 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram2147_right : Option (Grid 12) := box27686_26_gram2147_rightRows.map Grid.ofRows
private theorem box27686_26_gram2147_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2147_run0 0 0 1 10 (135206246471571) true = box27686_26_gram2147_right := by decide +kernel

private def box27686_26_gram2148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2147_left.bind (run row27686Orientation.signs 32 0x218686a561a5a685617585a375a382a381a3a6938573a27381732173a382873276326371826132a0a94086b963b996b8b39898b66175817387a19671a05186217621984084a782a390a3a27382738173217380735073975387a153719541534132a0a940617587a3a2738173a07387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_26_gram2148_run0 : Option (Grid 12) := box27686_26_gram2148_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2148_run0_eq : (box27686_26_gram2147_left.bind (run row27686Orientation.signs 32 0x218686a561a5a685617585a375a382a381a3a6938573a27381732173a382873276326371826132a0a94086b963b996b8b39898b66175817387a19671a05186217621984084a782a390a3a27382738173217380735073975387a153719541534132a0a940617587a3a2738173a07387a175a154a182a1a471a371)) = box27686_26_gram2148_run0 := by decide +kernel

private def box27686_26_gram2148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2148_run0.bind (run row27686Orientation.signs 29 0x218686a561a5a685617585a375a382a381a3a6938573a27381732173a382873276326371826132a0a94086b963b996b8b39898b66175817387a1))).map Grid.toRows)
private def box27686_26_gram2148_run32 : Option (Grid 12) := box27686_26_gram2148_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2148_run32_eq : (box27686_26_gram2148_run0.bind (run row27686Orientation.signs 29 0x218686a561a5a685617585a375a382a381a3a6938573a27381732173a382873276326371826132a0a94086b963b996b8b39898b66175817387a1)) = box27686_26_gram2148_run32 := by decide +kernel

private theorem box27686_26_gram2148_run : box27686_26_gram2147_left.bind (run row27686Orientation.signs 61 0x218686a561a5a685617585a375a382a381a3a6938573a27381732173a382873276326371826132a0a94086b963b996b8b39898b66175817387a19671a05186217621984084a782a390a3a27382738173217380735073975387a153719541534132a0a940617587a3a2738173a07387a175a154a182a1a471a371) = box27686_26_gram2148_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x218686a561a5a685617585a375a382a381a3a6938573a27381732173a382873276326371826132a0a94086b963b996b8b39898b66175817387a19671a05186217621984084a782a390a3a27382738173217380735073975387a153719541534132a0a940617587a3a2738173a07387a175a154a182a1a471a371 box27686_26_gram2148_run0_eq (box27686_26_gram2148_run32_eq)

def box27686_26_gram2148 : Tree 12 := .close 61 0x218686a561a5a685617585a375a382a381a3a6938573a27381732173a382873276326371826132a0a94086b963b996b8b39898b66175817387a19671a05186217621984084a782a390a3a27382738173217380735073975387a153719541534132a0a940617587a3a2738173a07387a175a154a182a1a471a371
private theorem box27686_26_gram2148_checked : box27686_26_gram2148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2147_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2148_run (by decide +kernel)

private def box27686_26_gram2149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2147_right.bind (run row27686Orientation.signs 32 0x409884a798b69675957487a395a375a390a380a3a07398a2a382a372873282618621762192a032a0a94086b996b821a798b6617582a3a273827381732173a37296718671a05197315031762132a0984084a721a7617587a390a380a3a2738173217380735073975395439143a37287a182a1537195415341403132a0a94043a787a3a2738173a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram2149_run0 : Option (Grid 12) := box27686_26_gram2149_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2149_run0_eq : (box27686_26_gram2147_right.bind (run row27686Orientation.signs 32 0x409884a798b69675957487a395a375a390a380a3a07398a2a382a372873282618621762192a032a0a94086b996b821a798b6617582a3a273827381732173a37296718671a05197315031762132a0984084a721a7617587a390a380a3a2738173217380735073975395439143a37287a182a1537195415341403132a0a94043a787a3a2738173a07387a175a154a1a471a371)) = box27686_26_gram2149_run0 := by decide +kernel

private def box27686_26_gram2149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2149_run0.bind (run row27686Orientation.signs 32 0x409884a798b69675957487a395a375a390a380a3a07398a2a382a372873282618621762192a032a0a94086b996b821a798b6617582a3a273827381732173a37296718671a05197315031762132a0984084a7))).map Grid.toRows)
private def box27686_26_gram2149_run32 : Option (Grid 12) := box27686_26_gram2149_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2149_run32_eq : (box27686_26_gram2149_run0.bind (run row27686Orientation.signs 32 0x409884a798b69675957487a395a375a390a380a3a07398a2a382a372873282618621762192a032a0a94086b996b821a798b6617582a3a273827381732173a37296718671a05197315031762132a0984084a7)) = box27686_26_gram2149_run32 := by decide +kernel

private def box27686_26_gram2149_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2149_run32.bind (run row27686Orientation.signs 9 0x409884a798b69675957487a395a375a390a3))).map Grid.toRows)
private def box27686_26_gram2149_run64 : Option (Grid 12) := box27686_26_gram2149_run64Rows.map Grid.ofRows
private theorem box27686_26_gram2149_run64_eq : (box27686_26_gram2149_run32.bind (run row27686Orientation.signs 9 0x409884a798b69675957487a395a375a390a3)) = box27686_26_gram2149_run64 := by decide +kernel

private theorem box27686_26_gram2149_run : box27686_26_gram2147_right.bind (run row27686Orientation.signs 73 0x409884a798b69675957487a395a375a390a380a3a07398a2a382a372873282618621762192a032a0a94086b996b821a798b6617582a3a273827381732173a37296718671a05197315031762132a0984084a721a7617587a390a380a3a2738173217380735073975395439143a37287a182a1537195415341403132a0a94043a787a3a2738173a07387a175a154a1a471a371) = box27686_26_gram2149_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x409884a798b69675957487a395a375a390a380a3a07398a2a382a372873282618621762192a032a0a94086b996b821a798b6617582a3a273827381732173a37296718671a05197315031762132a0984084a721a7617587a390a380a3a2738173217380735073975395439143a37287a182a1537195415341403132a0a94043a787a3a2738173a07387a175a154a1a471a371 box27686_26_gram2149_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x409884a798b69675957487a395a375a390a380a3a07398a2a382a372873282618621762192a032a0a94086b996b821a798b6617582a3a273827381732173a37296718671a05197315031762132a0984084a7 box27686_26_gram2149_run32_eq (box27686_26_gram2149_run64_eq))

def box27686_26_gram2149 : Tree 12 := .close 73 0x409884a798b69675957487a395a375a390a380a3a07398a2a382a372873282618621762192a032a0a94086b996b821a798b6617582a3a273827381732173a37296718671a05197315031762132a0984084a721a7617587a390a380a3a2738173217380735073975395439143a37287a182a1537195415341403132a0a94043a787a3a2738173a07387a175a154a1a471a371
private theorem box27686_26_gram2149_checked : box27686_26_gram2149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2147_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2149_run (by decide +kernel)

def box27686_26_gram2147 : Tree 12 := .split 18 0x76212173973132a06175a27391434031762132a043a787a3a2732173a073a072a3717031 1 10 (135206246471571) box27686_26_gram2148 box27686_26_gram2149
private theorem box27686_26_gram2147_checked : box27686_26_gram2147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2146_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2147_run box27686_26_gram2147_left_eq box27686_26_gram2147_right_eq box27686_26_gram2148_checked box27686_26_gram2149_checked

private def box27686_26_gram2150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2146_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b884a782a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a7617587a382a3a273827381732173a07380739753a37295419731762132a0617587a3a2732173a0739143a37282a153414031762132a043a7a2732173a073a072a37143717031))).map Grid.toRows)
private def box27686_26_gram2150_run0 : Option (Grid 12) := box27686_26_gram2150_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2150_run0_eq : (box27686_26_gram2146_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b884a782a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a7617587a382a3a273827381732173a07380739753a37295419731762132a0617587a3a2732173a0739143a37282a153414031762132a043a7a2732173a073a072a37143717031)) = box27686_26_gram2150_run0 := by decide +kernel

private def box27686_26_gram2150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2150_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b884a782a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a7617587a382a3))).map Grid.toRows)
private def box27686_26_gram2150_run32 : Option (Grid 12) := box27686_26_gram2150_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2150_run32_eq : (box27686_26_gram2150_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671637186217621984086b996b884a782a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a7617587a382a3)) = box27686_26_gram2150_run32 := by decide +kernel

private theorem box27686_26_gram2150_run : box27686_26_gram2146_right.bind (run row27686Orientation.signs 64 0x63b996b8b39898b69671637186217621984086b996b884a782a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a7617587a382a3a273827381732173a07380739753a37295419731762132a0617587a3a2732173a0739143a37282a153414031762132a043a7a2732173a073a072a37143717031) = box27686_26_gram2150_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x63b996b8b39898b69671637186217621984086b996b884a782a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a7617587a382a3a273827381732173a07380739753a37295419731762132a0617587a3a2732173a0739143a37282a153414031762132a043a7a2732173a073a072a37143717031 box27686_26_gram2150_run0_eq (box27686_26_gram2150_run32_eq)

def box27686_26_gram2150 : Tree 12 := .close 64 0x63b996b8b39898b69671637186217621984086b996b884a782a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a7617587a382a3a273827381732173a07380739753a37295419731762132a0617587a3a2732173a0739143a37282a153414031762132a043a7a2732173a073a072a37143717031
private theorem box27686_26_gram2150_checked : box27686_26_gram2150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2146_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2150_run (by decide +kernel)

def box27686_26_gram2146 : Tree 12 := .split 24 0x32a0a27332a061a5a273a65376536352537132a063203210a27352732173a073a072607287a175a15471a37143717031 3 7 (61378247929926) box27686_26_gram2147 box27686_26_gram2150
private theorem box27686_26_gram2146_checked : box27686_26_gram2146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2138_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2146_run box27686_26_gram2146_left_eq box27686_26_gram2146_right_eq box27686_26_gram2147_checked box27686_26_gram2150_checked

def box27686_26_gram2138 : Tree 12 := .split 8 0x6372321043a7217354a1a471a3712130 1 7 (-38946335238856) box27686_26_gram2139 box27686_26_gram2146
theorem box27686_26_gram2138_checked : box27686_26_gram2138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2126_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2138_run box27686_26_gram2138_left_eq box27686_26_gram2138_right_eq box27686_26_gram2139_checked box27686_26_gram2146_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
