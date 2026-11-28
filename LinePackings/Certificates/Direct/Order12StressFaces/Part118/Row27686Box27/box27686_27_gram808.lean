module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram807_left.bind (run row27686Orientation.signs 5 0x40313270537143717031))).map Grid.toRows)
private def box27686_27_gram808_run0 : Option (Grid 12) := box27686_27_gram808_run0Rows.map Grid.ofRows
private theorem box27686_27_gram808_run0_eq : (box27686_27_gram807_left.bind (run row27686Orientation.signs 5 0x40313270537143717031)) = box27686_27_gram808_run0 := by decide +kernel

private theorem box27686_27_gram808_run : box27686_27_gram807_left.bind (run row27686Orientation.signs 5 0x40313270537143717031) = box27686_27_gram808_run0 :=
  box27686_27_gram808_run0_eq

private def box27686_27_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram808_run0 0 0 1 10 (129705310144092) false).map Grid.toRows)
private def box27686_27_gram808_left : Option (Grid 12) := box27686_27_gram808_leftRows.map Grid.ofRows
private theorem box27686_27_gram808_left_eq : splitChild? row27686Orientation.signs box27686_27_gram808_run0 0 0 1 10 (129705310144092) false = box27686_27_gram808_left := by decide +kernel

private def box27686_27_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram808_run0 0 0 1 10 (129705310144092) true).map Grid.toRows)
private def box27686_27_gram808_right : Option (Grid 12) := box27686_27_gram808_rightRows.map Grid.ofRows
private theorem box27686_27_gram808_right_eq : splitChild? row27686Orientation.signs box27686_27_gram808_run0 0 0 1 10 (129705310144092) true = box27686_27_gram808_right := by decide +kernel

private def box27686_27_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram808_left.bind (run row27686Orientation.signs 27 0x87419740632090a38493a983605270515031984097a387a352738173807384715371a341a94084a787a3a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram809_run0 : Option (Grid 12) := box27686_27_gram809_run0Rows.map Grid.ofRows
private theorem box27686_27_gram809_run0_eq : (box27686_27_gram808_left.bind (run row27686Orientation.signs 27 0x87419740632090a38493a983605270515031984097a387a352738173807384715371a341a94084a787a3a073507387a175a1a471a371)) = box27686_27_gram809_run0 := by decide +kernel

private theorem box27686_27_gram809_run : box27686_27_gram808_left.bind (run row27686Orientation.signs 27 0x87419740632090a38493a983605270515031984097a387a352738173807384715371a341a94084a787a3a073507387a175a1a471a371) = box27686_27_gram809_run0 :=
  box27686_27_gram809_run0_eq

private def box27686_27_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram809_run0 0 0 3 7 (2865599171173) false).map Grid.toRows)
private def box27686_27_gram809_left : Option (Grid 12) := box27686_27_gram809_leftRows.map Grid.ofRows
private theorem box27686_27_gram809_left_eq : splitChild? row27686Orientation.signs box27686_27_gram809_run0 0 0 3 7 (2865599171173) false = box27686_27_gram809_left := by decide +kernel

private def box27686_27_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram809_run0 0 0 3 7 (2865599171173) true).map Grid.toRows)
private def box27686_27_gram809_right : Option (Grid 12) := box27686_27_gram809_rightRows.map Grid.ofRows
private theorem box27686_27_gram809_right_eq : splitChild? row27686Orientation.signs box27686_27_gram809_run0 0 0 3 7 (2865599171173) true = box27686_27_gram809_right := by decide +kernel

private def box27686_27_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram809_left.bind (run row27686Orientation.signs 32 0x529696a5a69395626352957192a0a940974063b996b8b398917498a392a3a9839783987352739173403186213270a94061a597a387a382a3a273827381732173a073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram810_run0 : Option (Grid 12) := box27686_27_gram810_run0Rows.map Grid.ofRows
private theorem box27686_27_gram810_run0_eq : (box27686_27_gram809_left.bind (run row27686Orientation.signs 32 0x529696a5a69395626352957192a0a940974063b996b8b398917498a392a3a9839783987352739173403186213270a94061a597a387a382a3a273827381732173a073a6536352a3715371437170313270)) = box27686_27_gram810_run0 := by decide +kernel

private def box27686_27_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram810_run0.bind (run row27686Orientation.signs 8 0x529696a5a69395626352957192a0a940))).map Grid.toRows)
private def box27686_27_gram810_run32 : Option (Grid 12) := box27686_27_gram810_run32Rows.map Grid.ofRows
private theorem box27686_27_gram810_run32_eq : (box27686_27_gram810_run0.bind (run row27686Orientation.signs 8 0x529696a5a69395626352957192a0a940)) = box27686_27_gram810_run32 := by decide +kernel

private theorem box27686_27_gram810_run : box27686_27_gram809_left.bind (run row27686Orientation.signs 40 0x529696a5a69395626352957192a0a940974063b996b8b398917498a392a3a9839783987352739173403186213270a94061a597a387a382a3a273827381732173a073a6536352a3715371437170313270) = box27686_27_gram810_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x529696a5a69395626352957192a0a940974063b996b8b398917498a392a3a9839783987352739173403186213270a94061a597a387a382a3a273827381732173a073a6536352a3715371437170313270 box27686_27_gram810_run0_eq (box27686_27_gram810_run32_eq)

def box27686_27_gram810 : Tree 12 := .close 40 0x529696a5a69395626352957192a0a940974063b996b8b398917498a392a3a9839783987352739173403186213270a94061a597a387a382a3a273827381732173a073a6536352a3715371437170313270
private theorem box27686_27_gram810_checked : box27686_27_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram809_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram810_run (by decide +kernel)

private def box27686_27_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram809_right.bind (run row27686Orientation.signs 32 0x9265967376929562635296719571974063b996b8b398917498a392a390a3978352734031862192a03270a94061a587a382a3a9839873a273827381732173a073a65376536352a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram811_run0 : Option (Grid 12) := box27686_27_gram811_run0Rows.map Grid.ofRows
private theorem box27686_27_gram811_run0_eq : (box27686_27_gram809_right.bind (run row27686Orientation.signs 32 0x9265967376929562635296719571974063b996b8b398917498a392a390a3978352734031862192a03270a94061a587a382a3a9839873a273827381732173a073a65376536352a3715371437170313270)) = box27686_27_gram811_run0 := by decide +kernel

private def box27686_27_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram811_run0.bind (run row27686Orientation.signs 8 0x92659673769295626352967195719740))).map Grid.toRows)
private def box27686_27_gram811_run32 : Option (Grid 12) := box27686_27_gram811_run32Rows.map Grid.ofRows
private theorem box27686_27_gram811_run32_eq : (box27686_27_gram811_run0.bind (run row27686Orientation.signs 8 0x92659673769295626352967195719740)) = box27686_27_gram811_run32 := by decide +kernel

private theorem box27686_27_gram811_run : box27686_27_gram809_right.bind (run row27686Orientation.signs 40 0x9265967376929562635296719571974063b996b8b398917498a392a390a3978352734031862192a03270a94061a587a382a3a9839873a273827381732173a073a65376536352a3715371437170313270) = box27686_27_gram811_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x9265967376929562635296719571974063b996b8b398917498a392a390a3978352734031862192a03270a94061a587a382a3a9839873a273827381732173a073a65376536352a3715371437170313270 box27686_27_gram811_run0_eq (box27686_27_gram811_run32_eq)

def box27686_27_gram811 : Tree 12 := .close 40 0x9265967376929562635296719571974063b996b8b398917498a392a390a3978352734031862192a03270a94061a587a382a3a9839873a273827381732173a073a65376536352a3715371437170313270
private theorem box27686_27_gram811_checked : box27686_27_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram809_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram811_run (by decide +kernel)

def box27686_27_gram809 : Tree 12 := .split 27 0x87419740632090a38493a983605270515031984097a387a352738173807384715371a341a94084a787a3a073507387a175a1a471a371 3 7 (2865599171173) box27686_27_gram810 box27686_27_gram811
private theorem box27686_27_gram809_checked : box27686_27_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram808_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram809_run box27686_27_gram809_left_eq box27686_27_gram809_right_eq box27686_27_gram810_checked box27686_27_gram811_checked

private def box27686_27_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram808_right.bind (run row27686Orientation.signs 21 0x98406320807360528471503187a35371a34184a7a67587a3849352739853954387a175a154a1a471a341))).map Grid.toRows)
private def box27686_27_gram812_run0 : Option (Grid 12) := box27686_27_gram812_run0Rows.map Grid.ofRows
private theorem box27686_27_gram812_run0_eq : (box27686_27_gram808_right.bind (run row27686Orientation.signs 21 0x98406320807360528471503187a35371a34184a7a67587a3849352739853954387a175a154a1a471a341)) = box27686_27_gram812_run0 := by decide +kernel

private theorem box27686_27_gram812_run : box27686_27_gram808_right.bind (run row27686Orientation.signs 21 0x98406320807360528471503187a35371a34184a7a67587a3849352739853954387a175a154a1a471a341) = box27686_27_gram812_run0 :=
  box27686_27_gram812_run0_eq

private def box27686_27_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram812_run0 0 0 3 7 (2865599171173) false).map Grid.toRows)
private def box27686_27_gram812_left : Option (Grid 12) := box27686_27_gram812_leftRows.map Grid.ofRows
private theorem box27686_27_gram812_left_eq : splitChild? row27686Orientation.signs box27686_27_gram812_run0 0 0 3 7 (2865599171173) false = box27686_27_gram812_left := by decide +kernel

private def box27686_27_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram812_run0 0 0 3 7 (2865599171173) true).map Grid.toRows)
private def box27686_27_gram812_right : Option (Grid 12) := box27686_27_gram812_rightRows.map Grid.ofRows
private theorem box27686_27_gram812_right_eq : splitChild? row27686Orientation.signs box27686_27_gram812_run0 0 0 3 7 (2865599171173) true = box27686_27_gram812_right := by decide +kernel

private def box27686_27_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram812_left.bind (run row27686Orientation.signs 8 0x3270a940984084935273a07370313270))).map Grid.toRows)
private def box27686_27_gram813_run0 : Option (Grid 12) := box27686_27_gram813_run0Rows.map Grid.ofRows
private theorem box27686_27_gram813_run0_eq : (box27686_27_gram812_left.bind (run row27686Orientation.signs 8 0x3270a940984084935273a07370313270)) = box27686_27_gram813_run0 := by decide +kernel

private theorem box27686_27_gram813_run : box27686_27_gram812_left.bind (run row27686Orientation.signs 8 0x3270a940984084935273a07370313270) = box27686_27_gram813_run0 :=
  box27686_27_gram813_run0_eq

private def box27686_27_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram813_run0 0 0 1 7 (-90355988240426) false).map Grid.toRows)
private def box27686_27_gram813_left : Option (Grid 12) := box27686_27_gram813_leftRows.map Grid.ofRows
private theorem box27686_27_gram813_left_eq : splitChild? row27686Orientation.signs box27686_27_gram813_run0 0 0 1 7 (-90355988240426) false = box27686_27_gram813_left := by decide +kernel

private def box27686_27_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram813_run0 0 0 1 7 (-90355988240426) true).map Grid.toRows)
private def box27686_27_gram813_right : Option (Grid 12) := box27686_27_gram813_rightRows.map Grid.ofRows
private theorem box27686_27_gram813_right_eq : splitChild? row27686Orientation.signs box27686_27_gram813_run0 0 0 1 7 (-90355988240426) true = box27686_27_gram813_right := by decide +kernel

private def box27686_27_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram813_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a398739673827381732173a65376926352967153718741862192a082703270a940974061a597a387a392a390a380a38493a983a273827352732173a0738073a65376539143635275a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram814_run0 : Option (Grid 12) := box27686_27_gram814_run0Rows.map Grid.ofRows
private theorem box27686_27_gram814_run0_eq : (box27686_27_gram813_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a398739673827381732173a65376926352967153718741862192a082703270a940974061a597a387a392a390a380a38493a983a273827352732173a0738073a65376539143635275a1a4718471a3716371537143717031)) = box27686_27_gram814_run0 := by decide +kernel

private def box27686_27_gram814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram814_run0.bind (run row27686Orientation.signs 16 0x862186b996b861a598a398739673827381732173a65376926352967153718741))).map Grid.toRows)
private def box27686_27_gram814_run32 : Option (Grid 12) := box27686_27_gram814_run32Rows.map Grid.ofRows
private theorem box27686_27_gram814_run32_eq : (box27686_27_gram814_run0.bind (run row27686Orientation.signs 16 0x862186b996b861a598a398739673827381732173a65376926352967153718741)) = box27686_27_gram814_run32 := by decide +kernel

private theorem box27686_27_gram814_run : box27686_27_gram813_left.bind (run row27686Orientation.signs 48 0x862186b996b861a598a398739673827381732173a65376926352967153718741862192a082703270a940974061a597a387a392a390a380a38493a983a273827352732173a0738073a65376539143635275a1a4718471a3716371537143717031) = box27686_27_gram814_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x862186b996b861a598a398739673827381732173a65376926352967153718741862192a082703270a940974061a597a387a392a390a380a38493a983a273827352732173a0738073a65376539143635275a1a4718471a3716371537143717031 box27686_27_gram814_run0_eq (box27686_27_gram814_run32_eq)

def box27686_27_gram814 : Tree 12 := .close 48 0x862186b996b861a598a398739673827381732173a65376926352967153718741862192a082703270a940974061a597a387a392a390a380a38493a983a273827352732173a0738073a65376539143635275a1a4718471a3716371537143717031
private theorem box27686_27_gram814_checked : box27686_27_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram813_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram814_run (by decide +kernel)

private def box27686_27_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram813_right.bind (run row27686Orientation.signs 32 0x926592a3a9839683a382956296526352957182618621632192a0a9409740914086b961a596a392a39873a2738273527381732173a65363529671537140313270a940974061a5a67597a387a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram815_run0 : Option (Grid 12) := box27686_27_gram815_run0Rows.map Grid.ofRows
private theorem box27686_27_gram815_run0_eq : (box27686_27_gram813_right.bind (run row27686Orientation.signs 32 0x926592a3a9839683a382956296526352957182618621632192a0a9409740914086b961a596a392a39873a2738273527381732173a65363529671537140313270a940974061a5a67597a387a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031)) = box27686_27_gram815_run0 := by decide +kernel

private def box27686_27_gram815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram815_run0.bind (run row27686Orientation.signs 22 0x926592a3a9839683a382956296526352957182618621632192a0a9409740914086b961a596a392a39873a273))).map Grid.toRows)
private def box27686_27_gram815_run32 : Option (Grid 12) := box27686_27_gram815_run32Rows.map Grid.ofRows
private theorem box27686_27_gram815_run32_eq : (box27686_27_gram815_run0.bind (run row27686Orientation.signs 22 0x926592a3a9839683a382956296526352957182618621632192a0a9409740914086b961a596a392a39873a273)) = box27686_27_gram815_run32 := by decide +kernel

private theorem box27686_27_gram815_run : box27686_27_gram813_right.bind (run row27686Orientation.signs 54 0x926592a3a9839683a382956296526352957182618621632192a0a9409740914086b961a596a392a39873a2738273527381732173a65363529671537140313270a940974061a5a67597a387a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031) = box27686_27_gram815_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x926592a3a9839683a382956296526352957182618621632192a0a9409740914086b961a596a392a39873a2738273527381732173a65363529671537140313270a940974061a5a67597a387a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031 box27686_27_gram815_run0_eq (box27686_27_gram815_run32_eq)

def box27686_27_gram815 : Tree 12 := .close 54 0x926592a3a9839683a382956296526352957182618621632192a0a9409740914086b961a596a392a39873a2738273527381732173a65363529671537140313270a940974061a5a67597a387a375a390a3a9835273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_27_gram815_checked : box27686_27_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram813_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram815_run (by decide +kernel)

def box27686_27_gram813 : Tree 12 := .split 8 0x3270a940984084935273a07370313270 1 7 (-90355988240426) box27686_27_gram814 box27686_27_gram815
private theorem box27686_27_gram813_checked : box27686_27_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram812_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram813_run box27686_27_gram813_left_eq box27686_27_gram813_right_eq box27686_27_gram814_checked box27686_27_gram815_checked

private def box27686_27_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram812_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a59671a62161a58471a621817361a587939873a940974097a390a38493a983a273827352732173a6537653635240313270a940984087a384935273a07380739143a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram816_run0 : Option (Grid 12) := box27686_27_gram816_run0Rows.map Grid.ofRows
private theorem box27686_27_gram816_run0_eq : (box27686_27_gram812_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a59671a62161a58471a621817361a587939873a940974097a390a38493a983a273827352732173a6537653635240313270a940984087a384935273a07380739143a3715371437170313270)) = box27686_27_gram816_run0 := by decide +kernel

private def box27686_27_gram816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram816_run0.bind (run row27686Orientation.signs 18 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a59671a62161a58471a621))).map Grid.toRows)
private def box27686_27_gram816_run32 : Option (Grid 12) := box27686_27_gram816_run32Rows.map Grid.ofRows
private theorem box27686_27_gram816_run32_eq : (box27686_27_gram816_run0.bind (run row27686Orientation.signs 18 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a59671a62161a58471a621)) = box27686_27_gram816_run32 := by decide +kernel

private theorem box27686_27_gram816_run : box27686_27_gram812_right.bind (run row27686Orientation.signs 50 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a59671a62161a58471a621817361a587939873a940974097a390a38493a983a273827352732173a6537653635240313270a940984087a384935273a07380739143a3715371437170313270) = box27686_27_gram816_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a59671a62161a58471a621817361a587939873a940974097a390a38493a983a273827352732173a6537653635240313270a940984087a384935273a07380739143a3715371437170313270 box27686_27_gram816_run0_eq (box27686_27_gram816_run32_eq)

private def box27686_27_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram816_run32 0 0 1 7 (-90355988240426) false).map Grid.toRows)
private def box27686_27_gram816_left : Option (Grid 12) := box27686_27_gram816_leftRows.map Grid.ofRows
private theorem box27686_27_gram816_left_eq : splitChild? row27686Orientation.signs box27686_27_gram816_run32 0 0 1 7 (-90355988240426) false = box27686_27_gram816_left := by decide +kernel

private def box27686_27_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram816_run32 0 0 1 7 (-90355988240426) true).map Grid.toRows)
private def box27686_27_gram816_right : Option (Grid 12) := box27686_27_gram816_rightRows.map Grid.ofRows
private theorem box27686_27_gram816_right_eq : splitChild? row27686Orientation.signs box27686_27_gram816_run32 0 0 1 7 (-90355988240426) true = box27686_27_gram816_right := by decide +kernel

private def box27686_27_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram816_left.bind (run row27686Orientation.signs 32 0x98b696a598a3a9839873957395715371a341a62186218270a9409740914086b996a561a597a387a396a395a390a380a3a983a273827381732173a07380739543914375a1a4715471a37163715371437187417031a621))).map Grid.toRows)
private def box27686_27_gram817_run0 : Option (Grid 12) := box27686_27_gram817_run0Rows.map Grid.ofRows
private theorem box27686_27_gram817_run0_eq : (box27686_27_gram816_left.bind (run row27686Orientation.signs 32 0x98b696a598a3a9839873957395715371a341a62186218270a9409740914086b996a561a597a387a396a395a390a380a3a983a273827381732173a07380739543914375a1a4715471a37163715371437187417031a621)) = box27686_27_gram817_run0 := by decide +kernel

private def box27686_27_gram817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram817_run0.bind (run row27686Orientation.signs 11 0x98b696a598a3a9839873957395715371a341a6218621))).map Grid.toRows)
private def box27686_27_gram817_run32 : Option (Grid 12) := box27686_27_gram817_run32Rows.map Grid.ofRows
private theorem box27686_27_gram817_run32_eq : (box27686_27_gram817_run0.bind (run row27686Orientation.signs 11 0x98b696a598a3a9839873957395715371a341a6218621)) = box27686_27_gram817_run32 := by decide +kernel

private theorem box27686_27_gram817_run : box27686_27_gram816_left.bind (run row27686Orientation.signs 43 0x98b696a598a3a9839873957395715371a341a62186218270a9409740914086b996a561a597a387a396a395a390a380a3a983a273827381732173a07380739543914375a1a4715471a37163715371437187417031a621) = box27686_27_gram817_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b696a598a3a9839873957395715371a341a62186218270a9409740914086b996a561a597a387a396a395a390a380a3a983a273827381732173a07380739543914375a1a4715471a37163715371437187417031a621 box27686_27_gram817_run0_eq (box27686_27_gram817_run32_eq)

def box27686_27_gram817 : Tree 12 := .close 43 0x98b696a598a3a9839873957395715371a341a62186218270a9409740914086b996a561a597a387a396a395a390a380a3a983a273827381732173a07380739543914375a1a4715471a37163715371437187417031a621
private theorem box27686_27_gram817_checked : box27686_27_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram816_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram817_run (by decide +kernel)

private def box27686_27_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram816_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a685987396738573769263528571862192a082703270a940974086b996a597a387a396a395a392a380a3a983527381732173a07380739543635275a15471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram818_run0 : Option (Grid 12) := box27686_27_gram818_run0Rows.map Grid.ofRows
private theorem box27686_27_gram818_run0_eq : (box27686_27_gram816_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a685987396738573769263528571862192a082703270a940974086b996a597a387a396a395a392a380a3a983527381732173a07380739543635275a15471a3716371537143717031)) = box27686_27_gram818_run0 := by decide +kernel

private def box27686_27_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram818_run0.bind (run row27686Orientation.signs 7 0x63a996b898b6a685987396738573))).map Grid.toRows)
private def box27686_27_gram818_run32 : Option (Grid 12) := box27686_27_gram818_run32Rows.map Grid.ofRows
private theorem box27686_27_gram818_run32_eq : (box27686_27_gram818_run0.bind (run row27686Orientation.signs 7 0x63a996b898b6a685987396738573)) = box27686_27_gram818_run32 := by decide +kernel

private theorem box27686_27_gram818_run : box27686_27_gram816_right.bind (run row27686Orientation.signs 39 0x63a996b898b6a685987396738573769263528571862192a082703270a940974086b996a597a387a396a395a392a380a3a983527381732173a07380739543635275a15471a3716371537143717031) = box27686_27_gram818_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63a996b898b6a685987396738573769263528571862192a082703270a940974086b996a597a387a396a395a392a380a3a983527381732173a07380739543635275a15471a3716371537143717031 box27686_27_gram818_run0_eq (box27686_27_gram818_run32_eq)

def box27686_27_gram818 : Tree 12 := .close 39 0x63a996b898b6a685987396738573769263528571862192a082703270a940974086b996a597a387a396a395a392a380a3a983527381732173a07380739543635275a15471a3716371537143717031
private theorem box27686_27_gram818_checked : box27686_27_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram816_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram818_run (by decide +kernel)

def box27686_27_gram816 : Tree 12 := .split 50 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a59671a62161a58471a621817361a587939873a940974097a390a38493a983a273827352732173a6537653635240313270a940984087a384935273a07380739143a3715371437170313270 1 7 (-90355988240426) box27686_27_gram817 box27686_27_gram818
private theorem box27686_27_gram816_checked : box27686_27_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram812_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram816_run box27686_27_gram816_left_eq box27686_27_gram816_right_eq box27686_27_gram817_checked box27686_27_gram818_checked

def box27686_27_gram812 : Tree 12 := .split 21 0x98406320807360528471503187a35371a34184a7a67587a3849352739853954387a175a154a1a471a341 3 7 (2865599171173) box27686_27_gram813 box27686_27_gram816
private theorem box27686_27_gram812_checked : box27686_27_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram808_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram812_run box27686_27_gram812_left_eq box27686_27_gram812_right_eq box27686_27_gram813_checked box27686_27_gram816_checked

def box27686_27_gram808 : Tree 12 := .split 5 0x40313270537143717031 1 10 (129705310144092) box27686_27_gram809 box27686_27_gram812
theorem box27686_27_gram808_checked : box27686_27_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram807_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram808_run box27686_27_gram808_left_eq box27686_27_gram808_right_eq box27686_27_gram809_checked box27686_27_gram812_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
