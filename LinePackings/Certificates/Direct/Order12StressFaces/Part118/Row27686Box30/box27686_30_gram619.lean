module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram605_right.bind (run row27686Orientation.signs 5 0x98314031914343717341))).map Grid.toRows)
private def box27686_30_gram619_run0 : Option (Grid 12) := box27686_30_gram619_run0Rows.map Grid.ofRows
private theorem box27686_30_gram619_run0_eq : (box27686_30_gram605_right.bind (run row27686Orientation.signs 5 0x98314031914343717341)) = box27686_30_gram619_run0 := by decide +kernel

private theorem box27686_30_gram619_run : box27686_30_gram605_right.bind (run row27686Orientation.signs 5 0x98314031914343717341) = box27686_30_gram619_run0 :=
  box27686_30_gram619_run0_eq

private def box27686_30_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram619_run0 0 0 3 7 (-35695119866414) false).map Grid.toRows)
private def box27686_30_gram619_left : Option (Grid 12) := box27686_30_gram619_leftRows.map Grid.ofRows
private theorem box27686_30_gram619_left_eq : splitChild? row27686Orientation.signs box27686_30_gram619_run0 0 0 3 7 (-35695119866414) false = box27686_30_gram619_left := by decide +kernel

private def box27686_30_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram619_run0 0 0 3 7 (-35695119866414) true).map Grid.toRows)
private def box27686_30_gram619_right : Option (Grid 12) := box27686_30_gram619_rightRows.map Grid.ofRows
private theorem box27686_30_gram619_right_eq : splitChild? row27686Orientation.signs box27686_30_gram619_run0 0 0 3 7 (-35695119866414) true = box27686_30_gram619_right := by decide +kernel

private def box27686_30_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram619_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_30_gram620_run0 : Option (Grid 12) := box27686_30_gram620_run0Rows.map Grid.ofRows
private theorem box27686_30_gram620_run0_eq : (box27686_30_gram619_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_30_gram620_run0 := by decide +kernel

private theorem box27686_30_gram620_run : box27686_30_gram619_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_30_gram620_run0 :=
  box27686_30_gram620_run0_eq

def box27686_30_gram620 : Tree 12 := .close 1 0x3174
private theorem box27686_30_gram620_checked : box27686_30_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram619_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram620_run (by decide +kernel)

private def box27686_30_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram619_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_30_gram621_run0 : Option (Grid 12) := box27686_30_gram621_run0Rows.map Grid.ofRows
private theorem box27686_30_gram621_run0_eq : (box27686_30_gram619_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_30_gram621_run0 := by decide +kernel

private theorem box27686_30_gram621_run : box27686_30_gram619_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_30_gram621_run0 :=
  box27686_30_gram621_run0_eq

private def box27686_30_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram621_run0 0 0 1 10 (129496903496070) false).map Grid.toRows)
private def box27686_30_gram621_left : Option (Grid 12) := box27686_30_gram621_leftRows.map Grid.ofRows
private theorem box27686_30_gram621_left_eq : splitChild? row27686Orientation.signs box27686_30_gram621_run0 0 0 1 10 (129496903496070) false = box27686_30_gram621_left := by decide +kernel

private def box27686_30_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram621_run0 0 0 1 10 (129496903496070) true).map Grid.toRows)
private def box27686_30_gram621_right : Option (Grid 12) := box27686_30_gram621_rightRows.map Grid.ofRows
private theorem box27686_30_gram621_right_eq : splitChild? row27686Orientation.signs box27686_30_gram621_run0 0 0 1 10 (129496903496070) true = box27686_30_gram621_right := by decide +kernel

private def box27686_30_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram621_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_30_gram622_run0 : Option (Grid 12) := box27686_30_gram622_run0Rows.map Grid.ofRows
private theorem box27686_30_gram622_run0_eq : (box27686_30_gram621_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_30_gram622_run0 := by decide +kernel

private theorem box27686_30_gram622_run : box27686_30_gram621_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_30_gram622_run0 :=
  box27686_30_gram622_run0_eq

private def box27686_30_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram622_run0 0 0 1 7 (-92607445989292) false).map Grid.toRows)
private def box27686_30_gram622_left : Option (Grid 12) := box27686_30_gram622_leftRows.map Grid.ofRows
private theorem box27686_30_gram622_left_eq : splitChild? row27686Orientation.signs box27686_30_gram622_run0 0 0 1 7 (-92607445989292) false = box27686_30_gram622_left := by decide +kernel

private def box27686_30_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram622_run0 0 0 1 7 (-92607445989292) true).map Grid.toRows)
private def box27686_30_gram622_right : Option (Grid 12) := box27686_30_gram622_rightRows.map Grid.ofRows
private theorem box27686_30_gram622_right_eq : splitChild? row27686Orientation.signs box27686_30_gram622_run0 0 0 1 7 (-92607445989292) true = box27686_30_gram622_right := by decide +kernel

private def box27686_30_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram622_left.bind (run row27686Orientation.signs 31 0x63529731974091406320b39887a38793987392735273605298715371a341a0415031403132709740914087a35273904375a1a471a3715371437197417031))).map Grid.toRows)
private def box27686_30_gram623_run0 : Option (Grid 12) := box27686_30_gram623_run0Rows.map Grid.ofRows
private theorem box27686_30_gram623_run0_eq : (box27686_30_gram622_left.bind (run row27686Orientation.signs 31 0x63529731974091406320b39887a38793987392735273605298715371a341a0415031403132709740914087a35273904375a1a471a3715371437197417031)) = box27686_30_gram623_run0 := by decide +kernel

private theorem box27686_30_gram623_run : box27686_30_gram622_left.bind (run row27686Orientation.signs 31 0x63529731974091406320b39887a38793987392735273605298715371a341a0415031403132709740914087a35273904375a1a471a3715371437197417031) = box27686_30_gram623_run0 :=
  box27686_30_gram623_run0_eq

private def box27686_30_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram623_run0 0 0 3 7 (-30406480078686) false).map Grid.toRows)
private def box27686_30_gram623_left : Option (Grid 12) := box27686_30_gram623_leftRows.map Grid.ofRows
private theorem box27686_30_gram623_left_eq : splitChild? row27686Orientation.signs box27686_30_gram623_run0 0 0 3 7 (-30406480078686) false = box27686_30_gram623_left := by decide +kernel

private def box27686_30_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram623_run0 0 0 3 7 (-30406480078686) true).map Grid.toRows)
private def box27686_30_gram623_right : Option (Grid 12) := box27686_30_gram623_rightRows.map Grid.ofRows
private theorem box27686_30_gram623_right_eq : splitChild? row27686Orientation.signs box27686_30_gram623_run0 0 0 3 7 (-30406480078686) true = box27686_30_gram623_right := by decide +kernel

private def box27686_30_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram623_left.bind (run row27686Orientation.signs 32 0x63a996b8a695a6858573635285718621a94086b995b6529696a561a596a392a387939873b5739573a273827381732173a653635296a16371a041973140313270a94097409140b39861a5a675b79487a3a983b783987352739173a073a65390437632a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram624_run0 : Option (Grid 12) := box27686_30_gram624_run0Rows.map Grid.ofRows
private theorem box27686_30_gram624_run0_eq : (box27686_30_gram623_left.bind (run row27686Orientation.signs 32 0x63a996b8a695a6858573635285718621a94086b995b6529696a561a596a392a387939873b5739573a273827381732173a653635296a16371a041973140313270a94097409140b39861a5a675b79487a3a983b783987352739173a073a65390437632a3715371437170313270)) = box27686_30_gram624_run0 := by decide +kernel

private def box27686_30_gram624_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram624_run0.bind (run row27686Orientation.signs 22 0x63a996b8a695a6858573635285718621a94086b995b6529696a561a596a392a387939873b5739573a2738273))).map Grid.toRows)
private def box27686_30_gram624_run32 : Option (Grid 12) := box27686_30_gram624_run32Rows.map Grid.ofRows
private theorem box27686_30_gram624_run32_eq : (box27686_30_gram624_run0.bind (run row27686Orientation.signs 22 0x63a996b8a695a6858573635285718621a94086b995b6529696a561a596a392a387939873b5739573a2738273)) = box27686_30_gram624_run32 := by decide +kernel

private theorem box27686_30_gram624_run : box27686_30_gram623_left.bind (run row27686Orientation.signs 54 0x63a996b8a695a6858573635285718621a94086b995b6529696a561a596a392a387939873b5739573a273827381732173a653635296a16371a041973140313270a94097409140b39861a5a675b79487a3a983b783987352739173a073a65390437632a3715371437170313270) = box27686_30_gram624_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x63a996b8a695a6858573635285718621a94086b995b6529696a561a596a392a387939873b5739573a273827381732173a653635296a16371a041973140313270a94097409140b39861a5a675b79487a3a983b783987352739173a073a65390437632a3715371437170313270 box27686_30_gram624_run0_eq (box27686_30_gram624_run32_eq)

def box27686_30_gram624 : Tree 12 := .close 54 0x63a996b8a695a6858573635285718621a94086b995b6529696a561a596a392a387939873b5739573a273827381732173a653635296a16371a041973140313270a94097409140b39861a5a675b79487a3a983b783987352739173a073a65390437632a3715371437170313270
private theorem box27686_30_gram624_checked : box27686_30_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram623_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram624_run (by decide +kernel)

private def box27686_30_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram623_right.bind (run row27686Orientation.signs 32 0x98b69673769263527632862186b963b8b398529696a561a596a392a398739573a2738273527381732173a653635296a195713270a940974061a5a67587a38793a98352739173a073a6537632a371637170313270))).map Grid.toRows)
private def box27686_30_gram625_run0 : Option (Grid 12) := box27686_30_gram625_run0Rows.map Grid.ofRows
private theorem box27686_30_gram625_run0_eq : (box27686_30_gram623_right.bind (run row27686Orientation.signs 32 0x98b69673769263527632862186b963b8b398529696a561a596a392a398739573a2738273527381732173a653635296a195713270a940974061a5a67587a38793a98352739173a073a6537632a371637170313270)) = box27686_30_gram625_run0 := by decide +kernel

private def box27686_30_gram625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram625_run0.bind (run row27686Orientation.signs 10 0x98b69673769263527632862186b963b8b3985296))).map Grid.toRows)
private def box27686_30_gram625_run32 : Option (Grid 12) := box27686_30_gram625_run32Rows.map Grid.ofRows
private theorem box27686_30_gram625_run32_eq : (box27686_30_gram625_run0.bind (run row27686Orientation.signs 10 0x98b69673769263527632862186b963b8b3985296)) = box27686_30_gram625_run32 := by decide +kernel

private theorem box27686_30_gram625_run : box27686_30_gram623_right.bind (run row27686Orientation.signs 42 0x98b69673769263527632862186b963b8b398529696a561a596a392a398739573a2738273527381732173a653635296a195713270a940974061a5a67587a38793a98352739173a073a6537632a371637170313270) = box27686_30_gram625_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b69673769263527632862186b963b8b398529696a561a596a392a398739573a2738273527381732173a653635296a195713270a940974061a5a67587a38793a98352739173a073a6537632a371637170313270 box27686_30_gram625_run0_eq (box27686_30_gram625_run32_eq)

def box27686_30_gram625 : Tree 12 := .close 42 0x98b69673769263527632862186b963b8b398529696a561a596a392a398739573a2738273527381732173a653635296a195713270a940974061a5a67587a38793a98352739173a073a6537632a371637170313270
private theorem box27686_30_gram625_checked : box27686_30_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram623_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram625_run (by decide +kernel)

def box27686_30_gram623 : Tree 12 := .split 31 0x63529731974091406320b39887a38793987392735273605298715371a341a0415031403132709740914087a35273904375a1a471a3715371437197417031 3 7 (-30406480078686) box27686_30_gram624 box27686_30_gram625
private theorem box27686_30_gram623_checked : box27686_30_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram622_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram623_run box27686_30_gram623_left_eq box27686_30_gram623_right_eq box27686_30_gram624_checked box27686_30_gram625_checked

private def box27686_30_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram622_right.bind (run row27686Orientation.signs 31 0x635295719731a940984097409140632080a3a98352739043605280918471a041973150314031327087a384935273a073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_30_gram626_run0 : Option (Grid 12) := box27686_30_gram626_run0Rows.map Grid.ofRows
private theorem box27686_30_gram626_run0_eq : (box27686_30_gram622_right.bind (run row27686Orientation.signs 31 0x635295719731a940984097409140632080a3a98352739043605280918471a041973150314031327087a384935273a073914375a1a471a371537143717031)) = box27686_30_gram626_run0 := by decide +kernel

private theorem box27686_30_gram626_run : box27686_30_gram622_right.bind (run row27686Orientation.signs 31 0x635295719731a940984097409140632080a3a98352739043605280918471a041973150314031327087a384935273a073914375a1a471a371537143717031) = box27686_30_gram626_run0 :=
  box27686_30_gram626_run0_eq

private def box27686_30_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram626_run0 0 0 3 7 (-30406480078686) false).map Grid.toRows)
private def box27686_30_gram626_left : Option (Grid 12) := box27686_30_gram626_leftRows.map Grid.ofRows
private theorem box27686_30_gram626_left_eq : splitChild? row27686Orientation.signs box27686_30_gram626_run0 0 0 3 7 (-30406480078686) false = box27686_30_gram626_left := by decide +kernel

private def box27686_30_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram626_run0 0 0 3 7 (-30406480078686) true).map Grid.toRows)
private def box27686_30_gram626_right : Option (Grid 12) := box27686_30_gram626_rightRows.map Grid.ofRows
private theorem box27686_30_gram626_right_eq : splitChild? row27686Orientation.signs box27686_30_gram626_run0 0 0 3 7 (-30406480078686) true = box27686_30_gram626_right := by decide +kernel

private def box27686_30_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram626_left.bind (run row27686Orientation.signs 32 0x7693765363527632321063a996b898b652969673927352732173a6537653635276328621321086b9529661a592a3987396739573a27392738273527381732173a653765363527632637197319650a940974091409610321061a592a3879398739573a2739273527321735073a65390436352605276325371a04140313270974087a375a35273a0736352a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram627_run0 : Option (Grid 12) := box27686_30_gram627_run0Rows.map Grid.ofRows
private theorem box27686_30_gram627_run0_eq : (box27686_30_gram626_left.bind (run row27686Orientation.signs 32 0x7693765363527632321063a996b898b652969673927352732173a6537653635276328621321086b9529661a592a3987396739573a27392738273527381732173a653765363527632637197319650a940974091409610321061a592a3879398739573a2739273527321735073a65390436352605276325371a04140313270974087a375a35273a0736352a3715371437170313270)) = box27686_30_gram627_run0 := by decide +kernel

private def box27686_30_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram627_run0.bind (run row27686Orientation.signs 32 0x7693765363527632321063a996b898b652969673927352732173a6537653635276328621321086b9529661a592a3987396739573a27392738273527381732173a653765363527632637197319650a94097409140))).map Grid.toRows)
private def box27686_30_gram627_run32 : Option (Grid 12) := box27686_30_gram627_run32Rows.map Grid.ofRows
private theorem box27686_30_gram627_run32_eq : (box27686_30_gram627_run0.bind (run row27686Orientation.signs 32 0x7693765363527632321063a996b898b652969673927352732173a6537653635276328621321086b9529661a592a3987396739573a27392738273527381732173a653765363527632637197319650a94097409140)) = box27686_30_gram627_run32 := by decide +kernel

private def box27686_30_gram627_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram627_run32.bind (run row27686Orientation.signs 10 0x7693765363527632321063a996b898b652969673))).map Grid.toRows)
private def box27686_30_gram627_run64 : Option (Grid 12) := box27686_30_gram627_run64Rows.map Grid.ofRows
private theorem box27686_30_gram627_run64_eq : (box27686_30_gram627_run32.bind (run row27686Orientation.signs 10 0x7693765363527632321063a996b898b652969673)) = box27686_30_gram627_run64 := by decide +kernel

private theorem box27686_30_gram627_run : box27686_30_gram626_left.bind (run row27686Orientation.signs 74 0x7693765363527632321063a996b898b652969673927352732173a6537653635276328621321086b9529661a592a3987396739573a27392738273527381732173a653765363527632637197319650a940974091409610321061a592a3879398739573a2739273527321735073a65390436352605276325371a04140313270974087a375a35273a0736352a3715371437170313270) = box27686_30_gram627_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x7693765363527632321063a996b898b652969673927352732173a6537653635276328621321086b9529661a592a3987396739573a27392738273527381732173a653765363527632637197319650a940974091409610321061a592a3879398739573a2739273527321735073a65390436352605276325371a04140313270974087a375a35273a0736352a3715371437170313270 box27686_30_gram627_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x7693765363527632321063a996b898b652969673927352732173a6537653635276328621321086b9529661a592a3987396739573a27392738273527381732173a653765363527632637197319650a94097409140 box27686_30_gram627_run32_eq (box27686_30_gram627_run64_eq))

def box27686_30_gram627 : Tree 12 := .close 74 0x7693765363527632321063a996b898b652969673927352732173a6537653635276328621321086b9529661a592a3987396739573a27392738273527381732173a653765363527632637197319650a940974091409610321061a592a3879398739573a2739273527321735073a65390436352605276325371a04140313270974087a375a35273a0736352a3715371437170313270
private theorem box27686_30_gram627_checked : box27686_30_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram626_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram627_run (by decide +kernel)

private def box27686_30_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram626_right.bind (run row27686Orientation.signs 32 0xb1a8ba98b19898b696a586a5a965a693a653956296526352321086b996b8529692a39673a27352732173765363528621321086b9529661a592a39673a273827352732173a6537653635276326371321096a3b1938573527381732173a65363527632321087939873957352732173635296a16371537197313270a9409740914061a5a67587a375a390a3a983987392735273a073a65363527632a37170313270))).map Grid.toRows)
private def box27686_30_gram628_run0 : Option (Grid 12) := box27686_30_gram628_run0Rows.map Grid.ofRows
private theorem box27686_30_gram628_run0_eq : (box27686_30_gram626_right.bind (run row27686Orientation.signs 32 0xb1a8ba98b19898b696a586a5a965a693a653956296526352321086b996b8529692a39673a27352732173765363528621321086b9529661a592a39673a273827352732173a6537653635276326371321096a3b1938573527381732173a65363527632321087939873957352732173635296a16371537197313270a9409740914061a5a67587a375a390a3a983987392735273a073a65363527632a37170313270)) = box27686_30_gram628_run0 := by decide +kernel

private def box27686_30_gram628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram628_run0.bind (run row27686Orientation.signs 32 0xb1a8ba98b19898b696a586a5a965a693a653956296526352321086b996b8529692a39673a27352732173765363528621321086b9529661a592a39673a273827352732173a6537653635276326371321096a3b1938573527381732173a6536352))).map Grid.toRows)
private def box27686_30_gram628_run32 : Option (Grid 12) := box27686_30_gram628_run32Rows.map Grid.ofRows
private theorem box27686_30_gram628_run32_eq : (box27686_30_gram628_run0.bind (run row27686Orientation.signs 32 0xb1a8ba98b19898b696a586a5a965a693a653956296526352321086b996b8529692a39673a27352732173765363528621321086b9529661a592a39673a273827352732173a6537653635276326371321096a3b1938573527381732173a6536352)) = box27686_30_gram628_run32 := by decide +kernel

private def box27686_30_gram628_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram628_run32.bind (run row27686Orientation.signs 16 0xb1a8ba98b19898b696a586a5a965a693a653956296526352321086b996b85296))).map Grid.toRows)
private def box27686_30_gram628_run64 : Option (Grid 12) := box27686_30_gram628_run64Rows.map Grid.ofRows
private theorem box27686_30_gram628_run64_eq : (box27686_30_gram628_run32.bind (run row27686Orientation.signs 16 0xb1a8ba98b19898b696a586a5a965a693a653956296526352321086b996b85296)) = box27686_30_gram628_run64 := by decide +kernel

private theorem box27686_30_gram628_run : box27686_30_gram626_right.bind (run row27686Orientation.signs 80 0xb1a8ba98b19898b696a586a5a965a693a653956296526352321086b996b8529692a39673a27352732173765363528621321086b9529661a592a39673a273827352732173a6537653635276326371321096a3b1938573527381732173a65363527632321087939873957352732173635296a16371537197313270a9409740914061a5a67587a375a390a3a983987392735273a073a65363527632a37170313270) = box27686_30_gram628_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0xb1a8ba98b19898b696a586a5a965a693a653956296526352321086b996b8529692a39673a27352732173765363528621321086b9529661a592a39673a273827352732173a6537653635276326371321096a3b1938573527381732173a65363527632321087939873957352732173635296a16371537197313270a9409740914061a5a67587a375a390a3a983987392735273a073a65363527632a37170313270 box27686_30_gram628_run0_eq (run_from_eq row27686Orientation.signs 32 16 0xb1a8ba98b19898b696a586a5a965a693a653956296526352321086b996b8529692a39673a27352732173765363528621321086b9529661a592a39673a273827352732173a6537653635276326371321096a3b1938573527381732173a6536352 box27686_30_gram628_run32_eq (box27686_30_gram628_run64_eq))

def box27686_30_gram628 : Tree 12 := .close 80 0xb1a8ba98b19898b696a586a5a965a693a653956296526352321086b996b8529692a39673a27352732173765363528621321086b9529661a592a39673a273827352732173a6537653635276326371321096a3b1938573527381732173a65363527632321087939873957352732173635296a16371537197313270a9409740914061a5a67587a375a390a3a983987392735273a073a65363527632a37170313270
private theorem box27686_30_gram628_checked : box27686_30_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram626_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram628_run (by decide +kernel)

def box27686_30_gram626 : Tree 12 := .split 31 0x635295719731a940984097409140632080a3a98352739043605280918471a041973150314031327087a384935273a073914375a1a471a371537143717031 3 7 (-30406480078686) box27686_30_gram627 box27686_30_gram628
private theorem box27686_30_gram626_checked : box27686_30_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram622_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram626_run box27686_30_gram626_left_eq box27686_30_gram626_right_eq box27686_30_gram627_checked box27686_30_gram628_checked

def box27686_30_gram622 : Tree 12 := .split 1 0x75a1 1 7 (-92607445989292) box27686_30_gram623 box27686_30_gram626
private theorem box27686_30_gram622_checked : box27686_30_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram621_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram622_run box27686_30_gram622_left_eq box27686_30_gram622_right_eq box27686_30_gram623_checked box27686_30_gram626_checked

private def box27686_30_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram621_right.bind (run row27686Orientation.signs 4 0x849387a375a1a371))).map Grid.toRows)
private def box27686_30_gram629_run0 : Option (Grid 12) := box27686_30_gram629_run0Rows.map Grid.ofRows
private theorem box27686_30_gram629_run0_eq : (box27686_30_gram621_right.bind (run row27686Orientation.signs 4 0x849387a375a1a371)) = box27686_30_gram629_run0 := by decide +kernel

private theorem box27686_30_gram629_run : box27686_30_gram621_right.bind (run row27686Orientation.signs 4 0x849387a375a1a371) = box27686_30_gram629_run0 :=
  box27686_30_gram629_run0_eq

private def box27686_30_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram629_run0 0 0 1 7 (-92607445989292) false).map Grid.toRows)
private def box27686_30_gram629_left : Option (Grid 12) := box27686_30_gram629_leftRows.map Grid.ofRows
private theorem box27686_30_gram629_left_eq : splitChild? row27686Orientation.signs box27686_30_gram629_run0 0 0 1 7 (-92607445989292) false = box27686_30_gram629_left := by decide +kernel

private def box27686_30_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram629_run0 0 0 1 7 (-92607445989292) true).map Grid.toRows)
private def box27686_30_gram629_right : Option (Grid 12) := box27686_30_gram629_rightRows.map Grid.ofRows
private theorem box27686_30_gram629_right_eq : splitChild? row27686Orientation.signs box27686_30_gram629_run0 0 0 1 7 (-92607445989292) true = box27686_30_gram629_right := by decide +kernel

private def box27686_30_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram629_left.bind (run row27686Orientation.signs 25 0x973191406320b7945273904360529871a04197315031403132709740914087a35273904375a1a471a3715371437197417031))).map Grid.toRows)
private def box27686_30_gram630_run0 : Option (Grid 12) := box27686_30_gram630_run0Rows.map Grid.ofRows
private theorem box27686_30_gram630_run0_eq : (box27686_30_gram629_left.bind (run row27686Orientation.signs 25 0x973191406320b7945273904360529871a04197315031403132709740914087a35273904375a1a471a3715371437197417031)) = box27686_30_gram630_run0 := by decide +kernel

private theorem box27686_30_gram630_run : box27686_30_gram629_left.bind (run row27686Orientation.signs 25 0x973191406320b7945273904360529871a04197315031403132709740914087a35273904375a1a471a3715371437197417031) = box27686_30_gram630_run0 :=
  box27686_30_gram630_run0_eq

private def box27686_30_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram630_run0 0 0 3 7 (-30406480078686) false).map Grid.toRows)
private def box27686_30_gram630_left : Option (Grid 12) := box27686_30_gram630_leftRows.map Grid.ofRows
private theorem box27686_30_gram630_left_eq : splitChild? row27686Orientation.signs box27686_30_gram630_run0 0 0 3 7 (-30406480078686) false = box27686_30_gram630_left := by decide +kernel

private def box27686_30_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram630_run0 0 0 3 7 (-30406480078686) true).map Grid.toRows)
private def box27686_30_gram630_right : Option (Grid 12) := box27686_30_gram630_rightRows.map Grid.ofRows
private theorem box27686_30_gram630_right_eq : splitChild? row27686Orientation.signs box27686_30_gram630_run0 0 0 3 7 (-30406480078686) true = box27686_30_gram630_right := by decide +kernel

private def box27686_30_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram630_left.bind (run row27686Orientation.signs 32 0x926592739753965295b6529692a39673b573957396216321a94097409610b39861a592a3b7839873a2739273527391732173a653765363526052763263715371973140313270a9409740914087a375a38793a07390436352a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram631_run0 : Option (Grid 12) := box27686_30_gram631_run0Rows.map Grid.ofRows
private theorem box27686_30_gram631_run0_eq : (box27686_30_gram630_left.bind (run row27686Orientation.signs 32 0x926592739753965295b6529692a39673b573957396216321a94097409610b39861a592a3b7839873a2739273527391732173a653765363526052763263715371973140313270a9409740914087a375a38793a07390436352a3715371437170313270)) = box27686_30_gram631_run0 := by decide +kernel

private def box27686_30_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram631_run0.bind (run row27686Orientation.signs 17 0x926592739753965295b6529692a39673b573957396216321a94097409610b39861a5))).map Grid.toRows)
private def box27686_30_gram631_run32 : Option (Grid 12) := box27686_30_gram631_run32Rows.map Grid.ofRows
private theorem box27686_30_gram631_run32_eq : (box27686_30_gram631_run0.bind (run row27686Orientation.signs 17 0x926592739753965295b6529692a39673b573957396216321a94097409610b39861a5)) = box27686_30_gram631_run32 := by decide +kernel

private theorem box27686_30_gram631_run : box27686_30_gram630_left.bind (run row27686Orientation.signs 49 0x926592739753965295b6529692a39673b573957396216321a94097409610b39861a592a3b7839873a2739273527391732173a653765363526052763263715371973140313270a9409740914087a375a38793a07390436352a3715371437170313270) = box27686_30_gram631_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x926592739753965295b6529692a39673b573957396216321a94097409610b39861a592a3b7839873a2739273527391732173a653765363526052763263715371973140313270a9409740914087a375a38793a07390436352a3715371437170313270 box27686_30_gram631_run0_eq (box27686_30_gram631_run32_eq)

def box27686_30_gram631 : Tree 12 := .close 49 0x926592739753965295b6529692a39673b573957396216321a94097409610b39861a592a3b7839873a2739273527391732173a653765363526052763263715371973140313270a9409740914087a375a38793a07390436352a3715371437170313270
private theorem box27686_30_gram631_checked : box27686_30_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram630_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram631_run (by decide +kernel)

private def box27686_30_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram630_right.bind (run row27686Orientation.signs 32 0x3120329792659753965295b652969673b573765363527632962163219610b39861a592a3b78398739573a2739273527391732173a6536072635260523270a9409740b39887a3879398735273a07376536352a371637170313270))).map Grid.toRows)
private def box27686_30_gram632_run0 : Option (Grid 12) := box27686_30_gram632_run0Rows.map Grid.ofRows
private theorem box27686_30_gram632_run0_eq : (box27686_30_gram630_right.bind (run row27686Orientation.signs 32 0x3120329792659753965295b652969673b573765363527632962163219610b39861a592a3b78398739573a2739273527391732173a6536072635260523270a9409740b39887a3879398735273a07376536352a371637170313270)) = box27686_30_gram632_run0 := by decide +kernel

private def box27686_30_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram632_run0.bind (run row27686Orientation.signs 13 0x3120329792659753965295b652969673b5737653635276329621))).map Grid.toRows)
private def box27686_30_gram632_run32 : Option (Grid 12) := box27686_30_gram632_run32Rows.map Grid.ofRows
private theorem box27686_30_gram632_run32_eq : (box27686_30_gram632_run0.bind (run row27686Orientation.signs 13 0x3120329792659753965295b652969673b5737653635276329621)) = box27686_30_gram632_run32 := by decide +kernel

private theorem box27686_30_gram632_run : box27686_30_gram630_right.bind (run row27686Orientation.signs 45 0x3120329792659753965295b652969673b573765363527632962163219610b39861a592a3b78398739573a2739273527391732173a6536072635260523270a9409740b39887a3879398735273a07376536352a371637170313270) = box27686_30_gram632_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x3120329792659753965295b652969673b573765363527632962163219610b39861a592a3b78398739573a2739273527391732173a6536072635260523270a9409740b39887a3879398735273a07376536352a371637170313270 box27686_30_gram632_run0_eq (box27686_30_gram632_run32_eq)

def box27686_30_gram632 : Tree 12 := .close 45 0x3120329792659753965295b652969673b573765363527632962163219610b39861a592a3b78398739573a2739273527391732173a6536072635260523270a9409740b39887a3879398735273a07376536352a371637170313270
private theorem box27686_30_gram632_checked : box27686_30_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram630_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram632_run (by decide +kernel)

def box27686_30_gram630 : Tree 12 := .split 25 0x973191406320b7945273904360529871a04197315031403132709740914087a35273904375a1a471a3715371437197417031 3 7 (-30406480078686) box27686_30_gram631 box27686_30_gram632
private theorem box27686_30_gram630_checked : box27686_30_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram629_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram630_run box27686_30_gram630_left_eq box27686_30_gram630_right_eq box27686_30_gram631_checked box27686_30_gram632_checked

private def box27686_30_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram629_right.bind (run row27686Orientation.signs 32 0xa67576329571961061a5a65363526052a940974063209273527360529741a0415031403132709840a9835273a07380739143904387a175a1a4718471537143717031))).map Grid.toRows)
private def box27686_30_gram633_run0 : Option (Grid 12) := box27686_30_gram633_run0Rows.map Grid.ofRows
private theorem box27686_30_gram633_run0_eq : (box27686_30_gram629_right.bind (run row27686Orientation.signs 32 0xa67576329571961061a5a65363526052a940974063209273527360529741a0415031403132709840a9835273a07380739143904387a175a1a4718471537143717031)) = box27686_30_gram633_run0 := by decide +kernel

private def box27686_30_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram633_run0.bind (run row27686Orientation.signs 1 0xa675))).map Grid.toRows)
private def box27686_30_gram633_run32 : Option (Grid 12) := box27686_30_gram633_run32Rows.map Grid.ofRows
private theorem box27686_30_gram633_run32_eq : (box27686_30_gram633_run0.bind (run row27686Orientation.signs 1 0xa675)) = box27686_30_gram633_run32 := by decide +kernel

private theorem box27686_30_gram633_run : box27686_30_gram629_right.bind (run row27686Orientation.signs 33 0xa67576329571961061a5a65363526052a940974063209273527360529741a0415031403132709840a9835273a07380739143904387a175a1a4718471537143717031) = box27686_30_gram633_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa67576329571961061a5a65363526052a940974063209273527360529741a0415031403132709840a9835273a07380739143904387a175a1a4718471537143717031 box27686_30_gram633_run0_eq (box27686_30_gram633_run32_eq)

private def box27686_30_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram633_run32 0 0 3 7 (-30406480078686) false).map Grid.toRows)
private def box27686_30_gram633_left : Option (Grid 12) := box27686_30_gram633_leftRows.map Grid.ofRows
private theorem box27686_30_gram633_left_eq : splitChild? row27686Orientation.signs box27686_30_gram633_run32 0 0 3 7 (-30406480078686) false = box27686_30_gram633_left := by decide +kernel

private def box27686_30_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram633_run32 0 0 3 7 (-30406480078686) true).map Grid.toRows)
private def box27686_30_gram633_right : Option (Grid 12) := box27686_30_gram633_rightRows.map Grid.ofRows
private theorem box27686_30_gram633_right_eq : splitChild? row27686Orientation.signs box27686_30_gram633_run32 0 0 3 7 (-30406480078686) true = box27686_30_gram633_right := by decide +kernel

private def box27686_30_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram633_left.bind (run row27686Orientation.signs 26 0x9265925395629652529692a3967395735273765363527632973132a0a9409740914096a3a2735273a073a3716371537170313270))).map Grid.toRows)
private def box27686_30_gram634_run0 : Option (Grid 12) := box27686_30_gram634_run0Rows.map Grid.ofRows
private theorem box27686_30_gram634_run0_eq : (box27686_30_gram633_left.bind (run row27686Orientation.signs 26 0x9265925395629652529692a3967395735273765363527632973132a0a9409740914096a3a2735273a073a3716371537170313270)) = box27686_30_gram634_run0 := by decide +kernel

private theorem box27686_30_gram634_run : box27686_30_gram633_left.bind (run row27686Orientation.signs 26 0x9265925395629652529692a3967395735273765363527632973132a0a9409740914096a3a2735273a073a3716371537170313270) = box27686_30_gram634_run0 :=
  box27686_30_gram634_run0_eq

def box27686_30_gram634 : Tree 12 := .close 26 0x9265925395629652529692a3967395735273765363527632973132a0a9409740914096a3a2735273a073a3716371537170313270
private theorem box27686_30_gram634_checked : box27686_30_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram633_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram634_run (by decide +kernel)

private def box27686_30_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram633_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a586a5a6938573a953a65395629652635287a1321086b9529692a3987396739573a273527381732173765363527632637197313270a9409740914087a396a390a35273a07363527632a371637170313270))).map Grid.toRows)
private def box27686_30_gram635_run0 : Option (Grid 12) := box27686_30_gram635_run0Rows.map Grid.ofRows
private theorem box27686_30_gram635_run0_eq : (box27686_30_gram633_right.bind (run row27686Orientation.signs 32 0x63a996b898b696a586a5a6938573a953a65395629652635287a1321086b9529692a3987396739573a273527381732173765363527632637197313270a9409740914087a396a390a35273a07363527632a371637170313270)) = box27686_30_gram635_run0 := by decide +kernel

private def box27686_30_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram635_run0.bind (run row27686Orientation.signs 12 0x63a996b898b696a586a5a6938573a953a653956296526352))).map Grid.toRows)
private def box27686_30_gram635_run32 : Option (Grid 12) := box27686_30_gram635_run32Rows.map Grid.ofRows
private theorem box27686_30_gram635_run32_eq : (box27686_30_gram635_run0.bind (run row27686Orientation.signs 12 0x63a996b898b696a586a5a6938573a953a653956296526352)) = box27686_30_gram635_run32 := by decide +kernel

private theorem box27686_30_gram635_run : box27686_30_gram633_right.bind (run row27686Orientation.signs 44 0x63a996b898b696a586a5a6938573a953a65395629652635287a1321086b9529692a3987396739573a273527381732173765363527632637197313270a9409740914087a396a390a35273a07363527632a371637170313270) = box27686_30_gram635_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63a996b898b696a586a5a6938573a953a65395629652635287a1321086b9529692a3987396739573a273527381732173765363527632637197313270a9409740914087a396a390a35273a07363527632a371637170313270 box27686_30_gram635_run0_eq (box27686_30_gram635_run32_eq)

def box27686_30_gram635 : Tree 12 := .close 44 0x63a996b898b696a586a5a6938573a953a65395629652635287a1321086b9529692a3987396739573a273527381732173765363527632637197313270a9409740914087a396a390a35273a07363527632a371637170313270
private theorem box27686_30_gram635_checked : box27686_30_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram633_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram635_run (by decide +kernel)

def box27686_30_gram633 : Tree 12 := .split 33 0xa67576329571961061a5a65363526052a940974063209273527360529741a0415031403132709840a9835273a07380739143904387a175a1a4718471537143717031 3 7 (-30406480078686) box27686_30_gram634 box27686_30_gram635
private theorem box27686_30_gram633_checked : box27686_30_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram629_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram633_run box27686_30_gram633_left_eq box27686_30_gram633_right_eq box27686_30_gram634_checked box27686_30_gram635_checked

def box27686_30_gram629 : Tree 12 := .split 4 0x849387a375a1a371 1 7 (-92607445989292) box27686_30_gram630 box27686_30_gram633
private theorem box27686_30_gram629_checked : box27686_30_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram621_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram629_run box27686_30_gram629_left_eq box27686_30_gram629_right_eq box27686_30_gram630_checked box27686_30_gram633_checked

def box27686_30_gram621 : Tree 12 := .split 2 0x32707031 1 10 (129496903496070) box27686_30_gram622 box27686_30_gram629
private theorem box27686_30_gram621_checked : box27686_30_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram619_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram621_run box27686_30_gram621_left_eq box27686_30_gram621_right_eq box27686_30_gram622_checked box27686_30_gram629_checked

def box27686_30_gram619 : Tree 12 := .split 5 0x98314031914343717341 3 7 (-35695119866414) box27686_30_gram620 box27686_30_gram621
theorem box27686_30_gram619_checked : box27686_30_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram605_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram619_run box27686_30_gram619_left_eq box27686_30_gram619_right_eq box27686_30_gram620_checked box27686_30_gram621_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
