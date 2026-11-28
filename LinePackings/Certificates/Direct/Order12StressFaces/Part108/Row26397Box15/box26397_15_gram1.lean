module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.Bounds

/-! # Gram checks for row 26397 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26397_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram0_left.bind (run row26397Orientation.signs 2 0x75a9a784))).map Grid.toRows)
private def box26397_15_gram1_run0 : Option (Grid 12) := box26397_15_gram1_run0Rows.map Grid.ofRows
private theorem box26397_15_gram1_run0_eq : (box26397_15_gram0_left.bind (run row26397Orientation.signs 2 0x75a9a784)) = box26397_15_gram1_run0 := by decide +kernel

private theorem box26397_15_gram1_run : box26397_15_gram0_left.bind (run row26397Orientation.signs 2 0x75a9a784) = box26397_15_gram1_run0 :=
  box26397_15_gram1_run0_eq

private def box26397_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram1_run0 0 0 2 4 (-104913141760135) false).map Grid.toRows)
private def box26397_15_gram1_left : Option (Grid 12) := box26397_15_gram1_leftRows.map Grid.ofRows
private theorem box26397_15_gram1_left_eq : splitChild? row26397Orientation.signs box26397_15_gram1_run0 0 0 2 4 (-104913141760135) false = box26397_15_gram1_left := by decide +kernel

private def box26397_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram1_run0 0 0 2 4 (-104913141760135) true).map Grid.toRows)
private def box26397_15_gram1_right : Option (Grid 12) := box26397_15_gram1_rightRows.map Grid.ofRows
private theorem box26397_15_gram1_right_eq : splitChild? row26397Orientation.signs box26397_15_gram1_run0 0 0 2 4 (-104913141760135) true = box26397_15_gram1_right := by decide +kernel

private def box26397_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram1_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_15_gram2_run0 : Option (Grid 12) := box26397_15_gram2_run0Rows.map Grid.ofRows
private theorem box26397_15_gram2_run0_eq : (box26397_15_gram1_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_15_gram2_run0 := by decide +kernel

private theorem box26397_15_gram2_run : box26397_15_gram1_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_15_gram2_run0 :=
  box26397_15_gram2_run0_eq

private def box26397_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram2_run0 0 0 4 7 (-162081816297237) false).map Grid.toRows)
private def box26397_15_gram2_left : Option (Grid 12) := box26397_15_gram2_leftRows.map Grid.ofRows
private theorem box26397_15_gram2_left_eq : splitChild? row26397Orientation.signs box26397_15_gram2_run0 0 0 4 7 (-162081816297237) false = box26397_15_gram2_left := by decide +kernel

private def box26397_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram2_run0 0 0 4 7 (-162081816297237) true).map Grid.toRows)
private def box26397_15_gram2_right : Option (Grid 12) := box26397_15_gram2_rightRows.map Grid.ofRows
private theorem box26397_15_gram2_right_eq : splitChild? row26397Orientation.signs box26397_15_gram2_run0 0 0 4 7 (-162081816297237) true = box26397_15_gram2_right := by decide +kernel

private def box26397_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram2_left.bind (run row26397Orientation.signs 1 0x7043))).map Grid.toRows)
private def box26397_15_gram3_run0 : Option (Grid 12) := box26397_15_gram3_run0Rows.map Grid.ofRows
private theorem box26397_15_gram3_run0_eq : (box26397_15_gram2_left.bind (run row26397Orientation.signs 1 0x7043)) = box26397_15_gram3_run0 := by decide +kernel

private theorem box26397_15_gram3_run : box26397_15_gram2_left.bind (run row26397Orientation.signs 1 0x7043) = box26397_15_gram3_run0 :=
  box26397_15_gram3_run0_eq

def box26397_15_gram3 : Tree 12 := .close 1 0x7043
private theorem box26397_15_gram3_checked : box26397_15_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram3_run (by decide +kernel)

private theorem box26397_15_gram4_run : box26397_15_gram2_right.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram2_right :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram2_right

private def box26397_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram2_right 0 0 2 4 (-135111597104455) false).map Grid.toRows)
private def box26397_15_gram4_left : Option (Grid 12) := box26397_15_gram4_leftRows.map Grid.ofRows
private theorem box26397_15_gram4_left_eq : splitChild? row26397Orientation.signs box26397_15_gram2_right 0 0 2 4 (-135111597104455) false = box26397_15_gram4_left := by decide +kernel

private def box26397_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram2_right 0 0 2 4 (-135111597104455) true).map Grid.toRows)
private def box26397_15_gram4_right : Option (Grid 12) := box26397_15_gram4_rightRows.map Grid.ofRows
private theorem box26397_15_gram4_right_eq : splitChild? row26397Orientation.signs box26397_15_gram2_right 0 0 2 4 (-135111597104455) true = box26397_15_gram4_right := by decide +kernel

private def box26397_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_15_gram5_run0 : Option (Grid 12) := box26397_15_gram5_run0Rows.map Grid.ofRows
private theorem box26397_15_gram5_run0_eq : (box26397_15_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_15_gram5_run0 := by decide +kernel

private theorem box26397_15_gram5_run : box26397_15_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_15_gram5_run0 :=
  box26397_15_gram5_run0_eq

def box26397_15_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_15_gram5_checked : box26397_15_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram5_run (by decide +kernel)

private def box26397_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram4_right.bind (run row26397Orientation.signs 5 0x63947184967484727642))).map Grid.toRows)
private def box26397_15_gram6_run0 : Option (Grid 12) := box26397_15_gram6_run0Rows.map Grid.ofRows
private theorem box26397_15_gram6_run0_eq : (box26397_15_gram4_right.bind (run row26397Orientation.signs 5 0x63947184967484727642)) = box26397_15_gram6_run0 := by decide +kernel

private theorem box26397_15_gram6_run : box26397_15_gram4_right.bind (run row26397Orientation.signs 5 0x63947184967484727642) = box26397_15_gram6_run0 :=
  box26397_15_gram6_run0_eq

private def box26397_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram6_run0 0 0 4 7 (-140934715549379) false).map Grid.toRows)
private def box26397_15_gram6_left : Option (Grid 12) := box26397_15_gram6_leftRows.map Grid.ofRows
private theorem box26397_15_gram6_left_eq : splitChild? row26397Orientation.signs box26397_15_gram6_run0 0 0 4 7 (-140934715549379) false = box26397_15_gram6_left := by decide +kernel

private def box26397_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram6_run0 0 0 4 7 (-140934715549379) true).map Grid.toRows)
private def box26397_15_gram6_right : Option (Grid 12) := box26397_15_gram6_rightRows.map Grid.ofRows
private theorem box26397_15_gram6_right_eq : splitChild? row26397Orientation.signs box26397_15_gram6_run0 0 0 4 7 (-140934715549379) true = box26397_15_gram6_right := by decide +kernel

private def box26397_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram6_left.bind (run row26397Orientation.signs 32 0x42b6b27171b8b7a8b4a8a497b1a58475a7937593ba738573a1437132b37173a9b7a854b7a49771947584736475a3a793ba739132713284716340b487b38763943294a7849674927473647642))).map Grid.toRows)
private def box26397_15_gram7_run0 : Option (Grid 12) := box26397_15_gram7_run0Rows.map Grid.ofRows
private theorem box26397_15_gram7_run0_eq : (box26397_15_gram6_left.bind (run row26397Orientation.signs 32 0x42b6b27171b8b7a8b4a8a497b1a58475a7937593ba738573a1437132b37173a9b7a854b7a49771947584736475a3a793ba739132713284716340b487b38763943294a7849674927473647642)) = box26397_15_gram7_run0 := by decide +kernel

private def box26397_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram7_run0.bind (run row26397Orientation.signs 6 0x42b6b27171b8b7a8b4a8a497))).map Grid.toRows)
private def box26397_15_gram7_run32 : Option (Grid 12) := box26397_15_gram7_run32Rows.map Grid.ofRows
private theorem box26397_15_gram7_run32_eq : (box26397_15_gram7_run0.bind (run row26397Orientation.signs 6 0x42b6b27171b8b7a8b4a8a497)) = box26397_15_gram7_run32 := by decide +kernel

private theorem box26397_15_gram7_run : box26397_15_gram6_left.bind (run row26397Orientation.signs 38 0x42b6b27171b8b7a8b4a8a497b1a58475a7937593ba738573a1437132b37173a9b7a854b7a49771947584736475a3a793ba739132713284716340b487b38763943294a7849674927473647642) = box26397_15_gram7_run32 :=
  run_from_eq row26397Orientation.signs 32 6 0x42b6b27171b8b7a8b4a8a497b1a58475a7937593ba738573a1437132b37173a9b7a854b7a49771947584736475a3a793ba739132713284716340b487b38763943294a7849674927473647642 box26397_15_gram7_run0_eq (box26397_15_gram7_run32_eq)

def box26397_15_gram7 : Tree 12 := .close 38 0x42b6b27171b8b7a8b4a8a497b1a58475a7937593ba738573a1437132b37173a9b7a854b7a49771947584736475a3a793ba739132713284716340b487b38763943294a7849674927473647642
private theorem box26397_15_gram7_checked : box26397_15_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram7_run (by decide +kernel)

private def box26397_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram6_right.bind (run row26397Orientation.signs 13 0x914071947094b96490429132b471634063946094967492747364))).map Grid.toRows)
private def box26397_15_gram8_run0 : Option (Grid 12) := box26397_15_gram8_run0Rows.map Grid.ofRows
private theorem box26397_15_gram8_run0_eq : (box26397_15_gram6_right.bind (run row26397Orientation.signs 13 0x914071947094b96490429132b471634063946094967492747364)) = box26397_15_gram8_run0 := by decide +kernel

private theorem box26397_15_gram8_run : box26397_15_gram6_right.bind (run row26397Orientation.signs 13 0x914071947094b96490429132b471634063946094967492747364) = box26397_15_gram8_run0 :=
  box26397_15_gram8_run0_eq

private def box26397_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram8_run0 0 0 2 4 (-120012369432295) false).map Grid.toRows)
private def box26397_15_gram8_left : Option (Grid 12) := box26397_15_gram8_leftRows.map Grid.ofRows
private theorem box26397_15_gram8_left_eq : splitChild? row26397Orientation.signs box26397_15_gram8_run0 0 0 2 4 (-120012369432295) false = box26397_15_gram8_left := by decide +kernel

private def box26397_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram8_run0 0 0 2 4 (-120012369432295) true).map Grid.toRows)
private def box26397_15_gram8_right : Option (Grid 12) := box26397_15_gram8_rightRows.map Grid.ofRows
private theorem box26397_15_gram8_right_eq : splitChild? row26397Orientation.signs box26397_15_gram8_run0 0 0 2 4 (-120012369432295) true = box26397_15_gram8_right := by decide +kernel

private def box26397_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram8_left.bind (run row26397Orientation.signs 32 0x74a9a7b8a4b8b7a884b7ba97b976b476b9a5b781b471b96096409540b7a8a793b083ba7380736072904271325491b781b051b321732191407140b387329421947094967492747364509376429042704260427132924032402140))).map Grid.toRows)
private def box26397_15_gram9_run0 : Option (Grid 12) := box26397_15_gram9_run0Rows.map Grid.ofRows
private theorem box26397_15_gram9_run0_eq : (box26397_15_gram8_left.bind (run row26397Orientation.signs 32 0x74a9a7b8a4b8b7a884b7ba97b976b476b9a5b781b471b96096409540b7a8a793b083ba7380736072904271325491b781b051b321732191407140b387329421947094967492747364509376429042704260427132924032402140)) = box26397_15_gram9_run0 := by decide +kernel

private def box26397_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram9_run0.bind (run row26397Orientation.signs 13 0x74a9a7b8a4b8b7a884b7ba97b976b476b9a5b781b471b9609640))).map Grid.toRows)
private def box26397_15_gram9_run32 : Option (Grid 12) := box26397_15_gram9_run32Rows.map Grid.ofRows
private theorem box26397_15_gram9_run32_eq : (box26397_15_gram9_run0.bind (run row26397Orientation.signs 13 0x74a9a7b8a4b8b7a884b7ba97b976b476b9a5b781b471b9609640)) = box26397_15_gram9_run32 := by decide +kernel

private theorem box26397_15_gram9_run : box26397_15_gram8_left.bind (run row26397Orientation.signs 45 0x74a9a7b8a4b8b7a884b7ba97b976b476b9a5b781b471b96096409540b7a8a793b083ba7380736072904271325491b781b051b321732191407140b387329421947094967492747364509376429042704260427132924032402140) = box26397_15_gram9_run32 :=
  run_from_eq row26397Orientation.signs 32 13 0x74a9a7b8a4b8b7a884b7ba97b976b476b9a5b781b471b96096409540b7a8a793b083ba7380736072904271325491b781b051b321732191407140b387329421947094967492747364509376429042704260427132924032402140 box26397_15_gram9_run0_eq (box26397_15_gram9_run32_eq)

def box26397_15_gram9 : Tree 12 := .close 45 0x74a9a7b8a4b8b7a884b7ba97b976b476b9a5b781b471b96096409540b7a8a793b083ba7380736072904271325491b781b051b321732191407140b387329421947094967492747364509376429042704260427132924032402140
private theorem box26397_15_gram9_checked : box26397_15_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram9_run (by decide +kernel)

private def box26397_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram8_right.bind (run row26397Orientation.signs 32 0xb7a8ba97a793b960a3b8b387b083b371b7a8ba97b387b187b960b7a8ba97b083b7a8ba97b387b9a5b7a8ba97b9a5a793807395327132b96073645293b0838073ba539042b0619640634061403210b3872194967492747364607276427042))).map Grid.toRows)
private def box26397_15_gram10_run0 : Option (Grid 12) := box26397_15_gram10_run0Rows.map Grid.ofRows
private theorem box26397_15_gram10_run0_eq : (box26397_15_gram8_right.bind (run row26397Orientation.signs 32 0xb7a8ba97a793b960a3b8b387b083b371b7a8ba97b387b187b960b7a8ba97b083b7a8ba97b387b9a5b7a8ba97b9a5a793807395327132b96073645293b0838073ba539042b0619640634061403210b3872194967492747364607276427042)) = box26397_15_gram10_run0 := by decide +kernel

private def box26397_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram10_run0.bind (run row26397Orientation.signs 15 0xb7a8ba97a793b960a3b8b387b083b371b7a8ba97b387b187b960b7a8ba97))).map Grid.toRows)
private def box26397_15_gram10_run32 : Option (Grid 12) := box26397_15_gram10_run32Rows.map Grid.ofRows
private theorem box26397_15_gram10_run32_eq : (box26397_15_gram10_run0.bind (run row26397Orientation.signs 15 0xb7a8ba97a793b960a3b8b387b083b371b7a8ba97b387b187b960b7a8ba97)) = box26397_15_gram10_run32 := by decide +kernel

private theorem box26397_15_gram10_run : box26397_15_gram8_right.bind (run row26397Orientation.signs 47 0xb7a8ba97a793b960a3b8b387b083b371b7a8ba97b387b187b960b7a8ba97b083b7a8ba97b387b9a5b7a8ba97b9a5a793807395327132b96073645293b0838073ba539042b0619640634061403210b3872194967492747364607276427042) = box26397_15_gram10_run32 :=
  run_from_eq row26397Orientation.signs 32 15 0xb7a8ba97a793b960a3b8b387b083b371b7a8ba97b387b187b960b7a8ba97b083b7a8ba97b387b9a5b7a8ba97b9a5a793807395327132b96073645293b0838073ba539042b0619640634061403210b3872194967492747364607276427042 box26397_15_gram10_run0_eq (box26397_15_gram10_run32_eq)

private def box26397_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram10_run32 0 0 4 7 (-130361165175450) false).map Grid.toRows)
private def box26397_15_gram10_left : Option (Grid 12) := box26397_15_gram10_leftRows.map Grid.ofRows
private theorem box26397_15_gram10_left_eq : splitChild? row26397Orientation.signs box26397_15_gram10_run32 0 0 4 7 (-130361165175450) false = box26397_15_gram10_left := by decide +kernel

private def box26397_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram10_run32 0 0 4 7 (-130361165175450) true).map Grid.toRows)
private def box26397_15_gram10_right : Option (Grid 12) := box26397_15_gram10_rightRows.map Grid.ofRows
private theorem box26397_15_gram10_right_eq : splitChild? row26397Orientation.signs box26397_15_gram10_run32 0 0 4 7 (-130361165175450) true = box26397_15_gram10_right := by decide +kernel

private def box26397_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram10_left.bind (run row26397Orientation.signs 6 0x74a9a4b884b7b487b476b471))).map Grid.toRows)
private def box26397_15_gram11_run0 : Option (Grid 12) := box26397_15_gram11_run0Rows.map Grid.ofRows
private theorem box26397_15_gram11_run0_eq : (box26397_15_gram10_left.bind (run row26397Orientation.signs 6 0x74a9a4b884b7b487b476b471)) = box26397_15_gram11_run0 := by decide +kernel

private theorem box26397_15_gram11_run : box26397_15_gram10_left.bind (run row26397Orientation.signs 6 0x74a9a4b884b7b487b476b471) = box26397_15_gram11_run0 :=
  box26397_15_gram11_run0_eq

def box26397_15_gram11 : Tree 12 := .close 6 0x74a9a4b884b7b487b476b471
private theorem box26397_15_gram11_checked : box26397_15_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram11_run (by decide +kernel)

private def box26397_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram10_right.bind (run row26397Orientation.signs 7 0x74a9a4b884b7b487b4767642b471))).map Grid.toRows)
private def box26397_15_gram12_run0 : Option (Grid 12) := box26397_15_gram12_run0Rows.map Grid.ofRows
private theorem box26397_15_gram12_run0_eq : (box26397_15_gram10_right.bind (run row26397Orientation.signs 7 0x74a9a4b884b7b487b4767642b471)) = box26397_15_gram12_run0 := by decide +kernel

private theorem box26397_15_gram12_run : box26397_15_gram10_right.bind (run row26397Orientation.signs 7 0x74a9a4b884b7b487b4767642b471) = box26397_15_gram12_run0 :=
  box26397_15_gram12_run0_eq

def box26397_15_gram12 : Tree 12 := .close 7 0x74a9a4b884b7b487b4767642b471
private theorem box26397_15_gram12_checked : box26397_15_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram12_run (by decide +kernel)

def box26397_15_gram10 : Tree 12 := .split 47 0xb7a8ba97a793b960a3b8b387b083b371b7a8ba97b387b187b960b7a8ba97b083b7a8ba97b387b9a5b7a8ba97b9a5a793807395327132b96073645293b0838073ba539042b0619640634061403210b3872194967492747364607276427042 4 7 (-130361165175450) box26397_15_gram11 box26397_15_gram12
private theorem box26397_15_gram10_checked : box26397_15_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram10_run box26397_15_gram10_left_eq box26397_15_gram10_right_eq box26397_15_gram11_checked box26397_15_gram12_checked

def box26397_15_gram8 : Tree 12 := .split 13 0x914071947094b96490429132b471634063946094967492747364 2 4 (-120012369432295) box26397_15_gram9 box26397_15_gram10
private theorem box26397_15_gram8_checked : box26397_15_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram8_run box26397_15_gram8_left_eq box26397_15_gram8_right_eq box26397_15_gram9_checked box26397_15_gram10_checked

def box26397_15_gram6 : Tree 12 := .split 5 0x63947184967484727642 4 7 (-140934715549379) box26397_15_gram7 box26397_15_gram8
private theorem box26397_15_gram6_checked : box26397_15_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram6_run box26397_15_gram6_left_eq box26397_15_gram6_right_eq box26397_15_gram7_checked box26397_15_gram8_checked

def box26397_15_gram4 : Tree 12 := .split 0 0x0 2 4 (-135111597104455) box26397_15_gram5 box26397_15_gram6
private theorem box26397_15_gram4_checked : box26397_15_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram4_run box26397_15_gram4_left_eq box26397_15_gram4_right_eq box26397_15_gram5_checked box26397_15_gram6_checked

def box26397_15_gram2 : Tree 12 := .split 2 0x32402140 4 7 (-162081816297237) box26397_15_gram3 box26397_15_gram4
private theorem box26397_15_gram2_checked : box26397_15_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram2_run box26397_15_gram2_left_eq box26397_15_gram2_right_eq box26397_15_gram3_checked box26397_15_gram4_checked

private theorem box26397_15_gram13_run : box26397_15_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram1_right

private def box26397_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram1_right 0 0 4 7 (-162081816297237) false).map Grid.toRows)
private def box26397_15_gram13_left : Option (Grid 12) := box26397_15_gram13_leftRows.map Grid.ofRows
private theorem box26397_15_gram13_left_eq : splitChild? row26397Orientation.signs box26397_15_gram1_right 0 0 4 7 (-162081816297237) false = box26397_15_gram13_left := by decide +kernel

private def box26397_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram1_right 0 0 4 7 (-162081816297237) true).map Grid.toRows)
private def box26397_15_gram13_right : Option (Grid 12) := box26397_15_gram13_rightRows.map Grid.ofRows
private theorem box26397_15_gram13_right_eq : splitChild? row26397Orientation.signs box26397_15_gram1_right 0 0 4 7 (-162081816297237) true = box26397_15_gram13_right := by decide +kernel

private def box26397_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram13_left.bind (run row26397Orientation.signs 1 0x7043))).map Grid.toRows)
private def box26397_15_gram14_run0 : Option (Grid 12) := box26397_15_gram14_run0Rows.map Grid.ofRows
private theorem box26397_15_gram14_run0_eq : (box26397_15_gram13_left.bind (run row26397Orientation.signs 1 0x7043)) = box26397_15_gram14_run0 := by decide +kernel

private theorem box26397_15_gram14_run : box26397_15_gram13_left.bind (run row26397Orientation.signs 1 0x7043) = box26397_15_gram14_run0 :=
  box26397_15_gram14_run0_eq

def box26397_15_gram14 : Tree 12 := .close 1 0x7043
private theorem box26397_15_gram14_checked : box26397_15_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram14_run (by decide +kernel)

private theorem box26397_15_gram15_run : box26397_15_gram13_right.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram13_right :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram13_right

private def box26397_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram13_right 0 0 2 4 (-67394756856869) false).map Grid.toRows)
private def box26397_15_gram15_left : Option (Grid 12) := box26397_15_gram15_leftRows.map Grid.ofRows
private theorem box26397_15_gram15_left_eq : splitChild? row26397Orientation.signs box26397_15_gram13_right 0 0 2 4 (-67394756856869) false = box26397_15_gram15_left := by decide +kernel

private def box26397_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram13_right 0 0 2 4 (-67394756856869) true).map Grid.toRows)
private def box26397_15_gram15_right : Option (Grid 12) := box26397_15_gram15_rightRows.map Grid.ofRows
private theorem box26397_15_gram15_right_eq : splitChild? row26397Orientation.signs box26397_15_gram13_right 0 0 2 4 (-67394756856869) true = box26397_15_gram15_right := by decide +kernel

private theorem box26397_15_gram16_run : box26397_15_gram15_left.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram15_left :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram15_left

private def box26397_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram15_left 0 0 4 7 (-140934715549379) false).map Grid.toRows)
private def box26397_15_gram16_left : Option (Grid 12) := box26397_15_gram16_leftRows.map Grid.ofRows
private theorem box26397_15_gram16_left_eq : splitChild? row26397Orientation.signs box26397_15_gram15_left 0 0 4 7 (-140934715549379) false = box26397_15_gram16_left := by decide +kernel

private def box26397_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram15_left 0 0 4 7 (-140934715549379) true).map Grid.toRows)
private def box26397_15_gram16_right : Option (Grid 12) := box26397_15_gram16_rightRows.map Grid.ofRows
private theorem box26397_15_gram16_right_eq : splitChild? row26397Orientation.signs box26397_15_gram15_left 0 0 4 7 (-140934715549379) true = box26397_15_gram16_right := by decide +kernel

private def box26397_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram16_left.bind (run row26397Orientation.signs 23 0x74a9a4b884b7b487b47171b8b7a8ba73a793b387718473646340607270427094847290426394a784967492747642))).map Grid.toRows)
private def box26397_15_gram17_run0 : Option (Grid 12) := box26397_15_gram17_run0Rows.map Grid.ofRows
private theorem box26397_15_gram17_run0_eq : (box26397_15_gram16_left.bind (run row26397Orientation.signs 23 0x74a9a4b884b7b487b47171b8b7a8ba73a793b387718473646340607270427094847290426394a784967492747642)) = box26397_15_gram17_run0 := by decide +kernel

private theorem box26397_15_gram17_run : box26397_15_gram16_left.bind (run row26397Orientation.signs 23 0x74a9a4b884b7b487b47171b8b7a8ba73a793b387718473646340607270427094847290426394a784967492747642) = box26397_15_gram17_run0 :=
  box26397_15_gram17_run0_eq

def box26397_15_gram17 : Tree 12 := .close 23 0x74a9a4b884b7b487b47171b8b7a8ba73a793b387718473646340607270427094847290426394a784967492747642
private theorem box26397_15_gram17_checked : box26397_15_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram17_run (by decide +kernel)

private def box26397_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram16_right.bind (run row26397Orientation.signs 7 0x7184847171949164967492747642))).map Grid.toRows)
private def box26397_15_gram18_run0 : Option (Grid 12) := box26397_15_gram18_run0Rows.map Grid.ofRows
private theorem box26397_15_gram18_run0_eq : (box26397_15_gram16_right.bind (run row26397Orientation.signs 7 0x7184847171949164967492747642)) = box26397_15_gram18_run0 := by decide +kernel

private theorem box26397_15_gram18_run : box26397_15_gram16_right.bind (run row26397Orientation.signs 7 0x7184847171949164967492747642) = box26397_15_gram18_run0 :=
  box26397_15_gram18_run0_eq

private def box26397_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram18_run0 0 0 2 4 (-86153949308502) false).map Grid.toRows)
private def box26397_15_gram18_left : Option (Grid 12) := box26397_15_gram18_leftRows.map Grid.ofRows
private theorem box26397_15_gram18_left_eq : splitChild? row26397Orientation.signs box26397_15_gram18_run0 0 0 2 4 (-86153949308502) false = box26397_15_gram18_left := by decide +kernel

private def box26397_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram18_run0 0 0 2 4 (-86153949308502) true).map Grid.toRows)
private def box26397_15_gram18_right : Option (Grid 12) := box26397_15_gram18_rightRows.map Grid.ofRows
private theorem box26397_15_gram18_right_eq : splitChild? row26397Orientation.signs box26397_15_gram18_run0 0 0 2 4 (-86153949308502) true = box26397_15_gram18_right := by decide +kernel

private def box26397_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram18_left.bind (run row26397Orientation.signs 32 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3a693a04395328432703265b150b16571b371b041a6b0b960321075a9a6b8a4b8a3b8b7a873a8b497a497b9a5b1a5a784b06495a382a352a3a793a293a043a042953275328432a13271328231b321b96021303210a4b8a3b8b7a8ba97b497a497b387a1b5b9a5a793a2935293b283b08382738073a253953284328231b321b960b46021303210b7a8ba97b387b9a57364a7935293b283b0838273b061b960634061402130ba978697b387b9a5b0847364a273ba53604295328432b261b06190418231b960b46063403240614021403210b3872194b0748074b96473646072904270429132b4713290a69763947194709496749274529376429042913232402140))).map Grid.toRows)
private def box26397_15_gram19_run0 : Option (Grid 12) := box26397_15_gram19_run0Rows.map Grid.ofRows
private theorem box26397_15_gram19_run0_eq : (box26397_15_gram18_left.bind (run row26397Orientation.signs 32 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3a693a04395328432703265b150b16571b371b041a6b0b960321075a9a6b8a4b8a3b8b7a873a8b497a497b9a5b1a5a784b06495a382a352a3a793a293a043a042953275328432a13271328231b321b96021303210a4b8a3b8b7a8ba97b497a497b387a1b5b9a5a793a2935293b283b08382738073a253953284328231b321b960b46021303210b7a8ba97b387b9a57364a7935293b283b0838273b061b960634061402130ba978697b387b9a5b0847364a273ba53604295328432b261b06190418231b960b46063403240614021403210b3872194b0748074b96473646072904270429132b4713290a69763947194709496749274529376429042913232402140)) = box26397_15_gram19_run0 := by decide +kernel

private def box26397_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram19_run0.bind (run row26397Orientation.signs 32 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3a693a04395328432703265b150b16571b371b041a6b0b960321075a9a6b8a4b8a3b8b7a873a8b497a497b9a5b1a5a784b06495a382a352a3a793a293a043a042953275328432a13271328231b321b96021303210a4b8a3b8b7a8ba97b497a497b387a1b5b9a5a793a2935293b283b08382738073a253953284328231b321b960b46021303210b7a8ba97b387b9a57364a7935293b283b0838273b061b960634061402130ba978697b387b9a5b0847364a273ba53604295328432b261b0619041))).map Grid.toRows)
private def box26397_15_gram19_run32 : Option (Grid 12) := box26397_15_gram19_run32Rows.map Grid.ofRows
private theorem box26397_15_gram19_run32_eq : (box26397_15_gram19_run0.bind (run row26397Orientation.signs 32 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3a693a04395328432703265b150b16571b371b041a6b0b960321075a9a6b8a4b8a3b8b7a873a8b497a497b9a5b1a5a784b06495a382a352a3a793a293a043a042953275328432a13271328231b321b96021303210a4b8a3b8b7a8ba97b497a497b387a1b5b9a5a793a2935293b283b08382738073a253953284328231b321b960b46021303210b7a8ba97b387b9a57364a7935293b283b0838273b061b960634061402130ba978697b387b9a5b0847364a273ba53604295328432b261b0619041)) = box26397_15_gram19_run32 := by decide +kernel

private def box26397_15_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram19_run32.bind (run row26397Orientation.signs 32 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3a693a04395328432703265b150b16571b371b041a6b0b960321075a9a6b8a4b8a3b8b7a873a8b497a497b9a5b1a5a784b06495a382a352a3a793a293a043a042953275328432a13271328231b321b96021303210a4b8a3b8b7a8ba97b497a497b387a1b5b9a5a793a2935293b283b08382738073a253953284328231b321b960))).map Grid.toRows)
private def box26397_15_gram19_run64 : Option (Grid 12) := box26397_15_gram19_run64Rows.map Grid.ofRows
private theorem box26397_15_gram19_run64_eq : (box26397_15_gram19_run32.bind (run row26397Orientation.signs 32 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3a693a04395328432703265b150b16571b371b041a6b0b960321075a9a6b8a4b8a3b8b7a873a8b497a497b9a5b1a5a784b06495a382a352a3a793a293a043a042953275328432a13271328231b321b96021303210a4b8a3b8b7a8ba97b497a497b387a1b5b9a5a793a2935293b283b08382738073a253953284328231b321b960)) = box26397_15_gram19_run64 := by decide +kernel

private def box26397_15_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram19_run64.bind (run row26397Orientation.signs 32 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3a693a04395328432703265b150b16571b371b041a6b0b960321075a9a6b8a4b8a3b8b7a873a8b497a497b9a5b1a5a784b06495a382a352a3a793a293a043a042))).map Grid.toRows)
private def box26397_15_gram19_run96 : Option (Grid 12) := box26397_15_gram19_run96Rows.map Grid.ofRows
private theorem box26397_15_gram19_run96_eq : (box26397_15_gram19_run64.bind (run row26397Orientation.signs 32 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3a693a04395328432703265b150b16571b371b041a6b0b960321075a9a6b8a4b8a3b8b7a873a8b497a497b9a5b1a5a784b06495a382a352a3a793a293a043a042)) = box26397_15_gram19_run96 := by decide +kernel

private def box26397_15_gram19_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram19_run96.bind (run row26397Orientation.signs 32 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3))).map Grid.toRows)
private def box26397_15_gram19_run128 : Option (Grid 12) := box26397_15_gram19_run128Rows.map Grid.ofRows
private theorem box26397_15_gram19_run128_eq : (box26397_15_gram19_run96.bind (run row26397Orientation.signs 32 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3)) = box26397_15_gram19_run128 := by decide +kernel

private def box26397_15_gram19_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram19_run128.bind (run row26397Orientation.signs 5 0x40a9a4b884b7a0b7ba97))).map Grid.toRows)
private def box26397_15_gram19_run160 : Option (Grid 12) := box26397_15_gram19_run160Rows.map Grid.ofRows
private theorem box26397_15_gram19_run160_eq : (box26397_15_gram19_run128.bind (run row26397Orientation.signs 5 0x40a9a4b884b7a0b7ba97)) = box26397_15_gram19_run160 := by decide +kernel

private theorem box26397_15_gram19_run : box26397_15_gram18_left.bind (run row26397Orientation.signs 165 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3a693a04395328432703265b150b16571b371b041a6b0b960321075a9a6b8a4b8a3b8b7a873a8b497a497b9a5b1a5a784b06495a382a352a3a793a293a043a042953275328432a13271328231b321b96021303210a4b8a3b8b7a8ba97b497a497b387a1b5b9a5a793a2935293b283b08382738073a253953284328231b321b960b46021303210b7a8ba97b387b9a57364a7935293b283b0838273b061b960634061402130ba978697b387b9a5b0847364a273ba53604295328432b261b06190418231b960b46063403240614021403210b3872194b0748074b96473646072904270429132b4713290a69763947194709496749274529376429042913232402140) = box26397_15_gram19_run160 :=
  run_from_eq row26397Orientation.signs 32 133 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3a693a04395328432703265b150b16571b371b041a6b0b960321075a9a6b8a4b8a3b8b7a873a8b497a497b9a5b1a5a784b06495a382a352a3a793a293a043a042953275328432a13271328231b321b96021303210a4b8a3b8b7a8ba97b497a497b387a1b5b9a5a793a2935293b283b08382738073a253953284328231b321b960b46021303210b7a8ba97b387b9a57364a7935293b283b0838273b061b960634061402130ba978697b387b9a5b0847364a273ba53604295328432b261b06190418231b960b46063403240614021403210b3872194b0748074b96473646072904270429132b4713290a69763947194709496749274529376429042913232402140 box26397_15_gram19_run0_eq (run_from_eq row26397Orientation.signs 32 101 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3a693a04395328432703265b150b16571b371b041a6b0b960321075a9a6b8a4b8a3b8b7a873a8b497a497b9a5b1a5a784b06495a382a352a3a793a293a043a042953275328432a13271328231b321b96021303210a4b8a3b8b7a8ba97b497a497b387a1b5b9a5a793a2935293b283b08382738073a253953284328231b321b960b46021303210b7a8ba97b387b9a57364a7935293b283b0838273b061b960634061402130ba978697b387b9a5b0847364a273ba53604295328432b261b0619041 box26397_15_gram19_run32_eq (run_from_eq row26397Orientation.signs 32 69 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3a693a04395328432703265b150b16571b371b041a6b0b960321075a9a6b8a4b8a3b8b7a873a8b497a497b9a5b1a5a784b06495a382a352a3a793a293a043a042953275328432a13271328231b321b96021303210a4b8a3b8b7a8ba97b497a497b387a1b5b9a5a793a2935293b283b08382738073a253953284328231b321b960 box26397_15_gram19_run64_eq (run_from_eq row26397Orientation.signs 32 37 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3a693a04395328432703265b150b16571b371b041a6b0b960321075a9a6b8a4b8a3b8b7a873a8b497a497b9a5b1a5a784b06495a382a352a3a793a293a043a042 box26397_15_gram19_run96_eq (run_from_eq row26397Orientation.signs 32 5 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3 box26397_15_gram19_run128_eq (box26397_15_gram19_run160_eq)))))

def box26397_15_gram19 : Tree 12 := .close 165 0x40a9a4b884b7a0b7ba97b49790a6a096a065a7949674b0649064a0437642704250b1b041a6b096b0b9a0b960b46074a9a4b8a3b8b7a890b7b497a497b9a5a065a794a784b364b06495a3a693a04395328432703265b150b16571b371b041a6b0b960321075a9a6b8a4b8a3b8b7a873a8b497a497b9a5b1a5a784b06495a382a352a3a793a293a043a042953275328432a13271328231b321b96021303210a4b8a3b8b7a8ba97b497a497b387a1b5b9a5a793a2935293b283b08382738073a253953284328231b321b960b46021303210b7a8ba97b387b9a57364a7935293b283b0838273b061b960634061402130ba978697b387b9a5b0847364a273ba53604295328432b261b06190418231b960b46063403240614021403210b3872194b0748074b96473646072904270429132b4713290a69763947194709496749274529376429042913232402140
private theorem box26397_15_gram19_checked : box26397_15_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram19_run (by decide +kernel)

private def box26397_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram18_right.bind (run row26397Orientation.signs 5 0x21402130324032102194))).map Grid.toRows)
private def box26397_15_gram20_run0 : Option (Grid 12) := box26397_15_gram20_run0Rows.map Grid.ofRows
private theorem box26397_15_gram20_run0_eq : (box26397_15_gram18_right.bind (run row26397Orientation.signs 5 0x21402130324032102194)) = box26397_15_gram20_run0 := by decide +kernel

private theorem box26397_15_gram20_run : box26397_15_gram18_right.bind (run row26397Orientation.signs 5 0x21402130324032102194) = box26397_15_gram20_run0 :=
  box26397_15_gram20_run0_eq

def box26397_15_gram20 : Tree 12 := .close 5 0x21402130324032102194
private theorem box26397_15_gram20_checked : box26397_15_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram20_run (by decide +kernel)

def box26397_15_gram18 : Tree 12 := .split 7 0x7184847171949164967492747642 2 4 (-86153949308502) box26397_15_gram19 box26397_15_gram20
private theorem box26397_15_gram18_checked : box26397_15_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram18_run box26397_15_gram18_left_eq box26397_15_gram18_right_eq box26397_15_gram19_checked box26397_15_gram20_checked

def box26397_15_gram16 : Tree 12 := .split 0 0x0 4 7 (-140934715549379) box26397_15_gram17 box26397_15_gram18
private theorem box26397_15_gram16_checked : box26397_15_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram16_run box26397_15_gram16_left_eq box26397_15_gram16_right_eq box26397_15_gram17_checked box26397_15_gram18_checked

private def box26397_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram15_right.bind (run row26397Orientation.signs 2 0x70627642))).map Grid.toRows)
private def box26397_15_gram21_run0 : Option (Grid 12) := box26397_15_gram21_run0Rows.map Grid.ofRows
private theorem box26397_15_gram21_run0_eq : (box26397_15_gram15_right.bind (run row26397Orientation.signs 2 0x70627642)) = box26397_15_gram21_run0 := by decide +kernel

private theorem box26397_15_gram21_run : box26397_15_gram15_right.bind (run row26397Orientation.signs 2 0x70627642) = box26397_15_gram21_run0 :=
  box26397_15_gram21_run0_eq

private def box26397_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram21_run0 0 0 4 7 (-140934715549379) false).map Grid.toRows)
private def box26397_15_gram21_left : Option (Grid 12) := box26397_15_gram21_leftRows.map Grid.ofRows
private theorem box26397_15_gram21_left_eq : splitChild? row26397Orientation.signs box26397_15_gram21_run0 0 0 4 7 (-140934715549379) false = box26397_15_gram21_left := by decide +kernel

private def box26397_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram21_run0 0 0 4 7 (-140934715549379) true).map Grid.toRows)
private def box26397_15_gram21_right : Option (Grid 12) := box26397_15_gram21_rightRows.map Grid.ofRows
private theorem box26397_15_gram21_right_eq : splitChild? row26397Orientation.signs box26397_15_gram21_run0 0 0 4 7 (-140934715549379) true = box26397_15_gram21_right := by decide +kernel

private def box26397_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram21_left.bind (run row26397Orientation.signs 2 0x80767642))).map Grid.toRows)
private def box26397_15_gram22_run0 : Option (Grid 12) := box26397_15_gram22_run0Rows.map Grid.ofRows
private theorem box26397_15_gram22_run0_eq : (box26397_15_gram21_left.bind (run row26397Orientation.signs 2 0x80767642)) = box26397_15_gram22_run0 := by decide +kernel

private theorem box26397_15_gram22_run : box26397_15_gram21_left.bind (run row26397Orientation.signs 2 0x80767642) = box26397_15_gram22_run0 :=
  box26397_15_gram22_run0_eq

def box26397_15_gram22 : Tree 12 := .close 2 0x80767642
private theorem box26397_15_gram22_checked : box26397_15_gram22.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram22_run (by decide +kernel)

private def box26397_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram21_right.bind (run row26397Orientation.signs 11 0x70627642704242707420709490629042609496749274))).map Grid.toRows)
private def box26397_15_gram23_run0 : Option (Grid 12) := box26397_15_gram23_run0Rows.map Grid.ofRows
private theorem box26397_15_gram23_run0_eq : (box26397_15_gram21_right.bind (run row26397Orientation.signs 11 0x70627642704242707420709490629042609496749274)) = box26397_15_gram23_run0 := by decide +kernel

private theorem box26397_15_gram23_run : box26397_15_gram21_right.bind (run row26397Orientation.signs 11 0x70627642704242707420709490629042609496749274) = box26397_15_gram23_run0 :=
  box26397_15_gram23_run0_eq

def box26397_15_gram23 : Tree 12 := .close 11 0x70627642704242707420709490629042609496749274
private theorem box26397_15_gram23_checked : box26397_15_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram23_run (by decide +kernel)

def box26397_15_gram21 : Tree 12 := .split 2 0x70627642 4 7 (-140934715549379) box26397_15_gram22 box26397_15_gram23
private theorem box26397_15_gram21_checked : box26397_15_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram21_run box26397_15_gram21_left_eq box26397_15_gram21_right_eq box26397_15_gram22_checked box26397_15_gram23_checked

def box26397_15_gram15 : Tree 12 := .split 0 0x0 2 4 (-67394756856869) box26397_15_gram16 box26397_15_gram21
private theorem box26397_15_gram15_checked : box26397_15_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram15_run box26397_15_gram15_left_eq box26397_15_gram15_right_eq box26397_15_gram16_checked box26397_15_gram21_checked

def box26397_15_gram13 : Tree 12 := .split 0 0x0 4 7 (-162081816297237) box26397_15_gram14 box26397_15_gram15
private theorem box26397_15_gram13_checked : box26397_15_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram13_run box26397_15_gram13_left_eq box26397_15_gram13_right_eq box26397_15_gram14_checked box26397_15_gram15_checked

def box26397_15_gram1 : Tree 12 := .split 2 0x75a9a784 2 4 (-104913141760135) box26397_15_gram2 box26397_15_gram13
theorem box26397_15_gram1_checked : box26397_15_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram1_run box26397_15_gram1_left_eq box26397_15_gram1_right_eq box26397_15_gram2_checked box26397_15_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
