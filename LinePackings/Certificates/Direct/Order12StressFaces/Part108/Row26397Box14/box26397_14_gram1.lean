module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box14.Bounds

/-! # Gram checks for row 26397 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26397_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram0_left.bind (run row26397Orientation.signs 2 0x75a9a784))).map Grid.toRows)
private def box26397_14_gram1_run0 : Option (Grid 12) := box26397_14_gram1_run0Rows.map Grid.ofRows
private theorem box26397_14_gram1_run0_eq : (box26397_14_gram0_left.bind (run row26397Orientation.signs 2 0x75a9a784)) = box26397_14_gram1_run0 := by decide +kernel

private theorem box26397_14_gram1_run : box26397_14_gram0_left.bind (run row26397Orientation.signs 2 0x75a9a784) = box26397_14_gram1_run0 :=
  box26397_14_gram1_run0_eq

private def box26397_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram1_run0 0 0 2 4 (-105259794800009) false).map Grid.toRows)
private def box26397_14_gram1_left : Option (Grid 12) := box26397_14_gram1_leftRows.map Grid.ofRows
private theorem box26397_14_gram1_left_eq : splitChild? row26397Orientation.signs box26397_14_gram1_run0 0 0 2 4 (-105259794800009) false = box26397_14_gram1_left := by decide +kernel

private def box26397_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram1_run0 0 0 2 4 (-105259794800009) true).map Grid.toRows)
private def box26397_14_gram1_right : Option (Grid 12) := box26397_14_gram1_rightRows.map Grid.ofRows
private theorem box26397_14_gram1_right_eq : splitChild? row26397Orientation.signs box26397_14_gram1_run0 0 0 2 4 (-105259794800009) true = box26397_14_gram1_right := by decide +kernel

private def box26397_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram1_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_14_gram2_run0 : Option (Grid 12) := box26397_14_gram2_run0Rows.map Grid.ofRows
private theorem box26397_14_gram2_run0_eq : (box26397_14_gram1_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_14_gram2_run0 := by decide +kernel

private theorem box26397_14_gram2_run : box26397_14_gram1_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_14_gram2_run0 :=
  box26397_14_gram2_run0_eq

private def box26397_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram2_run0 0 0 4 7 (-163163454838865) false).map Grid.toRows)
private def box26397_14_gram2_left : Option (Grid 12) := box26397_14_gram2_leftRows.map Grid.ofRows
private theorem box26397_14_gram2_left_eq : splitChild? row26397Orientation.signs box26397_14_gram2_run0 0 0 4 7 (-163163454838865) false = box26397_14_gram2_left := by decide +kernel

private def box26397_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram2_run0 0 0 4 7 (-163163454838865) true).map Grid.toRows)
private def box26397_14_gram2_right : Option (Grid 12) := box26397_14_gram2_rightRows.map Grid.ofRows
private theorem box26397_14_gram2_right_eq : splitChild? row26397Orientation.signs box26397_14_gram2_run0 0 0 4 7 (-163163454838865) true = box26397_14_gram2_right := by decide +kernel

private def box26397_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram2_left.bind (run row26397Orientation.signs 1 0x7043))).map Grid.toRows)
private def box26397_14_gram3_run0 : Option (Grid 12) := box26397_14_gram3_run0Rows.map Grid.ofRows
private theorem box26397_14_gram3_run0_eq : (box26397_14_gram2_left.bind (run row26397Orientation.signs 1 0x7043)) = box26397_14_gram3_run0 := by decide +kernel

private theorem box26397_14_gram3_run : box26397_14_gram2_left.bind (run row26397Orientation.signs 1 0x7043) = box26397_14_gram3_run0 :=
  box26397_14_gram3_run0_eq

def box26397_14_gram3 : Tree 12 := .close 1 0x7043
private theorem box26397_14_gram3_checked : box26397_14_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram3_run (by decide +kernel)

private theorem box26397_14_gram4_run : box26397_14_gram2_right.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram2_right :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram2_right

private def box26397_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram2_right 0 0 2 4 (-136230447010894) false).map Grid.toRows)
private def box26397_14_gram4_left : Option (Grid 12) := box26397_14_gram4_leftRows.map Grid.ofRows
private theorem box26397_14_gram4_left_eq : splitChild? row26397Orientation.signs box26397_14_gram2_right 0 0 2 4 (-136230447010894) false = box26397_14_gram4_left := by decide +kernel

private def box26397_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram2_right 0 0 2 4 (-136230447010894) true).map Grid.toRows)
private def box26397_14_gram4_right : Option (Grid 12) := box26397_14_gram4_rightRows.map Grid.ofRows
private theorem box26397_14_gram4_right_eq : splitChild? row26397Orientation.signs box26397_14_gram2_right 0 0 2 4 (-136230447010894) true = box26397_14_gram4_right := by decide +kernel

private def box26397_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_14_gram5_run0 : Option (Grid 12) := box26397_14_gram5_run0Rows.map Grid.ofRows
private theorem box26397_14_gram5_run0_eq : (box26397_14_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_14_gram5_run0 := by decide +kernel

private theorem box26397_14_gram5_run : box26397_14_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_14_gram5_run0 :=
  box26397_14_gram5_run0_eq

def box26397_14_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_14_gram5_checked : box26397_14_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram5_run (by decide +kernel)

private def box26397_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram4_right.bind (run row26397Orientation.signs 3 0x639496747642))).map Grid.toRows)
private def box26397_14_gram6_run0 : Option (Grid 12) := box26397_14_gram6_run0Rows.map Grid.ofRows
private theorem box26397_14_gram6_run0_eq : (box26397_14_gram4_right.bind (run row26397Orientation.signs 3 0x639496747642)) = box26397_14_gram6_run0 := by decide +kernel

private theorem box26397_14_gram6_run : box26397_14_gram4_right.bind (run row26397Orientation.signs 3 0x639496747642) = box26397_14_gram6_run0 :=
  box26397_14_gram6_run0_eq

private def box26397_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram6_run0 0 0 4 7 (-141108673419737) false).map Grid.toRows)
private def box26397_14_gram6_left : Option (Grid 12) := box26397_14_gram6_leftRows.map Grid.ofRows
private theorem box26397_14_gram6_left_eq : splitChild? row26397Orientation.signs box26397_14_gram6_run0 0 0 4 7 (-141108673419737) false = box26397_14_gram6_left := by decide +kernel

private def box26397_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram6_run0 0 0 4 7 (-141108673419737) true).map Grid.toRows)
private def box26397_14_gram6_right : Option (Grid 12) := box26397_14_gram6_rightRows.map Grid.ofRows
private theorem box26397_14_gram6_right_eq : splitChild? row26397Orientation.signs box26397_14_gram6_run0 0 0 4 7 (-141108673419737) true = box26397_14_gram6_right := by decide +kernel

private def box26397_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram6_left.bind (run row26397Orientation.signs 32 0xb2a5a2b4ba84b264a2735273b471b2713271a3b871b8b7a8b4a873a8a497b387b1a5847585a4ba847584857475a3a793ba73a143b4718471b371b7a873a854b7a4977194736475a3a793ba73913271326340b487b38763946094a78496749274736471647642))).map Grid.toRows)
private def box26397_14_gram7_run0 : Option (Grid 12) := box26397_14_gram7_run0Rows.map Grid.ofRows
private theorem box26397_14_gram7_run0_eq : (box26397_14_gram6_left.bind (run row26397Orientation.signs 32 0xb2a5a2b4ba84b264a2735273b471b2713271a3b871b8b7a8b4a873a8a497b387b1a5847585a4ba847584857475a3a793ba73a143b4718471b371b7a873a854b7a4977194736475a3a793ba73913271326340b487b38763946094a78496749274736471647642)) = box26397_14_gram7_run0 := by decide +kernel

private def box26397_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram7_run0.bind (run row26397Orientation.signs 19 0xb2a5a2b4ba84b264a2735273b471b2713271a3b871b8b7a8b4a873a8a497b387b1a5847585a4))).map Grid.toRows)
private def box26397_14_gram7_run32 : Option (Grid 12) := box26397_14_gram7_run32Rows.map Grid.ofRows
private theorem box26397_14_gram7_run32_eq : (box26397_14_gram7_run0.bind (run row26397Orientation.signs 19 0xb2a5a2b4ba84b264a2735273b471b2713271a3b871b8b7a8b4a873a8a497b387b1a5847585a4)) = box26397_14_gram7_run32 := by decide +kernel

private theorem box26397_14_gram7_run : box26397_14_gram6_left.bind (run row26397Orientation.signs 51 0xb2a5a2b4ba84b264a2735273b471b2713271a3b871b8b7a8b4a873a8a497b387b1a5847585a4ba847584857475a3a793ba73a143b4718471b371b7a873a854b7a4977194736475a3a793ba73913271326340b487b38763946094a78496749274736471647642) = box26397_14_gram7_run32 :=
  run_from_eq row26397Orientation.signs 32 19 0xb2a5a2b4ba84b264a2735273b471b2713271a3b871b8b7a8b4a873a8a497b387b1a5847585a4ba847584857475a3a793ba73a143b4718471b371b7a873a854b7a4977194736475a3a793ba73913271326340b487b38763946094a78496749274736471647642 box26397_14_gram7_run0_eq (box26397_14_gram7_run32_eq)

def box26397_14_gram7 : Tree 12 := .close 51 0xb2a5a2b4ba84b264a2735273b471b2713271a3b871b8b7a8b4a873a8a497b387b1a5847585a4ba847584857475a3a793ba73a143b4718471b371b7a873a854b7a4977194736475a3a793ba73913271326340b487b38763946094a78496749274736471647642
private theorem box26397_14_gram7_checked : box26397_14_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram7_run (by decide +kernel)

private def box26397_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram6_right.bind (run row26397Orientation.signs 18 0xb043b471713290419140b3877194709473645293b9629042913263406394967492747642))).map Grid.toRows)
private def box26397_14_gram8_run0 : Option (Grid 12) := box26397_14_gram8_run0Rows.map Grid.ofRows
private theorem box26397_14_gram8_run0_eq : (box26397_14_gram6_right.bind (run row26397Orientation.signs 18 0xb043b471713290419140b3877194709473645293b9629042913263406394967492747642)) = box26397_14_gram8_run0 := by decide +kernel

private theorem box26397_14_gram8_run : box26397_14_gram6_right.bind (run row26397Orientation.signs 18 0xb043b471713290419140b3877194709473645293b9629042913263406394967492747642) = box26397_14_gram8_run0 :=
  box26397_14_gram8_run0_eq

private def box26397_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram8_run0 0 0 2 4 (-120745120905452) false).map Grid.toRows)
private def box26397_14_gram8_left : Option (Grid 12) := box26397_14_gram8_leftRows.map Grid.ofRows
private theorem box26397_14_gram8_left_eq : splitChild? row26397Orientation.signs box26397_14_gram8_run0 0 0 2 4 (-120745120905452) false = box26397_14_gram8_left := by decide +kernel

private def box26397_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram8_run0 0 0 2 4 (-120745120905452) true).map Grid.toRows)
private def box26397_14_gram8_right : Option (Grid 12) := box26397_14_gram8_rightRows.map Grid.ofRows
private theorem box26397_14_gram8_right_eq : splitChild? row26397Orientation.signs box26397_14_gram8_run0 0 0 2 4 (-120745120905452) true = box26397_14_gram8_right := by decide +kernel

private def box26397_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram8_left.bind (run row26397Orientation.signs 32 0x74a9a4b884b7b497b476b9a5b78195405410b7a8ba97b9a5a7935093ba7390427132b7817321b96096409540934071405410b18770946094967492747364509376429042704254327132b051b321502132402140))).map Grid.toRows)
private def box26397_14_gram9_run0 : Option (Grid 12) := box26397_14_gram9_run0Rows.map Grid.ofRows
private theorem box26397_14_gram9_run0_eq : (box26397_14_gram8_left.bind (run row26397Orientation.signs 32 0x74a9a4b884b7b497b476b9a5b78195405410b7a8ba97b9a5a7935093ba7390427132b7817321b96096409540934071405410b18770946094967492747364509376429042704254327132b051b321502132402140)) = box26397_14_gram9_run0 := by decide +kernel

private def box26397_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram9_run0.bind (run row26397Orientation.signs 10 0x74a9a4b884b7b497b476b9a5b78195405410b7a8))).map Grid.toRows)
private def box26397_14_gram9_run32 : Option (Grid 12) := box26397_14_gram9_run32Rows.map Grid.ofRows
private theorem box26397_14_gram9_run32_eq : (box26397_14_gram9_run0.bind (run row26397Orientation.signs 10 0x74a9a4b884b7b497b476b9a5b78195405410b7a8)) = box26397_14_gram9_run32 := by decide +kernel

private theorem box26397_14_gram9_run : box26397_14_gram8_left.bind (run row26397Orientation.signs 42 0x74a9a4b884b7b497b476b9a5b78195405410b7a8ba97b9a5a7935093ba7390427132b7817321b96096409540934071405410b18770946094967492747364509376429042704254327132b051b321502132402140) = box26397_14_gram9_run32 :=
  run_from_eq row26397Orientation.signs 32 10 0x74a9a4b884b7b497b476b9a5b78195405410b7a8ba97b9a5a7935093ba7390427132b7817321b96096409540934071405410b18770946094967492747364509376429042704254327132b051b321502132402140 box26397_14_gram9_run0_eq (box26397_14_gram9_run32_eq)

def box26397_14_gram9 : Tree 12 := .close 42 0x74a9a4b884b7b497b476b9a5b78195405410b7a8ba97b9a5a7935093ba7390427132b7817321b96096409540934071405410b18770946094967492747364509376429042704254327132b051b321502132402140
private theorem box26397_14_gram9_checked : box26397_14_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram9_run (by decide +kernel)

private def box26397_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram8_right.bind (run row26397Orientation.signs 32 0x74a9a4b884b7b4a7a497b476a794a78474a9a4b8b7a884b7a497b487b476a784a4b8b7a884b7ba97b487b476a793b460b7a8ba97b9a57364a793b9606340ba97b9a57364b083ba738073904260429532b960964063403210b38721949674927473646072764290427042))).map Grid.toRows)
private def box26397_14_gram10_run0 : Option (Grid 12) := box26397_14_gram10_run0Rows.map Grid.ofRows
private theorem box26397_14_gram10_run0_eq : (box26397_14_gram8_right.bind (run row26397Orientation.signs 32 0x74a9a4b884b7b4a7a497b476a794a78474a9a4b8b7a884b7a497b487b476a784a4b8b7a884b7ba97b487b476a793b460b7a8ba97b9a57364a793b9606340ba97b9a57364b083ba738073904260429532b960964063403210b38721949674927473646072764290427042)) = box26397_14_gram10_run0 := by decide +kernel

private def box26397_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram10_run0.bind (run row26397Orientation.signs 21 0x74a9a4b884b7b4a7a497b476a794a78474a9a4b8b7a884b7a497b487b476a784a4b8b7a884b7ba97b487))).map Grid.toRows)
private def box26397_14_gram10_run32 : Option (Grid 12) := box26397_14_gram10_run32Rows.map Grid.ofRows
private theorem box26397_14_gram10_run32_eq : (box26397_14_gram10_run0.bind (run row26397Orientation.signs 21 0x74a9a4b884b7b4a7a497b476a794a78474a9a4b8b7a884b7a497b487b476a784a4b8b7a884b7ba97b487)) = box26397_14_gram10_run32 := by decide +kernel

private theorem box26397_14_gram10_run : box26397_14_gram8_right.bind (run row26397Orientation.signs 53 0x74a9a4b884b7b4a7a497b476a794a78474a9a4b8b7a884b7a497b487b476a784a4b8b7a884b7ba97b487b476a793b460b7a8ba97b9a57364a793b9606340ba97b9a57364b083ba738073904260429532b960964063403210b38721949674927473646072764290427042) = box26397_14_gram10_run32 :=
  run_from_eq row26397Orientation.signs 32 21 0x74a9a4b884b7b4a7a497b476a794a78474a9a4b8b7a884b7a497b487b476a784a4b8b7a884b7ba97b487b476a793b460b7a8ba97b9a57364a793b9606340ba97b9a57364b083ba738073904260429532b960964063403210b38721949674927473646072764290427042 box26397_14_gram10_run0_eq (box26397_14_gram10_run32_eq)

def box26397_14_gram10 : Tree 12 := .close 53 0x74a9a4b884b7b4a7a497b476a794a78474a9a4b8b7a884b7a497b487b476a784a4b8b7a884b7ba97b487b476a793b460b7a8ba97b9a57364a793b9606340ba97b9a57364b083ba738073904260429532b960964063403210b38721949674927473646072764290427042
private theorem box26397_14_gram10_checked : box26397_14_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram10_run (by decide +kernel)

def box26397_14_gram8 : Tree 12 := .split 18 0xb043b471713290419140b3877194709473645293b9629042913263406394967492747642 2 4 (-120745120905452) box26397_14_gram9 box26397_14_gram10
private theorem box26397_14_gram8_checked : box26397_14_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram8_run box26397_14_gram8_left_eq box26397_14_gram8_right_eq box26397_14_gram9_checked box26397_14_gram10_checked

def box26397_14_gram6 : Tree 12 := .split 3 0x639496747642 4 7 (-141108673419737) box26397_14_gram7 box26397_14_gram8
private theorem box26397_14_gram6_checked : box26397_14_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram6_run box26397_14_gram6_left_eq box26397_14_gram6_right_eq box26397_14_gram7_checked box26397_14_gram8_checked

def box26397_14_gram4 : Tree 12 := .split 0 0x0 2 4 (-136230447010894) box26397_14_gram5 box26397_14_gram6
private theorem box26397_14_gram4_checked : box26397_14_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram4_run box26397_14_gram4_left_eq box26397_14_gram4_right_eq box26397_14_gram5_checked box26397_14_gram6_checked

def box26397_14_gram2 : Tree 12 := .split 2 0x32402140 4 7 (-163163454838865) box26397_14_gram3 box26397_14_gram4
private theorem box26397_14_gram2_checked : box26397_14_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram2_run box26397_14_gram2_left_eq box26397_14_gram2_right_eq box26397_14_gram3_checked box26397_14_gram4_checked

private theorem box26397_14_gram11_run : box26397_14_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram1_right

private def box26397_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram1_right 0 0 4 7 (-163163454838865) false).map Grid.toRows)
private def box26397_14_gram11_left : Option (Grid 12) := box26397_14_gram11_leftRows.map Grid.ofRows
private theorem box26397_14_gram11_left_eq : splitChild? row26397Orientation.signs box26397_14_gram1_right 0 0 4 7 (-163163454838865) false = box26397_14_gram11_left := by decide +kernel

private def box26397_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram1_right 0 0 4 7 (-163163454838865) true).map Grid.toRows)
private def box26397_14_gram11_right : Option (Grid 12) := box26397_14_gram11_rightRows.map Grid.ofRows
private theorem box26397_14_gram11_right_eq : splitChild? row26397Orientation.signs box26397_14_gram1_right 0 0 4 7 (-163163454838865) true = box26397_14_gram11_right := by decide +kernel

private def box26397_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram11_left.bind (run row26397Orientation.signs 1 0x7043))).map Grid.toRows)
private def box26397_14_gram12_run0 : Option (Grid 12) := box26397_14_gram12_run0Rows.map Grid.ofRows
private theorem box26397_14_gram12_run0_eq : (box26397_14_gram11_left.bind (run row26397Orientation.signs 1 0x7043)) = box26397_14_gram12_run0 := by decide +kernel

private theorem box26397_14_gram12_run : box26397_14_gram11_left.bind (run row26397Orientation.signs 1 0x7043) = box26397_14_gram12_run0 :=
  box26397_14_gram12_run0_eq

def box26397_14_gram12 : Tree 12 := .close 1 0x7043
private theorem box26397_14_gram12_checked : box26397_14_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram12_run (by decide +kernel)

private theorem box26397_14_gram13_run : box26397_14_gram11_right.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram11_right :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram11_right

private def box26397_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram11_right 0 0 2 4 (-67019078529360) false).map Grid.toRows)
private def box26397_14_gram13_left : Option (Grid 12) := box26397_14_gram13_leftRows.map Grid.ofRows
private theorem box26397_14_gram13_left_eq : splitChild? row26397Orientation.signs box26397_14_gram11_right 0 0 2 4 (-67019078529360) false = box26397_14_gram13_left := by decide +kernel

private def box26397_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram11_right 0 0 2 4 (-67019078529360) true).map Grid.toRows)
private def box26397_14_gram13_right : Option (Grid 12) := box26397_14_gram13_rightRows.map Grid.ofRows
private theorem box26397_14_gram13_right_eq : splitChild? row26397Orientation.signs box26397_14_gram11_right 0 0 2 4 (-67019078529360) true = box26397_14_gram13_right := by decide +kernel

private theorem box26397_14_gram14_run : box26397_14_gram13_left.bind (run row26397Orientation.signs 0 0x0) = box26397_14_gram13_left :=
  run_from_zero row26397Orientation.signs 0 box26397_14_gram13_left

private def box26397_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram13_left 0 0 4 7 (-141108673419737) false).map Grid.toRows)
private def box26397_14_gram14_left : Option (Grid 12) := box26397_14_gram14_leftRows.map Grid.ofRows
private theorem box26397_14_gram14_left_eq : splitChild? row26397Orientation.signs box26397_14_gram13_left 0 0 4 7 (-141108673419737) false = box26397_14_gram14_left := by decide +kernel

private def box26397_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram13_left 0 0 4 7 (-141108673419737) true).map Grid.toRows)
private def box26397_14_gram14_right : Option (Grid 12) := box26397_14_gram14_rightRows.map Grid.ofRows
private theorem box26397_14_gram14_right_eq : splitChild? row26397Orientation.signs box26397_14_gram13_left 0 0 4 7 (-141108673419737) true = box26397_14_gram14_right := by decide +kernel

private def box26397_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram14_left.bind (run row26397Orientation.signs 32 0x74a9a4b884b7b487b47171b8b7a8b175719475849164ba736140b7a873a875a3a793ba7360727032736432646340607270428471719470947184904291322160b3877394639432946094a7849674927484727642))).map Grid.toRows)
private def box26397_14_gram15_run0 : Option (Grid 12) := box26397_14_gram15_run0Rows.map Grid.ofRows
private theorem box26397_14_gram15_run0_eq : (box26397_14_gram14_left.bind (run row26397Orientation.signs 32 0x74a9a4b884b7b487b47171b8b7a8b175719475849164ba736140b7a873a875a3a793ba7360727032736432646340607270428471719470947184904291322160b3877394639432946094a7849674927484727642)) = box26397_14_gram15_run0 := by decide +kernel

private def box26397_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram15_run0.bind (run row26397Orientation.signs 10 0x74a9a4b884b7b487b47171b8b7a8b17571947584))).map Grid.toRows)
private def box26397_14_gram15_run32 : Option (Grid 12) := box26397_14_gram15_run32Rows.map Grid.ofRows
private theorem box26397_14_gram15_run32_eq : (box26397_14_gram15_run0.bind (run row26397Orientation.signs 10 0x74a9a4b884b7b487b47171b8b7a8b17571947584)) = box26397_14_gram15_run32 := by decide +kernel

private theorem box26397_14_gram15_run : box26397_14_gram14_left.bind (run row26397Orientation.signs 42 0x74a9a4b884b7b487b47171b8b7a8b175719475849164ba736140b7a873a875a3a793ba7360727032736432646340607270428471719470947184904291322160b3877394639432946094a7849674927484727642) = box26397_14_gram15_run32 :=
  run_from_eq row26397Orientation.signs 32 10 0x74a9a4b884b7b487b47171b8b7a8b175719475849164ba736140b7a873a875a3a793ba7360727032736432646340607270428471719470947184904291322160b3877394639432946094a7849674927484727642 box26397_14_gram15_run0_eq (box26397_14_gram15_run32_eq)

def box26397_14_gram15 : Tree 12 := .close 42 0x74a9a4b884b7b487b47171b8b7a8b175719475849164ba736140b7a873a875a3a793ba7360727032736432646340607270428471719470947184904291322160b3877394639432946094a7849674927484727642
private theorem box26397_14_gram15_checked : box26397_14_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram15_run (by decide +kernel)

private def box26397_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram14_right.bind (run row26397Orientation.signs 9 0x718484717184847171949164967492747642))).map Grid.toRows)
private def box26397_14_gram16_run0 : Option (Grid 12) := box26397_14_gram16_run0Rows.map Grid.ofRows
private theorem box26397_14_gram16_run0_eq : (box26397_14_gram14_right.bind (run row26397Orientation.signs 9 0x718484717184847171949164967492747642)) = box26397_14_gram16_run0 := by decide +kernel

private theorem box26397_14_gram16_run : box26397_14_gram14_right.bind (run row26397Orientation.signs 9 0x718484717184847171949164967492747642) = box26397_14_gram16_run0 :=
  box26397_14_gram16_run0_eq

private def box26397_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram16_run0 0 0 2 4 (-86139436664685) false).map Grid.toRows)
private def box26397_14_gram16_left : Option (Grid 12) := box26397_14_gram16_leftRows.map Grid.ofRows
private theorem box26397_14_gram16_left_eq : splitChild? row26397Orientation.signs box26397_14_gram16_run0 0 0 2 4 (-86139436664685) false = box26397_14_gram16_left := by decide +kernel

private def box26397_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram16_run0 0 0 2 4 (-86139436664685) true).map Grid.toRows)
private def box26397_14_gram16_right : Option (Grid 12) := box26397_14_gram16_rightRows.map Grid.ofRows
private theorem box26397_14_gram16_right_eq : splitChild? row26397Orientation.signs box26397_14_gram16_run0 0 0 2 4 (-86139436664685) true = box26397_14_gram16_right := by decide +kernel

private def box26397_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram16_left.bind (run row26397Orientation.signs 32 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041502196b0b9602130321074a9a4b8a3b8b7a854b790b7ba97b497a497b387a1b5b9a5a794a784b06495a375a352a3a793a293a253953275328432b371b0418231b96021303210a4b8a3b8b7a8ba97b497a497b387b9a5b1a5a784b064a793827395328432a132713270328231b321b960b46021303210a4b8b7a8ba97b497b9a57364a793a2935293b283b08382738073a25395328432b0618231b960b4606340614021303210ba97b387b9a5b08473645293a273ba53604295328432b261b06190418231b960b46063403240614021403210b3872194b0748074b964736452936072904270429132b47132906394719470949674927476429042913232402140))).map Grid.toRows)
private def box26397_14_gram17_run0 : Option (Grid 12) := box26397_14_gram17_run0Rows.map Grid.ofRows
private theorem box26397_14_gram17_run0_eq : (box26397_14_gram16_left.bind (run row26397Orientation.signs 32 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041502196b0b9602130321074a9a4b8a3b8b7a854b790b7ba97b497a497b387a1b5b9a5a794a784b06495a375a352a3a793a293a253953275328432b371b0418231b96021303210a4b8a3b8b7a8ba97b497a497b387b9a5b1a5a784b064a793827395328432a132713270328231b321b960b46021303210a4b8b7a8ba97b497b9a57364a793a2935293b283b08382738073a25395328432b0618231b960b4606340614021303210ba97b387b9a5b08473645293a273ba53604295328432b261b06190418231b960b46063403240614021403210b3872194b0748074b964736452936072904270429132b47132906394719470949674927476429042913232402140)) = box26397_14_gram17_run0 := by decide +kernel

private def box26397_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram17_run0.bind (run row26397Orientation.signs 32 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041502196b0b9602130321074a9a4b8a3b8b7a854b790b7ba97b497a497b387a1b5b9a5a794a784b06495a375a352a3a793a293a253953275328432b371b0418231b96021303210a4b8a3b8b7a8ba97b497a497b387b9a5b1a5a784b064a793827395328432a132713270328231b321b960b46021303210a4b8b7a8ba97b497b9a57364a793a2935293b283b08382738073a25395328432b0618231b960b4606340614021303210ba97b387b9a5b08473645293a273ba53604295328432b261b061))).map Grid.toRows)
private def box26397_14_gram17_run32 : Option (Grid 12) := box26397_14_gram17_run32Rows.map Grid.ofRows
private theorem box26397_14_gram17_run32_eq : (box26397_14_gram17_run0.bind (run row26397Orientation.signs 32 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041502196b0b9602130321074a9a4b8a3b8b7a854b790b7ba97b497a497b387a1b5b9a5a794a784b06495a375a352a3a793a293a253953275328432b371b0418231b96021303210a4b8a3b8b7a8ba97b497a497b387b9a5b1a5a784b064a793827395328432a132713270328231b321b960b46021303210a4b8b7a8ba97b497b9a57364a793a2935293b283b08382738073a25395328432b0618231b960b4606340614021303210ba97b387b9a5b08473645293a273ba53604295328432b261b061)) = box26397_14_gram17_run32 := by decide +kernel

private def box26397_14_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram17_run32.bind (run row26397Orientation.signs 32 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041502196b0b9602130321074a9a4b8a3b8b7a854b790b7ba97b497a497b387a1b5b9a5a794a784b06495a375a352a3a793a293a253953275328432b371b0418231b96021303210a4b8a3b8b7a8ba97b497a497b387b9a5b1a5a784b064a793827395328432a132713270328231b321b960b46021303210a4b8b7a8ba97b497b9a5))).map Grid.toRows)
private def box26397_14_gram17_run64 : Option (Grid 12) := box26397_14_gram17_run64Rows.map Grid.ofRows
private theorem box26397_14_gram17_run64_eq : (box26397_14_gram17_run32.bind (run row26397Orientation.signs 32 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041502196b0b9602130321074a9a4b8a3b8b7a854b790b7ba97b497a497b387a1b5b9a5a794a784b06495a375a352a3a793a293a253953275328432b371b0418231b96021303210a4b8a3b8b7a8ba97b497a497b387b9a5b1a5a784b064a793827395328432a132713270328231b321b960b46021303210a4b8b7a8ba97b497b9a5)) = box26397_14_gram17_run64 := by decide +kernel

private def box26397_14_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram17_run64.bind (run row26397Orientation.signs 32 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041502196b0b9602130321074a9a4b8a3b8b7a854b790b7ba97b497a497b387a1b5b9a5a794a784b06495a375a352a3a793a293a253953275328432b371b0418231))).map Grid.toRows)
private def box26397_14_gram17_run96 : Option (Grid 12) := box26397_14_gram17_run96Rows.map Grid.ofRows
private theorem box26397_14_gram17_run96_eq : (box26397_14_gram17_run64.bind (run row26397Orientation.signs 32 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041502196b0b9602130321074a9a4b8a3b8b7a854b790b7ba97b497a497b387a1b5b9a5a794a784b06495a375a352a3a793a293a253953275328432b371b0418231)) = box26397_14_gram17_run96 := by decide +kernel

private def box26397_14_gram17_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram17_run96.bind (run row26397Orientation.signs 32 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041))).map Grid.toRows)
private def box26397_14_gram17_run128 : Option (Grid 12) := box26397_14_gram17_run128Rows.map Grid.ofRows
private theorem box26397_14_gram17_run128_eq : (box26397_14_gram17_run96.bind (run row26397Orientation.signs 32 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041)) = box26397_14_gram17_run128 := by decide +kernel

private def box26397_14_gram17_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram17_run128.bind (run row26397Orientation.signs 4 0xa462a2b1b2a1a261))).map Grid.toRows)
private def box26397_14_gram17_run160 : Option (Grid 12) := box26397_14_gram17_run160Rows.map Grid.ofRows
private theorem box26397_14_gram17_run160_eq : (box26397_14_gram17_run128.bind (run row26397Orientation.signs 4 0xa462a2b1b2a1a261)) = box26397_14_gram17_run160 := by decide +kernel

private theorem box26397_14_gram17_run : box26397_14_gram16_left.bind (run row26397Orientation.signs 164 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041502196b0b9602130321074a9a4b8a3b8b7a854b790b7ba97b497a497b387a1b5b9a5a794a784b06495a375a352a3a793a293a253953275328432b371b0418231b96021303210a4b8a3b8b7a8ba97b497a497b387b9a5b1a5a784b064a793827395328432a132713270328231b321b960b46021303210a4b8b7a8ba97b497b9a57364a793a2935293b283b08382738073a25395328432b0618231b960b4606340614021303210ba97b387b9a5b08473645293a273ba53604295328432b261b06190418231b960b46063403240614021403210b3872194b0748074b964736452936072904270429132b47132906394719470949674927476429042913232402140) = box26397_14_gram17_run160 :=
  run_from_eq row26397Orientation.signs 32 132 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041502196b0b9602130321074a9a4b8a3b8b7a854b790b7ba97b497a497b387a1b5b9a5a794a784b06495a375a352a3a793a293a253953275328432b371b0418231b96021303210a4b8a3b8b7a8ba97b497a497b387b9a5b1a5a784b064a793827395328432a132713270328231b321b960b46021303210a4b8b7a8ba97b497b9a57364a793a2935293b283b08382738073a25395328432b0618231b960b4606340614021303210ba97b387b9a5b08473645293a273ba53604295328432b261b06190418231b960b46063403240614021403210b3872194b0748074b964736452936072904270429132b47132906394719470949674927476429042913232402140 box26397_14_gram17_run0_eq (run_from_eq row26397Orientation.signs 32 100 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041502196b0b9602130321074a9a4b8a3b8b7a854b790b7ba97b497a497b387a1b5b9a5a794a784b06495a375a352a3a793a293a253953275328432b371b0418231b96021303210a4b8a3b8b7a8ba97b497a497b387b9a5b1a5a784b064a793827395328432a132713270328231b321b960b46021303210a4b8b7a8ba97b497b9a57364a793a2935293b283b08382738073a25395328432b0618231b960b4606340614021303210ba97b387b9a5b08473645293a273ba53604295328432b261b061 box26397_14_gram17_run32_eq (run_from_eq row26397Orientation.signs 32 68 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041502196b0b9602130321074a9a4b8a3b8b7a854b790b7ba97b497a497b387a1b5b9a5a794a784b06495a375a352a3a793a293a253953275328432b371b0418231b96021303210a4b8a3b8b7a8ba97b497a497b387b9a5b1a5a784b064a793827395328432a132713270328231b321b960b46021303210a4b8b7a8ba97b497b9a5 box26397_14_gram17_run64_eq (run_from_eq row26397Orientation.signs 32 36 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041502196b0b9602130321074a9a4b8a3b8b7a854b790b7ba97b497a497b387a1b5b9a5a794a784b06495a375a352a3a793a293a253953275328432b371b0418231 box26397_14_gram17_run96_eq (run_from_eq row26397Orientation.signs 32 4 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041 box26397_14_gram17_run128_eq (box26397_14_gram17_run160_eq)))))

def box26397_14_gram17 : Tree 12 := .close 164 0xa462a2b1b2a1a261a6b0ba90a690a490b960a0b7ba9790b6b296a6b5a1b5b9a5b1a5a794a78496749274b264b0649064a05495a3a293a043764270429532a132703250b1a051b041502196b0b9602130321074a9a4b8a3b8b7a854b790b7ba97b497a497b387a1b5b9a5a794a784b06495a375a352a3a793a293a253953275328432b371b0418231b96021303210a4b8a3b8b7a8ba97b497a497b387b9a5b1a5a784b064a793827395328432a132713270328231b321b960b46021303210a4b8b7a8ba97b497b9a57364a793a2935293b283b08382738073a25395328432b0618231b960b4606340614021303210ba97b387b9a5b08473645293a273ba53604295328432b261b06190418231b960b46063403240614021403210b3872194b0748074b964736452936072904270429132b47132906394719470949674927476429042913232402140
private theorem box26397_14_gram17_checked : box26397_14_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram17_run (by decide +kernel)

private def box26397_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram16_right.bind (run row26397Orientation.signs 5 0x21402130324032102194))).map Grid.toRows)
private def box26397_14_gram18_run0 : Option (Grid 12) := box26397_14_gram18_run0Rows.map Grid.ofRows
private theorem box26397_14_gram18_run0_eq : (box26397_14_gram16_right.bind (run row26397Orientation.signs 5 0x21402130324032102194)) = box26397_14_gram18_run0 := by decide +kernel

private theorem box26397_14_gram18_run : box26397_14_gram16_right.bind (run row26397Orientation.signs 5 0x21402130324032102194) = box26397_14_gram18_run0 :=
  box26397_14_gram18_run0_eq

def box26397_14_gram18 : Tree 12 := .close 5 0x21402130324032102194
private theorem box26397_14_gram18_checked : box26397_14_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram18_run (by decide +kernel)

def box26397_14_gram16 : Tree 12 := .split 9 0x718484717184847171949164967492747642 2 4 (-86139436664685) box26397_14_gram17 box26397_14_gram18
private theorem box26397_14_gram16_checked : box26397_14_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram16_run box26397_14_gram16_left_eq box26397_14_gram16_right_eq box26397_14_gram17_checked box26397_14_gram18_checked

def box26397_14_gram14 : Tree 12 := .split 0 0x0 4 7 (-141108673419737) box26397_14_gram15 box26397_14_gram16
private theorem box26397_14_gram14_checked : box26397_14_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram14_run box26397_14_gram14_left_eq box26397_14_gram14_right_eq box26397_14_gram15_checked box26397_14_gram16_checked

private def box26397_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram13_right.bind (run row26397Orientation.signs 2 0x70627642))).map Grid.toRows)
private def box26397_14_gram19_run0 : Option (Grid 12) := box26397_14_gram19_run0Rows.map Grid.ofRows
private theorem box26397_14_gram19_run0_eq : (box26397_14_gram13_right.bind (run row26397Orientation.signs 2 0x70627642)) = box26397_14_gram19_run0 := by decide +kernel

private theorem box26397_14_gram19_run : box26397_14_gram13_right.bind (run row26397Orientation.signs 2 0x70627642) = box26397_14_gram19_run0 :=
  box26397_14_gram19_run0_eq

private def box26397_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram19_run0 0 0 4 7 (-141108673419737) false).map Grid.toRows)
private def box26397_14_gram19_left : Option (Grid 12) := box26397_14_gram19_leftRows.map Grid.ofRows
private theorem box26397_14_gram19_left_eq : splitChild? row26397Orientation.signs box26397_14_gram19_run0 0 0 4 7 (-141108673419737) false = box26397_14_gram19_left := by decide +kernel

private def box26397_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_14_gram19_run0 0 0 4 7 (-141108673419737) true).map Grid.toRows)
private def box26397_14_gram19_right : Option (Grid 12) := box26397_14_gram19_rightRows.map Grid.ofRows
private theorem box26397_14_gram19_right_eq : splitChild? row26397Orientation.signs box26397_14_gram19_run0 0 0 4 7 (-141108673419737) true = box26397_14_gram19_right := by decide +kernel

private def box26397_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram19_left.bind (run row26397Orientation.signs 2 0x64877642))).map Grid.toRows)
private def box26397_14_gram20_run0 : Option (Grid 12) := box26397_14_gram20_run0Rows.map Grid.ofRows
private theorem box26397_14_gram20_run0_eq : (box26397_14_gram19_left.bind (run row26397Orientation.signs 2 0x64877642)) = box26397_14_gram20_run0 := by decide +kernel

private theorem box26397_14_gram20_run : box26397_14_gram19_left.bind (run row26397Orientation.signs 2 0x64877642) = box26397_14_gram20_run0 :=
  box26397_14_gram20_run0_eq

def box26397_14_gram20 : Tree 12 := .close 2 0x64877642
private theorem box26397_14_gram20_checked : box26397_14_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box26397_14_gram20_run (by decide +kernel)

private def box26397_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_14_gram19_right.bind (run row26397Orientation.signs 11 0x70627642704242707420709490629042609496749274))).map Grid.toRows)
private def box26397_14_gram21_run0 : Option (Grid 12) := box26397_14_gram21_run0Rows.map Grid.ofRows
private theorem box26397_14_gram21_run0_eq : (box26397_14_gram19_right.bind (run row26397Orientation.signs 11 0x70627642704242707420709490629042609496749274)) = box26397_14_gram21_run0 := by decide +kernel

private theorem box26397_14_gram21_run : box26397_14_gram19_right.bind (run row26397Orientation.signs 11 0x70627642704242707420709490629042609496749274) = box26397_14_gram21_run0 :=
  box26397_14_gram21_run0_eq

def box26397_14_gram21 : Tree 12 := .close 11 0x70627642704242707420709490629042609496749274
private theorem box26397_14_gram21_checked : box26397_14_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box26397_14_gram21_run (by decide +kernel)

def box26397_14_gram19 : Tree 12 := .split 2 0x70627642 4 7 (-141108673419737) box26397_14_gram20 box26397_14_gram21
private theorem box26397_14_gram19_checked : box26397_14_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram19_run box26397_14_gram19_left_eq box26397_14_gram19_right_eq box26397_14_gram20_checked box26397_14_gram21_checked

def box26397_14_gram13 : Tree 12 := .split 0 0x0 2 4 (-67019078529360) box26397_14_gram14 box26397_14_gram19
private theorem box26397_14_gram13_checked : box26397_14_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram13_run box26397_14_gram13_left_eq box26397_14_gram13_right_eq box26397_14_gram14_checked box26397_14_gram19_checked

def box26397_14_gram11 : Tree 12 := .split 0 0x0 4 7 (-163163454838865) box26397_14_gram12 box26397_14_gram13
private theorem box26397_14_gram11_checked : box26397_14_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_14_gram11_run box26397_14_gram11_left_eq box26397_14_gram11_right_eq box26397_14_gram12_checked box26397_14_gram13_checked

def box26397_14_gram1 : Tree 12 := .split 2 0x75a9a784 2 4 (-105259794800009) box26397_14_gram2 box26397_14_gram11
theorem box26397_14_gram1_checked : box26397_14_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_14_gram1_run box26397_14_gram1_left_eq box26397_14_gram1_right_eq box26397_14_gram2_checked box26397_14_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
