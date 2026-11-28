module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box11.Bounds

/-! # Gram checks for row 26397 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26397_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram0_left.bind (run row26397Orientation.signs 1 0xa784))).map Grid.toRows)
private def box26397_11_gram1_run0 : Option (Grid 12) := box26397_11_gram1_run0Rows.map Grid.ofRows
private theorem box26397_11_gram1_run0_eq : (box26397_11_gram0_left.bind (run row26397Orientation.signs 1 0xa784)) = box26397_11_gram1_run0 := by decide +kernel

private theorem box26397_11_gram1_run : box26397_11_gram0_left.bind (run row26397Orientation.signs 1 0xa784) = box26397_11_gram1_run0 :=
  box26397_11_gram1_run0_eq

private def box26397_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram1_run0 0 0 2 4 (-106254462840907) false).map Grid.toRows)
private def box26397_11_gram1_left : Option (Grid 12) := box26397_11_gram1_leftRows.map Grid.ofRows
private theorem box26397_11_gram1_left_eq : splitChild? row26397Orientation.signs box26397_11_gram1_run0 0 0 2 4 (-106254462840907) false = box26397_11_gram1_left := by decide +kernel

private def box26397_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram1_run0 0 0 2 4 (-106254462840907) true).map Grid.toRows)
private def box26397_11_gram1_right : Option (Grid 12) := box26397_11_gram1_rightRows.map Grid.ofRows
private theorem box26397_11_gram1_right_eq : splitChild? row26397Orientation.signs box26397_11_gram1_run0 0 0 2 4 (-106254462840907) true = box26397_11_gram1_right := by decide +kernel

private def box26397_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram1_left.bind (run row26397Orientation.signs 3 0x924032402140))).map Grid.toRows)
private def box26397_11_gram2_run0 : Option (Grid 12) := box26397_11_gram2_run0Rows.map Grid.ofRows
private theorem box26397_11_gram2_run0_eq : (box26397_11_gram1_left.bind (run row26397Orientation.signs 3 0x924032402140)) = box26397_11_gram2_run0 := by decide +kernel

private theorem box26397_11_gram2_run : box26397_11_gram1_left.bind (run row26397Orientation.signs 3 0x924032402140) = box26397_11_gram2_run0 :=
  box26397_11_gram2_run0_eq

private def box26397_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram2_run0 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box26397_11_gram2_left : Option (Grid 12) := box26397_11_gram2_leftRows.map Grid.ofRows
private theorem box26397_11_gram2_left_eq : splitChild? row26397Orientation.signs box26397_11_gram2_run0 0 0 4 7 (-162539828117555) false = box26397_11_gram2_left := by decide +kernel

private def box26397_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram2_run0 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box26397_11_gram2_right : Option (Grid 12) := box26397_11_gram2_rightRows.map Grid.ofRows
private theorem box26397_11_gram2_right_eq : splitChild? row26397Orientation.signs box26397_11_gram2_run0 0 0 4 7 (-162539828117555) true = box26397_11_gram2_right := by decide +kernel

private def box26397_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram2_left.bind (run row26397Orientation.signs 3 0x74a9a497a784))).map Grid.toRows)
private def box26397_11_gram3_run0 : Option (Grid 12) := box26397_11_gram3_run0Rows.map Grid.ofRows
private theorem box26397_11_gram3_run0_eq : (box26397_11_gram2_left.bind (run row26397Orientation.signs 3 0x74a9a497a784)) = box26397_11_gram3_run0 := by decide +kernel

private theorem box26397_11_gram3_run : box26397_11_gram2_left.bind (run row26397Orientation.signs 3 0x74a9a497a784) = box26397_11_gram3_run0 :=
  box26397_11_gram3_run0_eq

def box26397_11_gram3 : Tree 12 := .close 3 0x74a9a497a784
private theorem box26397_11_gram3_checked : box26397_11_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram3_run (by decide +kernel)

private theorem box26397_11_gram4_run : box26397_11_gram2_right.bind (run row26397Orientation.signs 0 0x0) = box26397_11_gram2_right :=
  run_from_zero row26397Orientation.signs 0 box26397_11_gram2_right

private def box26397_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram2_right 0 0 2 4 (-139520220135409) false).map Grid.toRows)
private def box26397_11_gram4_left : Option (Grid 12) := box26397_11_gram4_leftRows.map Grid.ofRows
private theorem box26397_11_gram4_left_eq : splitChild? row26397Orientation.signs box26397_11_gram2_right 0 0 2 4 (-139520220135409) false = box26397_11_gram4_left := by decide +kernel

private def box26397_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram2_right 0 0 2 4 (-139520220135409) true).map Grid.toRows)
private def box26397_11_gram4_right : Option (Grid 12) := box26397_11_gram4_rightRows.map Grid.ofRows
private theorem box26397_11_gram4_right_eq : splitChild? row26397Orientation.signs box26397_11_gram2_right 0 0 2 4 (-139520220135409) true = box26397_11_gram4_right := by decide +kernel

private def box26397_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_11_gram5_run0 : Option (Grid 12) := box26397_11_gram5_run0Rows.map Grid.ofRows
private theorem box26397_11_gram5_run0_eq : (box26397_11_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_11_gram5_run0 := by decide +kernel

private theorem box26397_11_gram5_run : box26397_11_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_11_gram5_run0 :=
  box26397_11_gram5_run0_eq

def box26397_11_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_11_gram5_checked : box26397_11_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram5_run (by decide +kernel)

private def box26397_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram4_right.bind (run row26397Orientation.signs 8 0x52939132634063949674927471647642))).map Grid.toRows)
private def box26397_11_gram6_run0 : Option (Grid 12) := box26397_11_gram6_run0Rows.map Grid.ofRows
private theorem box26397_11_gram6_run0_eq : (box26397_11_gram4_right.bind (run row26397Orientation.signs 8 0x52939132634063949674927471647642)) = box26397_11_gram6_run0 := by decide +kernel

private theorem box26397_11_gram6_run : box26397_11_gram4_right.bind (run row26397Orientation.signs 8 0x52939132634063949674927471647642) = box26397_11_gram6_run0 :=
  box26397_11_gram6_run0_eq

private def box26397_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram6_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box26397_11_gram6_left : Option (Grid 12) := box26397_11_gram6_leftRows.map Grid.ofRows
private theorem box26397_11_gram6_left_eq : splitChild? row26397Orientation.signs box26397_11_gram6_run0 0 0 4 7 (-139699185165479) false = box26397_11_gram6_left := by decide +kernel

private def box26397_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram6_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box26397_11_gram6_right : Option (Grid 12) := box26397_11_gram6_rightRows.map Grid.ofRows
private theorem box26397_11_gram6_right_eq : splitChild? row26397Orientation.signs box26397_11_gram6_run0 0 0 4 7 (-139699185165479) true = box26397_11_gram6_right := by decide +kernel

private def box26397_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram6_left.bind (run row26397Orientation.signs 32 0xb264b462b27171b8b7a8b4a8b1a7a497b296a1b521b5b9a5b1a5847585a4ba84b26475a3a7935293ba7395739273a14375327132b471329096405410b4a873a854b7a4978475b17571948574736475a3a79352935093ba73904275325432913271328471634075a9b487b3876394329471946094a78475849674927473647642))).map Grid.toRows)
private def box26397_11_gram7_run0 : Option (Grid 12) := box26397_11_gram7_run0Rows.map Grid.ofRows
private theorem box26397_11_gram7_run0_eq : (box26397_11_gram6_left.bind (run row26397Orientation.signs 32 0xb264b462b27171b8b7a8b4a8b1a7a497b296a1b521b5b9a5b1a5847585a4ba84b26475a3a7935293ba7395739273a14375327132b471329096405410b4a873a854b7a4978475b17571948574736475a3a79352935093ba73904275325432913271328471634075a9b487b3876394329471946094a78475849674927473647642)) = box26397_11_gram7_run0 := by decide +kernel

private def box26397_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram7_run0.bind (run row26397Orientation.signs 32 0xb264b462b27171b8b7a8b4a8b1a7a497b296a1b521b5b9a5b1a5847585a4ba84b26475a3a7935293ba7395739273a14375327132b471329096405410b4a873a8))).map Grid.toRows)
private def box26397_11_gram7_run32 : Option (Grid 12) := box26397_11_gram7_run32Rows.map Grid.ofRows
private theorem box26397_11_gram7_run32_eq : (box26397_11_gram7_run0.bind (run row26397Orientation.signs 32 0xb264b462b27171b8b7a8b4a8b1a7a497b296a1b521b5b9a5b1a5847585a4ba84b26475a3a7935293ba7395739273a14375327132b471329096405410b4a873a8)) = box26397_11_gram7_run32 := by decide +kernel

private theorem box26397_11_gram7_run : box26397_11_gram6_left.bind (run row26397Orientation.signs 64 0xb264b462b27171b8b7a8b4a8b1a7a497b296a1b521b5b9a5b1a5847585a4ba84b26475a3a7935293ba7395739273a14375327132b471329096405410b4a873a854b7a4978475b17571948574736475a3a79352935093ba73904275325432913271328471634075a9b487b3876394329471946094a78475849674927473647642) = box26397_11_gram7_run32 :=
  run_from_eq row26397Orientation.signs 32 32 0xb264b462b27171b8b7a8b4a8b1a7a497b296a1b521b5b9a5b1a5847585a4ba84b26475a3a7935293ba7395739273a14375327132b471329096405410b4a873a854b7a4978475b17571948574736475a3a79352935093ba73904275325432913271328471634075a9b487b3876394329471946094a78475849674927473647642 box26397_11_gram7_run0_eq (box26397_11_gram7_run32_eq)

def box26397_11_gram7 : Tree 12 := .close 64 0xb264b462b27171b8b7a8b4a8b1a7a497b296a1b521b5b9a5b1a5847585a4ba84b26475a3a7935293ba7395739273a14375327132b471329096405410b4a873a854b7a4978475b17571948574736475a3a79352935093ba73904275325432913271328471634075a9b487b3876394329471946094a78475849674927473647642
private theorem box26397_11_gram7_checked : box26397_11_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram7_run (by decide +kernel)

private def box26397_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram6_right.bind (run row26397Orientation.signs 26 0x91409174713270947184b4718471b387b16571947184b964736490429132b4718471634063947194609475849674927476428471))).map Grid.toRows)
private def box26397_11_gram8_run0 : Option (Grid 12) := box26397_11_gram8_run0Rows.map Grid.ofRows
private theorem box26397_11_gram8_run0_eq : (box26397_11_gram6_right.bind (run row26397Orientation.signs 26 0x91409174713270947184b4718471b387b16571947184b964736490429132b4718471634063947194609475849674927476428471)) = box26397_11_gram8_run0 := by decide +kernel

private theorem box26397_11_gram8_run : box26397_11_gram6_right.bind (run row26397Orientation.signs 26 0x91409174713270947184b4718471b387b16571947184b964736490429132b4718471634063947194609475849674927476428471) = box26397_11_gram8_run0 :=
  box26397_11_gram8_run0_eq

private def box26397_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram8_run0 0 0 2 4 (-122887341488158) false).map Grid.toRows)
private def box26397_11_gram8_left : Option (Grid 12) := box26397_11_gram8_leftRows.map Grid.ofRows
private theorem box26397_11_gram8_left_eq : splitChild? row26397Orientation.signs box26397_11_gram8_run0 0 0 2 4 (-122887341488158) false = box26397_11_gram8_left := by decide +kernel

private def box26397_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram8_run0 0 0 2 4 (-122887341488158) true).map Grid.toRows)
private def box26397_11_gram8_right : Option (Grid 12) := box26397_11_gram8_rightRows.map Grid.ofRows
private theorem box26397_11_gram8_right_eq : splitChild? row26397Orientation.signs box26397_11_gram8_run0 0 0 2 4 (-122887341488158) true = box26397_11_gram8_right := by decide +kernel

private def box26397_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram8_left.bind (run row26397Orientation.signs 32 0x74b9b476b9a5b462b781b27195405410ba97b9a5b1755094ba73904275327132b3217321b9609540541075943294219460949674927473645293b0935093b962764290425432b271924032402140))).map Grid.toRows)
private def box26397_11_gram9_run0 : Option (Grid 12) := box26397_11_gram9_run0Rows.map Grid.ofRows
private theorem box26397_11_gram9_run0_eq : (box26397_11_gram8_left.bind (run row26397Orientation.signs 32 0x74b9b476b9a5b462b781b27195405410ba97b9a5b1755094ba73904275327132b3217321b9609540541075943294219460949674927473645293b0935093b962764290425432b271924032402140)) = box26397_11_gram9_run0 := by decide +kernel

private def box26397_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram9_run0.bind (run row26397Orientation.signs 7 0x74b9b476b9a5b462b781b2719540))).map Grid.toRows)
private def box26397_11_gram9_run32 : Option (Grid 12) := box26397_11_gram9_run32Rows.map Grid.ofRows
private theorem box26397_11_gram9_run32_eq : (box26397_11_gram9_run0.bind (run row26397Orientation.signs 7 0x74b9b476b9a5b462b781b2719540)) = box26397_11_gram9_run32 := by decide +kernel

private theorem box26397_11_gram9_run : box26397_11_gram8_left.bind (run row26397Orientation.signs 39 0x74b9b476b9a5b462b781b27195405410ba97b9a5b1755094ba73904275327132b3217321b9609540541075943294219460949674927473645293b0935093b962764290425432b271924032402140) = box26397_11_gram9_run32 :=
  run_from_eq row26397Orientation.signs 32 7 0x74b9b476b9a5b462b781b27195405410ba97b9a5b1755094ba73904275327132b3217321b9609540541075943294219460949674927473645293b0935093b962764290425432b271924032402140 box26397_11_gram9_run0_eq (box26397_11_gram9_run32_eq)

def box26397_11_gram9 : Tree 12 := .close 39 0x74b9b476b9a5b462b781b27195405410ba97b9a5b1755094ba73904275327132b3217321b9609540541075943294219460949674927473645293b0935093b962764290425432b271924032402140
private theorem box26397_11_gram9_checked : box26397_11_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram9_run (by decide +kernel)

private def box26397_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram8_right.bind (run row26397Orientation.signs 32 0xb096b07676b490b4b7949674b764b0647642b04174b9b497b476b9a5ba739532b960b460324032107364a7935293b083807390426042634021403210b3872194967492747364607276427042))).map Grid.toRows)
private def box26397_11_gram10_run0 : Option (Grid 12) := box26397_11_gram10_run0Rows.map Grid.ofRows
private theorem box26397_11_gram10_run0_eq : (box26397_11_gram8_right.bind (run row26397Orientation.signs 32 0xb096b07676b490b4b7949674b764b0647642b04174b9b497b476b9a5ba739532b960b460324032107364a7935293b083807390426042634021403210b3872194967492747364607276427042)) = box26397_11_gram10_run0 := by decide +kernel

private def box26397_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram10_run0.bind (run row26397Orientation.signs 6 0xb096b07676b490b4b7949674))).map Grid.toRows)
private def box26397_11_gram10_run32 : Option (Grid 12) := box26397_11_gram10_run32Rows.map Grid.ofRows
private theorem box26397_11_gram10_run32_eq : (box26397_11_gram10_run0.bind (run row26397Orientation.signs 6 0xb096b07676b490b4b7949674)) = box26397_11_gram10_run32 := by decide +kernel

private theorem box26397_11_gram10_run : box26397_11_gram8_right.bind (run row26397Orientation.signs 38 0xb096b07676b490b4b7949674b764b0647642b04174b9b497b476b9a5ba739532b960b460324032107364a7935293b083807390426042634021403210b3872194967492747364607276427042) = box26397_11_gram10_run32 :=
  run_from_eq row26397Orientation.signs 32 6 0xb096b07676b490b4b7949674b764b0647642b04174b9b497b476b9a5ba739532b960b460324032107364a7935293b083807390426042634021403210b3872194967492747364607276427042 box26397_11_gram10_run0_eq (box26397_11_gram10_run32_eq)

def box26397_11_gram10 : Tree 12 := .close 38 0xb096b07676b490b4b7949674b764b0647642b04174b9b497b476b9a5ba739532b960b460324032107364a7935293b083807390426042634021403210b3872194967492747364607276427042
private theorem box26397_11_gram10_checked : box26397_11_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram10_run (by decide +kernel)

def box26397_11_gram8 : Tree 12 := .split 26 0x91409174713270947184b4718471b387b16571947184b964736490429132b4718471634063947194609475849674927476428471 2 4 (-122887341488158) box26397_11_gram9 box26397_11_gram10
private theorem box26397_11_gram8_checked : box26397_11_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram8_run box26397_11_gram8_left_eq box26397_11_gram8_right_eq box26397_11_gram9_checked box26397_11_gram10_checked

def box26397_11_gram6 : Tree 12 := .split 8 0x52939132634063949674927471647642 4 7 (-139699185165479) box26397_11_gram7 box26397_11_gram8
private theorem box26397_11_gram6_checked : box26397_11_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram6_run box26397_11_gram6_left_eq box26397_11_gram6_right_eq box26397_11_gram7_checked box26397_11_gram8_checked

def box26397_11_gram4 : Tree 12 := .split 0 0x0 2 4 (-139520220135409) box26397_11_gram5 box26397_11_gram6
private theorem box26397_11_gram4_checked : box26397_11_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram4_run box26397_11_gram4_left_eq box26397_11_gram4_right_eq box26397_11_gram5_checked box26397_11_gram6_checked

def box26397_11_gram2 : Tree 12 := .split 3 0x924032402140 4 7 (-162539828117555) box26397_11_gram3 box26397_11_gram4
private theorem box26397_11_gram2_checked : box26397_11_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram2_run box26397_11_gram2_left_eq box26397_11_gram2_right_eq box26397_11_gram3_checked box26397_11_gram4_checked

private theorem box26397_11_gram11_run : box26397_11_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_11_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_11_gram1_right

private def box26397_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram1_right 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box26397_11_gram11_left : Option (Grid 12) := box26397_11_gram11_leftRows.map Grid.ofRows
private theorem box26397_11_gram11_left_eq : splitChild? row26397Orientation.signs box26397_11_gram1_right 0 0 4 7 (-162539828117555) false = box26397_11_gram11_left := by decide +kernel

private def box26397_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram1_right 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box26397_11_gram11_right : Option (Grid 12) := box26397_11_gram11_rightRows.map Grid.ofRows
private theorem box26397_11_gram11_right_eq : splitChild? row26397Orientation.signs box26397_11_gram1_right 0 0 4 7 (-162539828117555) true = box26397_11_gram11_right := by decide +kernel

private def box26397_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram11_left.bind (run row26397Orientation.signs 3 0x74a9a497a784))).map Grid.toRows)
private def box26397_11_gram12_run0 : Option (Grid 12) := box26397_11_gram12_run0Rows.map Grid.ofRows
private theorem box26397_11_gram12_run0_eq : (box26397_11_gram11_left.bind (run row26397Orientation.signs 3 0x74a9a497a784)) = box26397_11_gram12_run0 := by decide +kernel

private theorem box26397_11_gram12_run : box26397_11_gram11_left.bind (run row26397Orientation.signs 3 0x74a9a497a784) = box26397_11_gram12_run0 :=
  box26397_11_gram12_run0_eq

def box26397_11_gram12 : Tree 12 := .close 3 0x74a9a497a784
private theorem box26397_11_gram12_checked : box26397_11_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram12_run (by decide +kernel)

private theorem box26397_11_gram13_run : box26397_11_gram11_right.bind (run row26397Orientation.signs 0 0x0) = box26397_11_gram11_right :=
  run_from_zero row26397Orientation.signs 0 box26397_11_gram11_right

private def box26397_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram11_right 0 0 2 4 (-65875216623003) false).map Grid.toRows)
private def box26397_11_gram13_left : Option (Grid 12) := box26397_11_gram13_leftRows.map Grid.ofRows
private theorem box26397_11_gram13_left_eq : splitChild? row26397Orientation.signs box26397_11_gram11_right 0 0 2 4 (-65875216623003) false = box26397_11_gram13_left := by decide +kernel

private def box26397_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram11_right 0 0 2 4 (-65875216623003) true).map Grid.toRows)
private def box26397_11_gram13_right : Option (Grid 12) := box26397_11_gram13_rightRows.map Grid.ofRows
private theorem box26397_11_gram13_right_eq : splitChild? row26397Orientation.signs box26397_11_gram11_right 0 0 2 4 (-65875216623003) true = box26397_11_gram13_right := by decide +kernel

private theorem box26397_11_gram14_run : box26397_11_gram13_left.bind (run row26397Orientation.signs 0 0x0) = box26397_11_gram13_left :=
  run_from_zero row26397Orientation.signs 0 box26397_11_gram13_left

private def box26397_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram13_left 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box26397_11_gram14_left : Option (Grid 12) := box26397_11_gram14_leftRows.map Grid.ofRows
private theorem box26397_11_gram14_left_eq : splitChild? row26397Orientation.signs box26397_11_gram13_left 0 0 4 7 (-139699185165479) false = box26397_11_gram14_left := by decide +kernel

private def box26397_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram13_left 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box26397_11_gram14_right : Option (Grid 12) := box26397_11_gram14_rightRows.map Grid.ofRows
private theorem box26397_11_gram14_right_eq : splitChild? row26397Orientation.signs box26397_11_gram13_left 0 0 4 7 (-139699185165479) true = box26397_11_gram14_right := by decide +kernel

private def box26397_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram14_left.bind (run row26397Orientation.signs 32 0xa0b6a0b460b4b0a4b064a0546072703250b1b041b460a640b4a8847585a43264b0647593b083ba73a0438043b041a041b4a873a854b7b4a7b3a7a497ba8584757584857475a3a7937364b47184716340631071947184607270429132847132902160a69471947094a1439042913275a954a9a49732946094a784967492747642))).map Grid.toRows)
private def box26397_11_gram15_run0 : Option (Grid 12) := box26397_11_gram15_run0Rows.map Grid.ofRows
private theorem box26397_11_gram15_run0_eq : (box26397_11_gram14_left.bind (run row26397Orientation.signs 32 0xa0b6a0b460b4b0a4b064a0546072703250b1b041b460a640b4a8847585a43264b0647593b083ba73a0438043b041a041b4a873a854b7b4a7b3a7a497ba8584757584857475a3a7937364b47184716340631071947184607270429132847132902160a69471947094a1439042913275a954a9a49732946094a784967492747642)) = box26397_11_gram15_run0 := by decide +kernel

private def box26397_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram15_run0.bind (run row26397Orientation.signs 32 0xa0b6a0b460b4b0a4b064a0546072703250b1b041b460a640b4a8847585a43264b0647593b083ba73a0438043b041a041b4a873a854b7b4a7b3a7a497ba858475))).map Grid.toRows)
private def box26397_11_gram15_run32 : Option (Grid 12) := box26397_11_gram15_run32Rows.map Grid.ofRows
private theorem box26397_11_gram15_run32_eq : (box26397_11_gram15_run0.bind (run row26397Orientation.signs 32 0xa0b6a0b460b4b0a4b064a0546072703250b1b041b460a640b4a8847585a43264b0647593b083ba73a0438043b041a041b4a873a854b7b4a7b3a7a497ba858475)) = box26397_11_gram15_run32 := by decide +kernel

private theorem box26397_11_gram15_run : box26397_11_gram14_left.bind (run row26397Orientation.signs 64 0xa0b6a0b460b4b0a4b064a0546072703250b1b041b460a640b4a8847585a43264b0647593b083ba73a0438043b041a041b4a873a854b7b4a7b3a7a497ba8584757584857475a3a7937364b47184716340631071947184607270429132847132902160a69471947094a1439042913275a954a9a49732946094a784967492747642) = box26397_11_gram15_run32 :=
  run_from_eq row26397Orientation.signs 32 32 0xa0b6a0b460b4b0a4b064a0546072703250b1b041b460a640b4a8847585a43264b0647593b083ba73a0438043b041a041b4a873a854b7b4a7b3a7a497ba8584757584857475a3a7937364b47184716340631071947184607270429132847132902160a69471947094a1439042913275a954a9a49732946094a784967492747642 box26397_11_gram15_run0_eq (box26397_11_gram15_run32_eq)

def box26397_11_gram15 : Tree 12 := .close 64 0xa0b6a0b460b4b0a4b064a0546072703250b1b041b460a640b4a8847585a43264b0647593b083ba73a0438043b041a041b4a873a854b7b4a7b3a7a497ba8584757584857475a3a7937364b47184716340631071947184607270429132847132902160a69471947094a1439042913275a954a9a49732946094a784967492747642
private theorem box26397_11_gram15_checked : box26397_11_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram15_run (by decide +kernel)

private def box26397_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram14_right.bind (run row26397Orientation.signs 6 0x709491649042967492747642))).map Grid.toRows)
private def box26397_11_gram16_run0 : Option (Grid 12) := box26397_11_gram16_run0Rows.map Grid.ofRows
private theorem box26397_11_gram16_run0_eq : (box26397_11_gram14_right.bind (run row26397Orientation.signs 6 0x709491649042967492747642)) = box26397_11_gram16_run0 := by decide +kernel

private theorem box26397_11_gram16_run : box26397_11_gram14_right.bind (run row26397Orientation.signs 6 0x709491649042967492747642) = box26397_11_gram16_run0 :=
  box26397_11_gram16_run0_eq

private def box26397_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram16_run0 0 0 2 4 (-86064839731955) false).map Grid.toRows)
private def box26397_11_gram16_left : Option (Grid 12) := box26397_11_gram16_leftRows.map Grid.ofRows
private theorem box26397_11_gram16_left_eq : splitChild? row26397Orientation.signs box26397_11_gram16_run0 0 0 2 4 (-86064839731955) false = box26397_11_gram16_left := by decide +kernel

private def box26397_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram16_run0 0 0 2 4 (-86064839731955) true).map Grid.toRows)
private def box26397_11_gram16_right : Option (Grid 12) := box26397_11_gram16_rightRows.map Grid.ofRows
private theorem box26397_11_gram16_right_eq : splitChild? row26397Orientation.signs box26397_11_gram16_run0 0 0 2 4 (-86064839731955) true = box26397_11_gram16_right := by decide +kernel

private def box26397_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram16_left.bind (run row26397Orientation.signs 32 0xb960964090b6b9a5b064b08380739532b051502121303210ba97b497b387b9a5b9745293ba739532b960b460324021402194b964736432646042b471916071609640634071406140631096749274b0746072764290427042))).map Grid.toRows)
private def box26397_11_gram17_run0 : Option (Grid 12) := box26397_11_gram17_run0Rows.map Grid.ofRows
private theorem box26397_11_gram17_run0_eq : (box26397_11_gram16_left.bind (run row26397Orientation.signs 32 0xb960964090b6b9a5b064b08380739532b051502121303210ba97b497b387b9a5b9745293ba739532b960b460324021402194b964736432646042b471916071609640634071406140631096749274b0746072764290427042)) = box26397_11_gram17_run0 := by decide +kernel

private def box26397_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram17_run0.bind (run row26397Orientation.signs 12 0xb960964090b6b9a5b064b08380739532b051502121303210))).map Grid.toRows)
private def box26397_11_gram17_run32 : Option (Grid 12) := box26397_11_gram17_run32Rows.map Grid.ofRows
private theorem box26397_11_gram17_run32_eq : (box26397_11_gram17_run0.bind (run row26397Orientation.signs 12 0xb960964090b6b9a5b064b08380739532b051502121303210)) = box26397_11_gram17_run32 := by decide +kernel

private theorem box26397_11_gram17_run : box26397_11_gram16_left.bind (run row26397Orientation.signs 44 0xb960964090b6b9a5b064b08380739532b051502121303210ba97b497b387b9a5b9745293ba739532b960b460324021402194b964736432646042b471916071609640634071406140631096749274b0746072764290427042) = box26397_11_gram17_run32 :=
  run_from_eq row26397Orientation.signs 32 12 0xb960964090b6b9a5b064b08380739532b051502121303210ba97b497b387b9a5b9745293ba739532b960b460324021402194b964736432646042b471916071609640634071406140631096749274b0746072764290427042 box26397_11_gram17_run0_eq (box26397_11_gram17_run32_eq)

def box26397_11_gram17 : Tree 12 := .close 44 0xb960964090b6b9a5b064b08380739532b051502121303210ba97b497b387b9a5b9745293ba739532b960b460324021402194b964736432646042b471916071609640634071406140631096749274b0746072764290427042
private theorem box26397_11_gram17_checked : box26397_11_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram17_run (by decide +kernel)

private def box26397_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram16_right.bind (run row26397Orientation.signs 3 0x312021402194))).map Grid.toRows)
private def box26397_11_gram18_run0 : Option (Grid 12) := box26397_11_gram18_run0Rows.map Grid.ofRows
private theorem box26397_11_gram18_run0_eq : (box26397_11_gram16_right.bind (run row26397Orientation.signs 3 0x312021402194)) = box26397_11_gram18_run0 := by decide +kernel

private theorem box26397_11_gram18_run : box26397_11_gram16_right.bind (run row26397Orientation.signs 3 0x312021402194) = box26397_11_gram18_run0 :=
  box26397_11_gram18_run0_eq

def box26397_11_gram18 : Tree 12 := .close 3 0x312021402194
private theorem box26397_11_gram18_checked : box26397_11_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram18_run (by decide +kernel)

def box26397_11_gram16 : Tree 12 := .split 6 0x709491649042967492747642 2 4 (-86064839731955) box26397_11_gram17 box26397_11_gram18
private theorem box26397_11_gram16_checked : box26397_11_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram16_run box26397_11_gram16_left_eq box26397_11_gram16_right_eq box26397_11_gram17_checked box26397_11_gram18_checked

def box26397_11_gram14 : Tree 12 := .split 0 0x0 4 7 (-139699185165479) box26397_11_gram15 box26397_11_gram16
private theorem box26397_11_gram14_checked : box26397_11_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram14_run box26397_11_gram14_left_eq box26397_11_gram14_right_eq box26397_11_gram15_checked box26397_11_gram16_checked

private def box26397_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram13_right.bind (run row26397Orientation.signs 5 0x96409042927470627642))).map Grid.toRows)
private def box26397_11_gram19_run0 : Option (Grid 12) := box26397_11_gram19_run0Rows.map Grid.ofRows
private theorem box26397_11_gram19_run0_eq : (box26397_11_gram13_right.bind (run row26397Orientation.signs 5 0x96409042927470627642)) = box26397_11_gram19_run0 := by decide +kernel

private theorem box26397_11_gram19_run : box26397_11_gram13_right.bind (run row26397Orientation.signs 5 0x96409042927470627642) = box26397_11_gram19_run0 :=
  box26397_11_gram19_run0_eq

private def box26397_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram19_run0 0 0 4 7 (-139699185165479) false).map Grid.toRows)
private def box26397_11_gram19_left : Option (Grid 12) := box26397_11_gram19_leftRows.map Grid.ofRows
private theorem box26397_11_gram19_left_eq : splitChild? row26397Orientation.signs box26397_11_gram19_run0 0 0 4 7 (-139699185165479) false = box26397_11_gram19_left := by decide +kernel

private def box26397_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_11_gram19_run0 0 0 4 7 (-139699185165479) true).map Grid.toRows)
private def box26397_11_gram19_right : Option (Grid 12) := box26397_11_gram19_rightRows.map Grid.ofRows
private theorem box26397_11_gram19_right_eq : splitChild? row26397Orientation.signs box26397_11_gram19_run0 0 0 4 7 (-139699185165479) true = box26397_11_gram19_right := by decide +kernel

private def box26397_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram19_left.bind (run row26397Orientation.signs 11 0x90749062904270427094609496749274907270627642))).map Grid.toRows)
private def box26397_11_gram20_run0 : Option (Grid 12) := box26397_11_gram20_run0Rows.map Grid.ofRows
private theorem box26397_11_gram20_run0_eq : (box26397_11_gram19_left.bind (run row26397Orientation.signs 11 0x90749062904270427094609496749274907270627642)) = box26397_11_gram20_run0 := by decide +kernel

private theorem box26397_11_gram20_run : box26397_11_gram19_left.bind (run row26397Orientation.signs 11 0x90749062904270427094609496749274907270627642) = box26397_11_gram20_run0 :=
  box26397_11_gram20_run0_eq

def box26397_11_gram20 : Tree 12 := .close 11 0x90749062904270427094609496749274907270627642
private theorem box26397_11_gram20_checked : box26397_11_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box26397_11_gram20_run (by decide +kernel)

private def box26397_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_11_gram19_right.bind (run row26397Orientation.signs 8 0x72407420709490629042609496749274))).map Grid.toRows)
private def box26397_11_gram21_run0 : Option (Grid 12) := box26397_11_gram21_run0Rows.map Grid.ofRows
private theorem box26397_11_gram21_run0_eq : (box26397_11_gram19_right.bind (run row26397Orientation.signs 8 0x72407420709490629042609496749274)) = box26397_11_gram21_run0 := by decide +kernel

private theorem box26397_11_gram21_run : box26397_11_gram19_right.bind (run row26397Orientation.signs 8 0x72407420709490629042609496749274) = box26397_11_gram21_run0 :=
  box26397_11_gram21_run0_eq

def box26397_11_gram21 : Tree 12 := .close 8 0x72407420709490629042609496749274
private theorem box26397_11_gram21_checked : box26397_11_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box26397_11_gram21_run (by decide +kernel)

def box26397_11_gram19 : Tree 12 := .split 5 0x96409042927470627642 4 7 (-139699185165479) box26397_11_gram20 box26397_11_gram21
private theorem box26397_11_gram19_checked : box26397_11_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram19_run box26397_11_gram19_left_eq box26397_11_gram19_right_eq box26397_11_gram20_checked box26397_11_gram21_checked

def box26397_11_gram13 : Tree 12 := .split 0 0x0 2 4 (-65875216623003) box26397_11_gram14 box26397_11_gram19
private theorem box26397_11_gram13_checked : box26397_11_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram13_run box26397_11_gram13_left_eq box26397_11_gram13_right_eq box26397_11_gram14_checked box26397_11_gram19_checked

def box26397_11_gram11 : Tree 12 := .split 0 0x0 4 7 (-162539828117555) box26397_11_gram12 box26397_11_gram13
private theorem box26397_11_gram11_checked : box26397_11_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_11_gram11_run box26397_11_gram11_left_eq box26397_11_gram11_right_eq box26397_11_gram12_checked box26397_11_gram13_checked

def box26397_11_gram1 : Tree 12 := .split 1 0xa784 2 4 (-106254462840907) box26397_11_gram2 box26397_11_gram11
theorem box26397_11_gram1_checked : box26397_11_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_11_gram1_run box26397_11_gram1_left_eq box26397_11_gram1_right_eq box26397_11_gram2_checked box26397_11_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
