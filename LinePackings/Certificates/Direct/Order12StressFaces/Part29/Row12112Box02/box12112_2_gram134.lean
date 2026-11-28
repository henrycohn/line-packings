module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_2_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram133_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_2_gram134_run0 : Option (Grid 12) := box12112_2_gram134_run0Rows.map Grid.ofRows
private theorem box12112_2_gram134_run0_eq : (box12112_2_gram133_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_2_gram134_run0 := by decide +kernel

private theorem box12112_2_gram134_run : box12112_2_gram133_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_2_gram134_run0 :=
  box12112_2_gram134_run0_eq

private def box12112_2_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram134_run0 0 0 3 6 (-14002409233223) false).map Grid.toRows)
private def box12112_2_gram134_left : Option (Grid 12) := box12112_2_gram134_leftRows.map Grid.ofRows
private theorem box12112_2_gram134_left_eq : splitChild? row12112Orientation.signs box12112_2_gram134_run0 0 0 3 6 (-14002409233223) false = box12112_2_gram134_left := by decide +kernel

private def box12112_2_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram134_run0 0 0 3 6 (-14002409233223) true).map Grid.toRows)
private def box12112_2_gram134_right : Option (Grid 12) := box12112_2_gram134_rightRows.map Grid.ofRows
private theorem box12112_2_gram134_right_eq : splitChild? row12112Orientation.signs box12112_2_gram134_run0 0 0 3 6 (-14002409233223) true = box12112_2_gram134_right := by decide +kernel

private def box12112_2_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram134_left.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_2_gram135_run0 : Option (Grid 12) := box12112_2_gram135_run0Rows.map Grid.ofRows
private theorem box12112_2_gram135_run0_eq : (box12112_2_gram134_left.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_2_gram135_run0 := by decide +kernel

private theorem box12112_2_gram135_run : box12112_2_gram134_left.bind (run row12112Orientation.signs 2 0x65326132) = box12112_2_gram135_run0 :=
  box12112_2_gram135_run0_eq

private def box12112_2_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram135_run0 0 0 2 8 (-133219048460435) false).map Grid.toRows)
private def box12112_2_gram135_left : Option (Grid 12) := box12112_2_gram135_leftRows.map Grid.ofRows
private theorem box12112_2_gram135_left_eq : splitChild? row12112Orientation.signs box12112_2_gram135_run0 0 0 2 8 (-133219048460435) false = box12112_2_gram135_left := by decide +kernel

private def box12112_2_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram135_run0 0 0 2 8 (-133219048460435) true).map Grid.toRows)
private def box12112_2_gram135_right : Option (Grid 12) := box12112_2_gram135_rightRows.map Grid.ofRows
private theorem box12112_2_gram135_right_eq : splitChild? row12112Orientation.signs box12112_2_gram135_run0 0 0 2 8 (-133219048460435) true = box12112_2_gram135_right := by decide +kernel

private def box12112_2_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram135_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_2_gram136_run0 : Option (Grid 12) := box12112_2_gram136_run0Rows.map Grid.ofRows
private theorem box12112_2_gram136_run0_eq : (box12112_2_gram135_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_2_gram136_run0 := by decide +kernel

private theorem box12112_2_gram136_run : box12112_2_gram135_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_2_gram136_run0 :=
  box12112_2_gram136_run0_eq

private def box12112_2_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram136_run0 0 0 2 3 (30344089542951) false).map Grid.toRows)
private def box12112_2_gram136_left : Option (Grid 12) := box12112_2_gram136_leftRows.map Grid.ofRows
private theorem box12112_2_gram136_left_eq : splitChild? row12112Orientation.signs box12112_2_gram136_run0 0 0 2 3 (30344089542951) false = box12112_2_gram136_left := by decide +kernel

private def box12112_2_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram136_run0 0 0 2 3 (30344089542951) true).map Grid.toRows)
private def box12112_2_gram136_right : Option (Grid 12) := box12112_2_gram136_rightRows.map Grid.ofRows
private theorem box12112_2_gram136_right_eq : splitChild? row12112Orientation.signs box12112_2_gram136_run0 0 0 2 3 (30344089542951) true = box12112_2_gram136_right := by decide +kernel

private def box12112_2_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram136_left.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a132a341a3b542a543b2a352a152425154baa2b8a3b6a8b5b873b263b372b832b532b432425154bab263b372b532b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130))).map Grid.toRows)
private def box12112_2_gram137_run0 : Option (Grid 12) := box12112_2_gram137_run0Rows.map Grid.ofRows
private theorem box12112_2_gram137_run0_eq : (box12112_2_gram136_left.bind (run row12112Orientation.signs 32 0x51bab1a4b432b132a132a341a3b542a543b2a352a152425154baa2b8a3b6a8b5b873b263b372b832b532b432425154bab263b372b532b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130)) = box12112_2_gram137_run0 := by decide +kernel

private def box12112_2_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram137_run0.bind (run row12112Orientation.signs 14 0x51bab1a4b432b132a132a341a3b542a543b2a352a152425154baa2b8))).map Grid.toRows)
private def box12112_2_gram137_run32 : Option (Grid 12) := box12112_2_gram137_run32Rows.map Grid.ofRows
private theorem box12112_2_gram137_run32_eq : (box12112_2_gram137_run0.bind (run row12112Orientation.signs 14 0x51bab1a4b432b132a132a341a3b542a543b2a352a152425154baa2b8)) = box12112_2_gram137_run32 := by decide +kernel

private theorem box12112_2_gram137_run : box12112_2_gram136_left.bind (run row12112Orientation.signs 46 0x51bab1a4b432b132a132a341a3b542a543b2a352a152425154baa2b8a3b6a8b5b873b263b372b832b532b432425154bab263b372b532b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130) = box12112_2_gram137_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x51bab1a4b432b132a132a341a3b542a543b2a352a152425154baa2b8a3b6a8b5b873b263b372b832b532b432425154bab263b372b532b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130 box12112_2_gram137_run0_eq (box12112_2_gram137_run32_eq)

def box12112_2_gram137 : Tree 12 := .close 46 0x51bab1a4b432b132a132a341a3b542a543b2a352a152425154baa2b8a3b6a8b5b873b263b372b832b532b432425154bab263b372b532b263b372b263b372b276b1657683728372638632513242107683516351628652653261322130
private theorem box12112_2_gram137_checked : box12112_2_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram136_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram137_run (by decide +kernel)

private def box12112_2_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram136_right.bind (run row12112Orientation.signs 20 0x72857532728575327285753272855032752172837263516350635162865265328132513260322130))).map Grid.toRows)
private def box12112_2_gram138_run0 : Option (Grid 12) := box12112_2_gram138_run0Rows.map Grid.ofRows
private theorem box12112_2_gram138_run0_eq : (box12112_2_gram136_right.bind (run row12112Orientation.signs 20 0x72857532728575327285753272855032752172837263516350635162865265328132513260322130)) = box12112_2_gram138_run0 := by decide +kernel

private theorem box12112_2_gram138_run : box12112_2_gram136_right.bind (run row12112Orientation.signs 20 0x72857532728575327285753272855032752172837263516350635162865265328132513260322130) = box12112_2_gram138_run0 :=
  box12112_2_gram138_run0_eq

private def box12112_2_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram138_run0 0 0 3 6 (-26132656246120) false).map Grid.toRows)
private def box12112_2_gram138_left : Option (Grid 12) := box12112_2_gram138_leftRows.map Grid.ofRows
private theorem box12112_2_gram138_left_eq : splitChild? row12112Orientation.signs box12112_2_gram138_run0 0 0 3 6 (-26132656246120) false = box12112_2_gram138_left := by decide +kernel

private def box12112_2_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram138_run0 0 0 3 6 (-26132656246120) true).map Grid.toRows)
private def box12112_2_gram138_right : Option (Grid 12) := box12112_2_gram138_rightRows.map Grid.ofRows
private theorem box12112_2_gram138_right_eq : splitChild? row12112Orientation.signs box12112_2_gram138_run0 0 0 3 6 (-26132656246120) true = box12112_2_gram138_right := by decide +kernel

private def box12112_2_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram138_left.bind (run row12112Orientation.signs 10 0x9071b16591839263936290626532703260329271))).map Grid.toRows)
private def box12112_2_gram139_run0 : Option (Grid 12) := box12112_2_gram139_run0Rows.map Grid.ofRows
private theorem box12112_2_gram139_run0_eq : (box12112_2_gram138_left.bind (run row12112Orientation.signs 10 0x9071b16591839263936290626532703260329271)) = box12112_2_gram139_run0 := by decide +kernel

private theorem box12112_2_gram139_run : box12112_2_gram138_left.bind (run row12112Orientation.signs 10 0x9071b16591839263936290626532703260329271) = box12112_2_gram139_run0 :=
  box12112_2_gram139_run0_eq

private def box12112_2_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram139_run0 0 0 2 8 (-145072879883515) false).map Grid.toRows)
private def box12112_2_gram139_left : Option (Grid 12) := box12112_2_gram139_leftRows.map Grid.ofRows
private theorem box12112_2_gram139_left_eq : splitChild? row12112Orientation.signs box12112_2_gram139_run0 0 0 2 8 (-145072879883515) false = box12112_2_gram139_left := by decide +kernel

private def box12112_2_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram139_run0 0 0 2 8 (-145072879883515) true).map Grid.toRows)
private def box12112_2_gram139_right : Option (Grid 12) := box12112_2_gram139_rightRows.map Grid.ofRows
private theorem box12112_2_gram139_right_eq : splitChild? row12112Orientation.signs box12112_2_gram139_run0 0 0 2 8 (-145072879883515) true = box12112_2_gram139_right := by decide +kernel

private def box12112_2_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram139_left.bind (run row12112Orientation.signs 17 0x92869285956386926582956293628632829692868690906586929582508280528632))).map Grid.toRows)
private def box12112_2_gram140_run0 : Option (Grid 12) := box12112_2_gram140_run0Rows.map Grid.ofRows
private theorem box12112_2_gram140_run0_eq : (box12112_2_gram139_left.bind (run row12112Orientation.signs 17 0x92869285956386926582956293628632829692868690906586929582508280528632)) = box12112_2_gram140_run0 := by decide +kernel

private theorem box12112_2_gram140_run : box12112_2_gram139_left.bind (run row12112Orientation.signs 17 0x92869285956386926582956293628632829692868690906586929582508280528632) = box12112_2_gram140_run0 :=
  box12112_2_gram140_run0_eq

def box12112_2_gram140 : Tree 12 := .close 17 0x92869285956386926582956293628632829692868690906586929582508280528632
private theorem box12112_2_gram140_checked : box12112_2_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram139_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram140_run (by decide +kernel)

private def box12112_2_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram139_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b263b3729172713251329286b276768372838632))).map Grid.toRows)
private def box12112_2_gram141_run0 : Option (Grid 12) := box12112_2_gram141_run0Rows.map Grid.ofRows
private theorem box12112_2_gram141_run0_eq : (box12112_2_gram139_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b263b3729172713251329286b276768372838632)) = box12112_2_gram141_run0 := by decide +kernel

private theorem box12112_2_gram141_run : box12112_2_gram139_right.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b563b263b3729172713251329286b276768372838632) = box12112_2_gram141_run0 :=
  box12112_2_gram141_run0_eq

def box12112_2_gram141 : Tree 12 := .close 14 0x21b7b1a5a194b563b263b3729172713251329286b276768372838632
private theorem box12112_2_gram141_checked : box12112_2_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram139_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram141_run (by decide +kernel)

def box12112_2_gram139 : Tree 12 := .split 10 0x9071b16591839263936290626532703260329271 2 8 (-145072879883515) box12112_2_gram140 box12112_2_gram141
private theorem box12112_2_gram139_checked : box12112_2_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram138_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram139_run box12112_2_gram139_left_eq box12112_2_gram139_right_eq box12112_2_gram140_checked box12112_2_gram141_checked

private def box12112_2_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram138_right.bind (run row12112Orientation.signs 12 0x927190719183936290628652653271326132703260329271))).map Grid.toRows)
private def box12112_2_gram142_run0 : Option (Grid 12) := box12112_2_gram142_run0Rows.map Grid.ofRows
private theorem box12112_2_gram142_run0_eq : (box12112_2_gram138_right.bind (run row12112Orientation.signs 12 0x927190719183936290628652653271326132703260329271)) = box12112_2_gram142_run0 := by decide +kernel

private theorem box12112_2_gram142_run : box12112_2_gram138_right.bind (run row12112Orientation.signs 12 0x927190719183936290628652653271326132703260329271) = box12112_2_gram142_run0 :=
  box12112_2_gram142_run0_eq

private def box12112_2_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram142_run0 0 0 2 8 (-145072879883515) false).map Grid.toRows)
private def box12112_2_gram142_left : Option (Grid 12) := box12112_2_gram142_leftRows.map Grid.ofRows
private theorem box12112_2_gram142_left_eq : splitChild? row12112Orientation.signs box12112_2_gram142_run0 0 0 2 8 (-145072879883515) false = box12112_2_gram142_left := by decide +kernel

private def box12112_2_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram142_run0 0 0 2 8 (-145072879883515) true).map Grid.toRows)
private def box12112_2_gram142_right : Option (Grid 12) := box12112_2_gram142_rightRows.map Grid.ofRows
private theorem box12112_2_gram142_right_eq : splitChild? row12112Orientation.signs box12112_2_gram142_run0 0 0 2 8 (-145072879883515) true = box12112_2_gram142_right := by decide +kernel

private def box12112_2_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram142_left.bind (run row12112Orientation.signs 32 0x84626481428184618641869084904290648061988196908691839362849190718690928690658193918395829362703292719071403186909286728575327132703243919071869090657283918395825082805286328132))).map Grid.toRows)
private def box12112_2_gram143_run0 : Option (Grid 12) := box12112_2_gram143_run0Rows.map Grid.ofRows
private theorem box12112_2_gram143_run0_eq : (box12112_2_gram142_left.bind (run row12112Orientation.signs 32 0x84626481428184618641869084904290648061988196908691839362849190718690928690658193918395829362703292719071403186909286728575327132703243919071869090657283918395825082805286328132)) = box12112_2_gram143_run0 := by decide +kernel

private def box12112_2_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram143_run0.bind (run row12112Orientation.signs 12 0x846264814281846186418690849042906480619881969086))).map Grid.toRows)
private def box12112_2_gram143_run32 : Option (Grid 12) := box12112_2_gram143_run32Rows.map Grid.ofRows
private theorem box12112_2_gram143_run32_eq : (box12112_2_gram143_run0.bind (run row12112Orientation.signs 12 0x846264814281846186418690849042906480619881969086)) = box12112_2_gram143_run32 := by decide +kernel

private theorem box12112_2_gram143_run : box12112_2_gram142_left.bind (run row12112Orientation.signs 44 0x84626481428184618641869084904290648061988196908691839362849190718690928690658193918395829362703292719071403186909286728575327132703243919071869090657283918395825082805286328132) = box12112_2_gram143_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x84626481428184618641869084904290648061988196908691839362849190718690928690658193918395829362703292719071403186909286728575327132703243919071869090657283918395825082805286328132 box12112_2_gram143_run0_eq (box12112_2_gram143_run32_eq)

def box12112_2_gram143 : Tree 12 := .close 44 0x84626481428184618641869084904290648061988196908691839362849190718690928690658193918395829362703292719071403186909286728575327132703243919071869090657283918395825082805286328132
private theorem box12112_2_gram143_checked : box12112_2_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram142_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram143_run (by decide +kernel)

private def box12112_2_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram142_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b37271325132b276b165a19476837283918386328132))).map Grid.toRows)
private def box12112_2_gram144_run0 : Option (Grid 12) := box12112_2_gram144_run0Rows.map Grid.ofRows
private theorem box12112_2_gram144_run0_eq : (box12112_2_gram142_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b37271325132b276b165a19476837283918386328132)) = box12112_2_gram144_run0 := by decide +kernel

private theorem box12112_2_gram144_run : box12112_2_gram142_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b37271325132b276b165a19476837283918386328132) = box12112_2_gram144_run0 :=
  box12112_2_gram144_run0_eq

def box12112_2_gram144 : Tree 12 := .close 15 0x21b7b1a5b563b263b37271325132b276b165a19476837283918386328132
private theorem box12112_2_gram144_checked : box12112_2_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram142_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram144_run (by decide +kernel)

def box12112_2_gram142 : Tree 12 := .split 12 0x927190719183936290628652653271326132703260329271 2 8 (-145072879883515) box12112_2_gram143 box12112_2_gram144
private theorem box12112_2_gram142_checked : box12112_2_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram138_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram142_run box12112_2_gram142_left_eq box12112_2_gram142_right_eq box12112_2_gram143_checked box12112_2_gram144_checked

def box12112_2_gram138 : Tree 12 := .split 20 0x72857532728575327285753272855032752172837263516350635162865265328132513260322130 3 6 (-26132656246120) box12112_2_gram139 box12112_2_gram142
private theorem box12112_2_gram138_checked : box12112_2_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram136_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram138_run box12112_2_gram138_left_eq box12112_2_gram138_right_eq box12112_2_gram139_checked box12112_2_gram142_checked

def box12112_2_gram136 : Tree 12 := .split 1 0xa285 2 3 (30344089542951) box12112_2_gram137 box12112_2_gram138
private theorem box12112_2_gram136_checked : box12112_2_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram135_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram136_run box12112_2_gram136_left_eq box12112_2_gram136_right_eq box12112_2_gram137_checked box12112_2_gram138_checked

private def box12112_2_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram135_right.bind (run row12112Orientation.signs 32 0x54bab873b2637263b532b4325132b387538642a586b3b873b263b8326532a2b8b38753869286a8b586b376b3b873b2635163b832b387b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b37251626532429853869283b263b3729362653253869286b276768372837263863276838652))).map Grid.toRows)
private def box12112_2_gram145_run0 : Option (Grid 12) := box12112_2_gram145_run0Rows.map Grid.ofRows
private theorem box12112_2_gram145_run0_eq : (box12112_2_gram135_right.bind (run row12112Orientation.signs 32 0x54bab873b2637263b532b4325132b387538642a586b3b873b263b8326532a2b8b38753869286a8b586b376b3b873b2635163b832b387b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b37251626532429853869283b263b3729362653253869286b276768372837263863276838652)) = box12112_2_gram145_run0 := by decide +kernel

private def box12112_2_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram145_run0.bind (run row12112Orientation.signs 32 0x54bab873b2637263b532b4325132b387538642a586b3b873b263b8326532a2b8b38753869286a8b586b376b3b873b2635163b832b387b873b563b263b832b387b873b263b832b387))).map Grid.toRows)
private def box12112_2_gram145_run32 : Option (Grid 12) := box12112_2_gram145_run32Rows.map Grid.ofRows
private theorem box12112_2_gram145_run32_eq : (box12112_2_gram145_run0.bind (run row12112Orientation.signs 32 0x54bab873b2637263b532b4325132b387538642a586b3b873b263b8326532a2b8b38753869286a8b586b376b3b873b2635163b832b387b873b563b263b832b387b873b263b832b387)) = box12112_2_gram145_run32 := by decide +kernel

private def box12112_2_gram145_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram145_run32.bind (run row12112Orientation.signs 4 0x54bab873b2637263))).map Grid.toRows)
private def box12112_2_gram145_run64 : Option (Grid 12) := box12112_2_gram145_run64Rows.map Grid.ofRows
private theorem box12112_2_gram145_run64_eq : (box12112_2_gram145_run32.bind (run row12112Orientation.signs 4 0x54bab873b2637263)) = box12112_2_gram145_run64 := by decide +kernel

private theorem box12112_2_gram145_run : box12112_2_gram135_right.bind (run row12112Orientation.signs 68 0x54bab873b2637263b532b4325132b387538642a586b3b873b263b8326532a2b8b38753869286a8b586b376b3b873b2635163b832b387b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b37251626532429853869283b263b3729362653253869286b276768372837263863276838652) = box12112_2_gram145_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0x54bab873b2637263b532b4325132b387538642a586b3b873b263b8326532a2b8b38753869286a8b586b376b3b873b2635163b832b387b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b37251626532429853869283b263b3729362653253869286b276768372837263863276838652 box12112_2_gram145_run0_eq (run_from_eq row12112Orientation.signs 32 4 0x54bab873b2637263b532b4325132b387538642a586b3b873b263b8326532a2b8b38753869286a8b586b376b3b873b2635163b832b387b873b563b263b832b387b873b263b832b387 box12112_2_gram145_run32_eq (box12112_2_gram145_run64_eq))

private def box12112_2_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram145_run64 0 0 2 3 (30344089542951) false).map Grid.toRows)
private def box12112_2_gram145_left : Option (Grid 12) := box12112_2_gram145_leftRows.map Grid.ofRows
private theorem box12112_2_gram145_left_eq : splitChild? row12112Orientation.signs box12112_2_gram145_run64 0 0 2 3 (30344089542951) false = box12112_2_gram145_left := by decide +kernel

private def box12112_2_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram145_run64 0 0 2 3 (30344089542951) true).map Grid.toRows)
private def box12112_2_gram145_right : Option (Grid 12) := box12112_2_gram145_rightRows.map Grid.ofRows
private theorem box12112_2_gram145_right_eq : splitChild? row12112Orientation.signs box12112_2_gram145_run64 0 0 2 3 (30344089542951) true = box12112_2_gram145_right := by decide +kernel

private def box12112_2_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram145_left.bind (run row12112Orientation.signs 4 0xb283b873b263b382))).map Grid.toRows)
private def box12112_2_gram146_run0 : Option (Grid 12) := box12112_2_gram146_run0Rows.map Grid.ofRows
private theorem box12112_2_gram146_run0_eq : (box12112_2_gram145_left.bind (run row12112Orientation.signs 4 0xb283b873b263b382)) = box12112_2_gram146_run0 := by decide +kernel

private theorem box12112_2_gram146_run : box12112_2_gram145_left.bind (run row12112Orientation.signs 4 0xb283b873b263b382) = box12112_2_gram146_run0 :=
  box12112_2_gram146_run0_eq

def box12112_2_gram146 : Tree 12 := .close 4 0xb283b873b263b382
private theorem box12112_2_gram146_checked : box12112_2_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram145_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram146_run (by decide +kernel)

private def box12112_2_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram145_right.bind (run row12112Orientation.signs 8 0x6194645343b291726532613242512130))).map Grid.toRows)
private def box12112_2_gram147_run0 : Option (Grid 12) := box12112_2_gram147_run0Rows.map Grid.ofRows
private theorem box12112_2_gram147_run0_eq : (box12112_2_gram145_right.bind (run row12112Orientation.signs 8 0x6194645343b291726532613242512130)) = box12112_2_gram147_run0 := by decide +kernel

private theorem box12112_2_gram147_run : box12112_2_gram145_right.bind (run row12112Orientation.signs 8 0x6194645343b291726532613242512130) = box12112_2_gram147_run0 :=
  box12112_2_gram147_run0_eq

def box12112_2_gram147 : Tree 12 := .close 8 0x6194645343b291726532613242512130
private theorem box12112_2_gram147_checked : box12112_2_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram145_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram147_run (by decide +kernel)

def box12112_2_gram145 : Tree 12 := .split 68 0x54bab873b2637263b532b4325132b387538642a586b3b873b263b8326532a2b8b38753869286a8b586b376b3b873b2635163b832b387b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b372b832b263b37251626532429853869283b263b3729362653253869286b276768372837263863276838652 2 3 (30344089542951) box12112_2_gram146 box12112_2_gram147
private theorem box12112_2_gram145_checked : box12112_2_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram135_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram145_run box12112_2_gram145_left_eq box12112_2_gram145_right_eq box12112_2_gram146_checked box12112_2_gram147_checked

def box12112_2_gram135 : Tree 12 := .split 2 0x65326132 2 8 (-133219048460435) box12112_2_gram136 box12112_2_gram145
private theorem box12112_2_gram135_checked : box12112_2_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram134_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram135_run box12112_2_gram135_left_eq box12112_2_gram135_right_eq box12112_2_gram136_checked box12112_2_gram145_checked

private def box12112_2_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram134_right.bind (run row12112Orientation.signs 3 0x516265326132))).map Grid.toRows)
private def box12112_2_gram148_run0 : Option (Grid 12) := box12112_2_gram148_run0Rows.map Grid.ofRows
private theorem box12112_2_gram148_run0_eq : (box12112_2_gram134_right.bind (run row12112Orientation.signs 3 0x516265326132)) = box12112_2_gram148_run0 := by decide +kernel

private theorem box12112_2_gram148_run : box12112_2_gram134_right.bind (run row12112Orientation.signs 3 0x516265326132) = box12112_2_gram148_run0 :=
  box12112_2_gram148_run0_eq

private def box12112_2_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram148_run0 0 0 2 8 (-133219048460435) false).map Grid.toRows)
private def box12112_2_gram148_left : Option (Grid 12) := box12112_2_gram148_leftRows.map Grid.ofRows
private theorem box12112_2_gram148_left_eq : splitChild? row12112Orientation.signs box12112_2_gram148_run0 0 0 2 8 (-133219048460435) false = box12112_2_gram148_left := by decide +kernel

private def box12112_2_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram148_run0 0 0 2 8 (-133219048460435) true).map Grid.toRows)
private def box12112_2_gram148_right : Option (Grid 12) := box12112_2_gram148_rightRows.map Grid.ofRows
private theorem box12112_2_gram148_right_eq : splitChild? row12112Orientation.signs box12112_2_gram148_run0 0 0 2 8 (-133219048460435) true = box12112_2_gram148_right := by decide +kernel

private theorem box12112_2_gram149_run : box12112_2_gram148_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram148_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram148_left

private def box12112_2_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram148_left 0 0 2 3 (30344089542951) false).map Grid.toRows)
private def box12112_2_gram149_left : Option (Grid 12) := box12112_2_gram149_leftRows.map Grid.ofRows
private theorem box12112_2_gram149_left_eq : splitChild? row12112Orientation.signs box12112_2_gram148_left 0 0 2 3 (30344089542951) false = box12112_2_gram149_left := by decide +kernel

private def box12112_2_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram148_left 0 0 2 3 (30344089542951) true).map Grid.toRows)
private def box12112_2_gram149_right : Option (Grid 12) := box12112_2_gram149_rightRows.map Grid.ofRows
private theorem box12112_2_gram149_right_eq : splitChild? row12112Orientation.signs box12112_2_gram148_left 0 0 2 3 (30344089542951) true = box12112_2_gram149_right := by decide +kernel

private def box12112_2_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram149_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5a152b832b532b1325132a2b85386a8b5b873b563b2635163b372b832b130b263b063b372813272837263816386327683b2638652653261322130))).map Grid.toRows)
private def box12112_2_gram150_run0 : Option (Grid 12) := box12112_2_gram150_run0Rows.map Grid.ofRows
private theorem box12112_2_gram150_run0_eq : (box12112_2_gram149_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5a152b832b532b1325132a2b85386a8b5b873b563b2635163b372b832b130b263b063b372813272837263816386327683b2638652653261322130)) = box12112_2_gram150_run0 := by decide +kernel

private theorem box12112_2_gram150_run : box12112_2_gram149_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5a152b832b532b1325132a2b85386a8b5b873b563b2635163b372b832b130b263b063b372813272837263816386327683b2638652653261322130) = box12112_2_gram150_run0 :=
  box12112_2_gram150_run0_eq

def box12112_2_gram150 : Tree 12 := .close 32 0x51baa1b8b1a5a152b832b532b1325132a2b85386a8b5b873b563b2635163b372b832b130b263b063b372813272837263816386327683b2638652653261322130
private theorem box12112_2_gram150_checked : box12112_2_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram149_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram150_run (by decide +kernel)

private def box12112_2_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram149_right.bind (run row12112Orientation.signs 30 0xb263b3727285b263b3727532b263b372b263b372b263b3727285b2637532728575327285753272857521726376837283b16286528132613251322130))).map Grid.toRows)
private def box12112_2_gram151_run0 : Option (Grid 12) := box12112_2_gram151_run0Rows.map Grid.ofRows
private theorem box12112_2_gram151_run0_eq : (box12112_2_gram149_right.bind (run row12112Orientation.signs 30 0xb263b3727285b263b3727532b263b372b263b372b263b3727285b2637532728575327285753272857521726376837283b16286528132613251322130)) = box12112_2_gram151_run0 := by decide +kernel

private theorem box12112_2_gram151_run : box12112_2_gram149_right.bind (run row12112Orientation.signs 30 0xb263b3727285b263b3727532b263b372b263b372b263b3727285b2637532728575327285753272857521726376837283b16286528132613251322130) = box12112_2_gram151_run0 :=
  box12112_2_gram151_run0_eq

private def box12112_2_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram151_run0 0 0 3 6 (-1872162220327) false).map Grid.toRows)
private def box12112_2_gram151_left : Option (Grid 12) := box12112_2_gram151_leftRows.map Grid.ofRows
private theorem box12112_2_gram151_left_eq : splitChild? row12112Orientation.signs box12112_2_gram151_run0 0 0 3 6 (-1872162220327) false = box12112_2_gram151_left := by decide +kernel

private def box12112_2_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram151_run0 0 0 3 6 (-1872162220327) true).map Grid.toRows)
private def box12112_2_gram151_right : Option (Grid 12) := box12112_2_gram151_rightRows.map Grid.ofRows
private theorem box12112_2_gram151_right_eq : splitChild? row12112Orientation.signs box12112_2_gram151_run0 0 0 3 6 (-1872162220327) true = box12112_2_gram151_right := by decide +kernel

private def box12112_2_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram151_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b1329271))).map Grid.toRows)
private def box12112_2_gram152_run0 : Option (Grid 12) := box12112_2_gram152_run0Rows.map Grid.ofRows
private theorem box12112_2_gram152_run0_eq : (box12112_2_gram151_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b1329271)) = box12112_2_gram152_run0 := by decide +kernel

private theorem box12112_2_gram152_run : box12112_2_gram151_left.bind (run row12112Orientation.signs 17 0xb1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b1329271) = box12112_2_gram152_run0 :=
  box12112_2_gram152_run0_eq

def box12112_2_gram152 : Tree 12 := .close 17 0xb1a5b563b372a152b132a2b1b321b1a5a1949183b563b263b37293626532b1329271
private theorem box12112_2_gram152_checked : box12112_2_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram151_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram152_run (by decide +kernel)

private def box12112_2_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram151_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372a152b132a2b1b1a5a1949183b563b263b37293626532b1329271))).map Grid.toRows)
private def box12112_2_gram153_run0 : Option (Grid 12) := box12112_2_gram153_run0Rows.map Grid.ofRows
private theorem box12112_2_gram153_run0_eq : (box12112_2_gram151_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372a152b132a2b1b1a5a1949183b563b263b37293626532b1329271)) = box12112_2_gram153_run0 := by decide +kernel

private theorem box12112_2_gram153_run : box12112_2_gram151_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372a152b132a2b1b1a5a1949183b563b263b37293626532b1329271) = box12112_2_gram153_run0 :=
  box12112_2_gram153_run0_eq

def box12112_2_gram153 : Tree 12 := .close 16 0xb1a5b563b372a152b132a2b1b1a5a1949183b563b263b37293626532b1329271
private theorem box12112_2_gram153_checked : box12112_2_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram151_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram153_run (by decide +kernel)

def box12112_2_gram151 : Tree 12 := .split 30 0xb263b3727285b263b3727532b263b372b263b372b263b3727285b2637532728575327285753272857521726376837283b16286528132613251322130 3 6 (-1872162220327) box12112_2_gram152 box12112_2_gram153
private theorem box12112_2_gram151_checked : box12112_2_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram149_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram151_run box12112_2_gram151_left_eq box12112_2_gram151_right_eq box12112_2_gram152_checked box12112_2_gram153_checked

def box12112_2_gram149 : Tree 12 := .split 0 0x0 2 3 (30344089542951) box12112_2_gram150 box12112_2_gram151
private theorem box12112_2_gram149_checked : box12112_2_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram148_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram149_run box12112_2_gram149_left_eq box12112_2_gram149_right_eq box12112_2_gram150_checked box12112_2_gram151_checked

private def box12112_2_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram148_right.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a4b873b563b832b432b13281324298b387a187a8b5a7b542a582b3b873b5637563b263b8325132a2b8b3875386a8b576b3b873b563b263b83275326532b3875386b873b863b2635163b3879283b873b173b863b37293629286b2767683728372638163863276838652))).map Grid.toRows)
private def box12112_2_gram154_run0 : Option (Grid 12) := box12112_2_gram154_run0Rows.map Grid.ofRows
private theorem box12112_2_gram154_run0_eq : (box12112_2_gram148_right.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b1a4b873b563b832b432b13281324298b387a187a8b5a7b542a582b3b873b5637563b263b8325132a2b8b3875386a8b576b3b873b563b263b83275326532b3875386b873b863b2635163b3879283b873b173b863b37293629286b2767683728372638163863276838652)) = box12112_2_gram154_run0 := by decide +kernel

private def box12112_2_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram154_run0.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5b1a4b873b563b832b432b13281324298b387a187a8b5a7b542a582b3b873b5637563b263b8325132a2b8))).map Grid.toRows)
private def box12112_2_gram154_run32 : Option (Grid 12) := box12112_2_gram154_run32Rows.map Grid.ofRows
private theorem box12112_2_gram154_run32_eq : (box12112_2_gram154_run0.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5b1a4b873b563b832b432b13281324298b387a187a8b5a7b542a582b3b873b5637563b263b8325132a2b8)) = box12112_2_gram154_run32 := by decide +kernel

private theorem box12112_2_gram154_run : box12112_2_gram148_right.bind (run row12112Orientation.signs 57 0x51baa1b8a187a8b5b1a4b873b563b832b432b13281324298b387a187a8b5a7b542a582b3b873b5637563b263b8325132a2b8b3875386a8b576b3b873b563b263b83275326532b3875386b873b863b2635163b3879283b873b173b863b37293629286b2767683728372638163863276838652) = box12112_2_gram154_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x51baa1b8a187a8b5b1a4b873b563b832b432b13281324298b387a187a8b5a7b542a582b3b873b5637563b263b8325132a2b8b3875386a8b576b3b873b563b263b83275326532b3875386b873b863b2635163b3879283b873b173b863b37293629286b2767683728372638163863276838652 box12112_2_gram154_run0_eq (box12112_2_gram154_run32_eq)

def box12112_2_gram154 : Tree 12 := .close 57 0x51baa1b8a187a8b5b1a4b873b563b832b432b13281324298b387a187a8b5a7b542a582b3b873b5637563b263b8325132a2b8b3875386a8b576b3b873b563b263b83275326532b3875386b873b863b2635163b3879283b873b173b863b37293629286b2767683728372638163863276838652
private theorem box12112_2_gram154_checked : box12112_2_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram148_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram154_run (by decide +kernel)

def box12112_2_gram148 : Tree 12 := .split 3 0x516265326132 2 8 (-133219048460435) box12112_2_gram149 box12112_2_gram154
private theorem box12112_2_gram148_checked : box12112_2_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram134_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram148_run box12112_2_gram148_left_eq box12112_2_gram148_right_eq box12112_2_gram149_checked box12112_2_gram154_checked

def box12112_2_gram134 : Tree 12 := .split 1 0x2130 3 6 (-14002409233223) box12112_2_gram135 box12112_2_gram148
theorem box12112_2_gram134_checked : box12112_2_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram133_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram134_run box12112_2_gram134_left_eq box12112_2_gram134_right_eq box12112_2_gram135_checked box12112_2_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
