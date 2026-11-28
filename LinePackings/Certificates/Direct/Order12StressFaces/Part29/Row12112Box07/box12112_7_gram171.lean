module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box07.Bounds

/-! # Gram checks for row 12112 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_7_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram143_right.bind (run row12112Orientation.signs 8 0x92715120728350636532513260322130))).map Grid.toRows)
private def box12112_7_gram171_run0 : Option (Grid 12) := box12112_7_gram171_run0Rows.map Grid.ofRows
private theorem box12112_7_gram171_run0_eq : (box12112_7_gram143_right.bind (run row12112Orientation.signs 8 0x92715120728350636532513260322130)) = box12112_7_gram171_run0 := by decide +kernel

private theorem box12112_7_gram171_run : box12112_7_gram143_right.bind (run row12112Orientation.signs 8 0x92715120728350636532513260322130) = box12112_7_gram171_run0 :=
  box12112_7_gram171_run0_eq

private def box12112_7_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram171_run0 0 0 3 6 (-11866337580396) false).map Grid.toRows)
private def box12112_7_gram171_left : Option (Grid 12) := box12112_7_gram171_leftRows.map Grid.ofRows
private theorem box12112_7_gram171_left_eq : splitChild? row12112Orientation.signs box12112_7_gram171_run0 0 0 3 6 (-11866337580396) false = box12112_7_gram171_left := by decide +kernel

private def box12112_7_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram171_run0 0 0 3 6 (-11866337580396) true).map Grid.toRows)
private def box12112_7_gram171_right : Option (Grid 12) := box12112_7_gram171_rightRows.map Grid.ofRows
private theorem box12112_7_gram171_right_eq : splitChild? row12112Orientation.signs box12112_7_gram171_run0 0 0 3 6 (-11866337580396) true = box12112_7_gram171_right := by decide +kernel

private def box12112_7_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram171_left.bind (run row12112Orientation.signs 2 0x72639362))).map Grid.toRows)
private def box12112_7_gram172_run0 : Option (Grid 12) := box12112_7_gram172_run0Rows.map Grid.ofRows
private theorem box12112_7_gram172_run0_eq : (box12112_7_gram171_left.bind (run row12112Orientation.signs 2 0x72639362)) = box12112_7_gram172_run0 := by decide +kernel

private theorem box12112_7_gram172_run : box12112_7_gram171_left.bind (run row12112Orientation.signs 2 0x72639362) = box12112_7_gram172_run0 :=
  box12112_7_gram172_run0_eq

private def box12112_7_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram172_run0 0 0 2 8 (-134803401766389) false).map Grid.toRows)
private def box12112_7_gram172_left : Option (Grid 12) := box12112_7_gram172_leftRows.map Grid.ofRows
private theorem box12112_7_gram172_left_eq : splitChild? row12112Orientation.signs box12112_7_gram172_run0 0 0 2 8 (-134803401766389) false = box12112_7_gram172_left := by decide +kernel

private def box12112_7_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram172_run0 0 0 2 8 (-134803401766389) true).map Grid.toRows)
private def box12112_7_gram172_right : Option (Grid 12) := box12112_7_gram172_rightRows.map Grid.ofRows
private theorem box12112_7_gram172_right_eq : splitChild? row12112Orientation.signs box12112_7_gram172_run0 0 0 2 8 (-134803401766389) true = box12112_7_gram172_right := by decide +kernel

private def box12112_7_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram172_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132))).map Grid.toRows)
private def box12112_7_gram173_run0 : Option (Grid 12) := box12112_7_gram173_run0Rows.map Grid.ofRows
private theorem box12112_7_gram173_run0_eq : (box12112_7_gram172_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132)) = box12112_7_gram173_run0 := by decide +kernel

private theorem box12112_7_gram173_run : box12112_7_gram172_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132) = box12112_7_gram173_run0 :=
  box12112_7_gram173_run0_eq

private def box12112_7_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram173_run0 0 0 2 3 (62483031798634) false).map Grid.toRows)
private def box12112_7_gram173_left : Option (Grid 12) := box12112_7_gram173_leftRows.map Grid.ofRows
private theorem box12112_7_gram173_left_eq : splitChild? row12112Orientation.signs box12112_7_gram173_run0 0 0 2 3 (62483031798634) false = box12112_7_gram173_left := by decide +kernel

private def box12112_7_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram173_run0 0 0 2 3 (62483031798634) true).map Grid.toRows)
private def box12112_7_gram173_right : Option (Grid 12) := box12112_7_gram173_rightRows.map Grid.ofRows
private theorem box12112_7_gram173_right_eq : splitChild? row12112Orientation.signs box12112_7_gram173_run0 0 0 2 3 (62483031798634) true = box12112_7_gram173_right := by decide +kernel

private def box12112_7_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram173_left.bind (run row12112Orientation.signs 29 0x82969286863292718690829692867285869275329271907172857283918371839362906281528052863275328132513270326032503292712130))).map Grid.toRows)
private def box12112_7_gram174_run0 : Option (Grid 12) := box12112_7_gram174_run0Rows.map Grid.ofRows
private theorem box12112_7_gram174_run0_eq : (box12112_7_gram173_left.bind (run row12112Orientation.signs 29 0x82969286863292718690829692867285869275329271907172857283918371839362906281528052863275328132513270326032503292712130)) = box12112_7_gram174_run0 := by decide +kernel

private theorem box12112_7_gram174_run : box12112_7_gram173_left.bind (run row12112Orientation.signs 29 0x82969286863292718690829692867285869275329271907172857283918371839362906281528052863275328132513270326032503292712130) = box12112_7_gram174_run0 :=
  box12112_7_gram174_run0_eq

def box12112_7_gram174 : Tree 12 := .close 29 0x82969286863292718690829692867285869275329271907172857283918371839362906281528052863275328132513270326032503292712130
private theorem box12112_7_gram174_checked : box12112_7_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram173_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram174_run (by decide +kernel)

private def box12112_7_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram173_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130))).map Grid.toRows)
private def box12112_7_gram175_run0 : Option (Grid 12) := box12112_7_gram175_run0Rows.map Grid.ofRows
private theorem box12112_7_gram175_run0_eq : (box12112_7_gram173_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130)) = box12112_7_gram175_run0 := by decide +kernel

private theorem box12112_7_gram175_run : box12112_7_gram173_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130) = box12112_7_gram175_run0 :=
  box12112_7_gram175_run0_eq

def box12112_7_gram175 : Tree 12 := .close 8 0x92869285869295628632653292712130
private theorem box12112_7_gram175_checked : box12112_7_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram173_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram175_run (by decide +kernel)

def box12112_7_gram173 : Tree 12 := .split 7 0x7285752172857521728391838132 2 3 (62483031798634) box12112_7_gram174 box12112_7_gram175
private theorem box12112_7_gram173_checked : box12112_7_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram172_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram173_run box12112_7_gram173_left_eq box12112_7_gram173_right_eq box12112_7_gram174_checked box12112_7_gram175_checked

private theorem box12112_7_gram176_run : box12112_7_gram172_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram172_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram172_right

private def box12112_7_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram172_right 0 0 2 3 (62483031798634) false).map Grid.toRows)
private def box12112_7_gram176_left : Option (Grid 12) := box12112_7_gram176_leftRows.map Grid.ofRows
private theorem box12112_7_gram176_left_eq : splitChild? row12112Orientation.signs box12112_7_gram172_right 0 0 2 3 (62483031798634) false = box12112_7_gram176_left := by decide +kernel

private def box12112_7_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram172_right 0 0 2 3 (62483031798634) true).map Grid.toRows)
private def box12112_7_gram176_right : Option (Grid 12) := box12112_7_gram176_rightRows.map Grid.ofRows
private theorem box12112_7_gram176_right_eq : splitChild? row12112Orientation.signs box12112_7_gram172_right 0 0 2 3 (62483031798634) true = box12112_7_gram176_right := by decide +kernel

private def box12112_7_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram176_left.bind (run row12112Orientation.signs 5 0x86328132513292712130))).map Grid.toRows)
private def box12112_7_gram177_run0 : Option (Grid 12) := box12112_7_gram177_run0Rows.map Grid.ofRows
private theorem box12112_7_gram177_run0_eq : (box12112_7_gram176_left.bind (run row12112Orientation.signs 5 0x86328132513292712130)) = box12112_7_gram177_run0 := by decide +kernel

private theorem box12112_7_gram177_run : box12112_7_gram176_left.bind (run row12112Orientation.signs 5 0x86328132513292712130) = box12112_7_gram177_run0 :=
  box12112_7_gram177_run0_eq

private def box12112_7_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram177_run0 0 0 3 6 (-23929224488543) false).map Grid.toRows)
private def box12112_7_gram177_left : Option (Grid 12) := box12112_7_gram177_leftRows.map Grid.ofRows
private theorem box12112_7_gram177_left_eq : splitChild? row12112Orientation.signs box12112_7_gram177_run0 0 0 3 6 (-23929224488543) false = box12112_7_gram177_left := by decide +kernel

private def box12112_7_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram177_run0 0 0 3 6 (-23929224488543) true).map Grid.toRows)
private def box12112_7_gram177_right : Option (Grid 12) := box12112_7_gram177_rightRows.map Grid.ofRows
private theorem box12112_7_gram177_right_eq : splitChild? row12112Orientation.signs box12112_7_gram177_run0 0 0 3 6 (-23929224488543) true = box12112_7_gram177_right := by decide +kernel

private def box12112_7_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram177_left.bind (run row12112Orientation.signs 32 0x5386b1a5a1949183b563b2638063b372936290626532b1325132869053869286b2638063b3726532907186909183b2638063b372936290629071869092869183b2638063b3728690b2638063b372936290628690928690629071869092869183b2638063b3729362906286909286b26380638690b37676838063869080638632907186738173763271327032b1657283918372639362906261326032))).map Grid.toRows)
private def box12112_7_gram178_run0 : Option (Grid 12) := box12112_7_gram178_run0Rows.map Grid.ofRows
private theorem box12112_7_gram178_run0_eq : (box12112_7_gram177_left.bind (run row12112Orientation.signs 32 0x5386b1a5a1949183b563b2638063b372936290626532b1325132869053869286b2638063b3726532907186909183b2638063b372936290629071869092869183b2638063b3728690b2638063b372936290628690928690629071869092869183b2638063b3729362906286909286b26380638690b37676838063869080638632907186738173763271327032b1657283918372639362906261326032)) = box12112_7_gram178_run0 := by decide +kernel

private def box12112_7_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram178_run0.bind (run row12112Orientation.signs 32 0x5386b1a5a1949183b563b2638063b372936290626532b1325132869053869286b2638063b3726532907186909183b2638063b372936290629071869092869183b2638063b3728690b2638063b3729362906286909286906290718690))).map Grid.toRows)
private def box12112_7_gram178_run32 : Option (Grid 12) := box12112_7_gram178_run32Rows.map Grid.ofRows
private theorem box12112_7_gram178_run32_eq : (box12112_7_gram178_run0.bind (run row12112Orientation.signs 32 0x5386b1a5a1949183b563b2638063b372936290626532b1325132869053869286b2638063b3726532907186909183b2638063b372936290629071869092869183b2638063b3728690b2638063b3729362906286909286906290718690)) = box12112_7_gram178_run32 := by decide +kernel

private def box12112_7_gram178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram178_run32.bind (run row12112Orientation.signs 14 0x5386b1a5a1949183b563b2638063b372936290626532b13251328690))).map Grid.toRows)
private def box12112_7_gram178_run64 : Option (Grid 12) := box12112_7_gram178_run64Rows.map Grid.ofRows
private theorem box12112_7_gram178_run64_eq : (box12112_7_gram178_run32.bind (run row12112Orientation.signs 14 0x5386b1a5a1949183b563b2638063b372936290626532b13251328690)) = box12112_7_gram178_run64 := by decide +kernel

private theorem box12112_7_gram178_run : box12112_7_gram177_left.bind (run row12112Orientation.signs 78 0x5386b1a5a1949183b563b2638063b372936290626532b1325132869053869286b2638063b3726532907186909183b2638063b372936290629071869092869183b2638063b3728690b2638063b372936290628690928690629071869092869183b2638063b3729362906286909286b26380638690b37676838063869080638632907186738173763271327032b1657283918372639362906261326032) = box12112_7_gram178_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0x5386b1a5a1949183b563b2638063b372936290626532b1325132869053869286b2638063b3726532907186909183b2638063b372936290629071869092869183b2638063b3728690b2638063b372936290628690928690629071869092869183b2638063b3729362906286909286b26380638690b37676838063869080638632907186738173763271327032b1657283918372639362906261326032 box12112_7_gram178_run0_eq (run_from_eq row12112Orientation.signs 32 14 0x5386b1a5a1949183b563b2638063b372936290626532b1325132869053869286b2638063b3726532907186909183b2638063b372936290629071869092869183b2638063b3728690b2638063b3729362906286909286906290718690 box12112_7_gram178_run32_eq (box12112_7_gram178_run64_eq))

private def box12112_7_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram178_run64 0 0 2 8 (-123059697599746) false).map Grid.toRows)
private def box12112_7_gram178_left : Option (Grid 12) := box12112_7_gram178_leftRows.map Grid.ofRows
private theorem box12112_7_gram178_left_eq : splitChild? row12112Orientation.signs box12112_7_gram178_run64 0 0 2 8 (-123059697599746) false = box12112_7_gram178_left := by decide +kernel

private def box12112_7_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram178_run64 0 0 2 8 (-123059697599746) true).map Grid.toRows)
private def box12112_7_gram178_right : Option (Grid 12) := box12112_7_gram178_rightRows.map Grid.ofRows
private theorem box12112_7_gram178_right_eq : splitChild? row12112Orientation.signs box12112_7_gram178_run64 0 0 2 8 (-123059697599746) true = box12112_7_gram178_right := by decide +kernel

private def box12112_7_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram178_left.bind (run row12112Orientation.signs 17 0xb1a5a1949183b563658253825182b372a1528632b13281325132a2b1a251b3218690))).map Grid.toRows)
private def box12112_7_gram179_run0 : Option (Grid 12) := box12112_7_gram179_run0Rows.map Grid.ofRows
private theorem box12112_7_gram179_run0_eq : (box12112_7_gram178_left.bind (run row12112Orientation.signs 17 0xb1a5a1949183b563658253825182b372a1528632b13281325132a2b1a251b3218690)) = box12112_7_gram179_run0 := by decide +kernel

private theorem box12112_7_gram179_run : box12112_7_gram178_left.bind (run row12112Orientation.signs 17 0xb1a5a1949183b563658253825182b372a1528632b13281325132a2b1a251b3218690) = box12112_7_gram179_run0 :=
  box12112_7_gram179_run0_eq

def box12112_7_gram179 : Tree 12 := .close 17 0xb1a5a1949183b563658253825182b372a1528632b13281325132a2b1a251b3218690
private theorem box12112_7_gram179_checked : box12112_7_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram178_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram179_run (by decide +kernel)

private def box12112_7_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram178_right.bind (run row12112Orientation.signs 13 0xb1a5a194b5636582538291825182b372a152b13281325132a2b1))).map Grid.toRows)
private def box12112_7_gram180_run0 : Option (Grid 12) := box12112_7_gram180_run0Rows.map Grid.ofRows
private theorem box12112_7_gram180_run0_eq : (box12112_7_gram178_right.bind (run row12112Orientation.signs 13 0xb1a5a194b5636582538291825182b372a152b13281325132a2b1)) = box12112_7_gram180_run0 := by decide +kernel

private theorem box12112_7_gram180_run : box12112_7_gram178_right.bind (run row12112Orientation.signs 13 0xb1a5a194b5636582538291825182b372a152b13281325132a2b1) = box12112_7_gram180_run0 :=
  box12112_7_gram180_run0_eq

def box12112_7_gram180 : Tree 12 := .close 13 0xb1a5a194b5636582538291825182b372a152b13281325132a2b1
private theorem box12112_7_gram180_checked : box12112_7_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram178_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram180_run (by decide +kernel)

def box12112_7_gram178 : Tree 12 := .split 78 0x5386b1a5a1949183b563b2638063b372936290626532b1325132869053869286b2638063b3726532907186909183b2638063b372936290629071869092869183b2638063b3728690b2638063b372936290628690928690629071869092869183b2638063b3729362906286909286b26380638690b37676838063869080638632907186738173763271327032b1657283918372639362906261326032 2 8 (-123059697599746) box12112_7_gram179 box12112_7_gram180
private theorem box12112_7_gram178_checked : box12112_7_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram177_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram178_run box12112_7_gram178_left_eq box12112_7_gram178_right_eq box12112_7_gram179_checked box12112_7_gram180_checked

private def box12112_7_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram177_right.bind (run row12112Orientation.signs 32 0x81535382815281328251532151bab1a5b563b372a152b132a2b1b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b172b263b372b263b372b263b372b2638132b37681737632713272837263b165a194768391839362865265326132))).map Grid.toRows)
private def box12112_7_gram181_run0 : Option (Grid 12) := box12112_7_gram181_run0Rows.map Grid.ofRows
private theorem box12112_7_gram181_run0_eq : (box12112_7_gram177_right.bind (run row12112Orientation.signs 32 0x81535382815281328251532151bab1a5b563b372a152b132a2b1b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b172b263b372b263b372b263b372b2638132b37681737632713272837263b165a194768391839362865265326132)) = box12112_7_gram181_run0 := by decide +kernel

private def box12112_7_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram181_run0.bind (run row12112Orientation.signs 16 0x81535382815281328251532151bab1a5b563b372a152b132a2b1b1a5b563b263))).map Grid.toRows)
private def box12112_7_gram181_run32 : Option (Grid 12) := box12112_7_gram181_run32Rows.map Grid.ofRows
private theorem box12112_7_gram181_run32_eq : (box12112_7_gram181_run0.bind (run row12112Orientation.signs 16 0x81535382815281328251532151bab1a5b563b372a152b132a2b1b1a5b563b263)) = box12112_7_gram181_run32 := by decide +kernel

private theorem box12112_7_gram181_run : box12112_7_gram177_right.bind (run row12112Orientation.signs 48 0x81535382815281328251532151bab1a5b563b372a152b132a2b1b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b172b263b372b263b372b263b372b2638132b37681737632713272837263b165a194768391839362865265326132) = box12112_7_gram181_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x81535382815281328251532151bab1a5b563b372a152b132a2b1b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b172b263b372b263b372b263b372b2638132b37681737632713272837263b165a194768391839362865265326132 box12112_7_gram181_run0_eq (box12112_7_gram181_run32_eq)

def box12112_7_gram181 : Tree 12 := .close 48 0x81535382815281328251532151bab1a5b563b372a152b132a2b1b1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b172b263b372b263b372b263b372b2638132b37681737632713272837263b165a194768391839362865265326132
private theorem box12112_7_gram181_checked : box12112_7_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram177_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram181_run (by decide +kernel)

def box12112_7_gram177 : Tree 12 := .split 5 0x86328132513292712130 3 6 (-23929224488543) box12112_7_gram178 box12112_7_gram181
private theorem box12112_7_gram177_checked : box12112_7_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram176_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram177_run box12112_7_gram177_left_eq box12112_7_gram177_right_eq box12112_7_gram178_checked box12112_7_gram181_checked

private def box12112_7_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram176_right.bind (run row12112Orientation.signs 32 0x6310619881968163869061988193918393629052869095869286806365828690907190527032728586929582956292717521728391839362863265328132613251326032503292712130))).map Grid.toRows)
private def box12112_7_gram182_run0 : Option (Grid 12) := box12112_7_gram182_run0Rows.map Grid.ofRows
private theorem box12112_7_gram182_run0_eq : (box12112_7_gram176_right.bind (run row12112Orientation.signs 32 0x6310619881968163869061988193918393629052869095869286806365828690907190527032728586929582956292717521728391839362863265328132613251326032503292712130)) = box12112_7_gram182_run0 := by decide +kernel

private def box12112_7_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram182_run0.bind (run row12112Orientation.signs 5 0x63106198819681638690))).map Grid.toRows)
private def box12112_7_gram182_run32 : Option (Grid 12) := box12112_7_gram182_run32Rows.map Grid.ofRows
private theorem box12112_7_gram182_run32_eq : (box12112_7_gram182_run0.bind (run row12112Orientation.signs 5 0x63106198819681638690)) = box12112_7_gram182_run32 := by decide +kernel

private theorem box12112_7_gram182_run : box12112_7_gram176_right.bind (run row12112Orientation.signs 37 0x6310619881968163869061988193918393629052869095869286806365828690907190527032728586929582956292717521728391839362863265328132613251326032503292712130) = box12112_7_gram182_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x6310619881968163869061988193918393629052869095869286806365828690907190527032728586929582956292717521728391839362863265328132613251326032503292712130 box12112_7_gram182_run0_eq (box12112_7_gram182_run32_eq)

def box12112_7_gram182 : Tree 12 := .close 37 0x6310619881968163869061988193918393629052869095869286806365828690907190527032728586929582956292717521728391839362863265328132613251326032503292712130
private theorem box12112_7_gram182_checked : box12112_7_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram176_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram182_run (by decide +kernel)

def box12112_7_gram176 : Tree 12 := .split 0 0x0 2 3 (62483031798634) box12112_7_gram177 box12112_7_gram182
private theorem box12112_7_gram176_checked : box12112_7_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram172_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram176_run box12112_7_gram176_left_eq box12112_7_gram176_right_eq box12112_7_gram177_checked box12112_7_gram182_checked

def box12112_7_gram172 : Tree 12 := .split 2 0x72639362 2 8 (-134803401766389) box12112_7_gram173 box12112_7_gram176
private theorem box12112_7_gram172_checked : box12112_7_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram171_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram172_run box12112_7_gram172_left_eq box12112_7_gram172_right_eq box12112_7_gram173_checked box12112_7_gram176_checked

private def box12112_7_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram171_right.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_7_gram183_run0 : Option (Grid 12) := box12112_7_gram183_run0Rows.map Grid.ofRows
private theorem box12112_7_gram183_run0_eq : (box12112_7_gram171_right.bind (run row12112Orientation.signs 1 0x9362)) = box12112_7_gram183_run0 := by decide +kernel

private theorem box12112_7_gram183_run : box12112_7_gram171_right.bind (run row12112Orientation.signs 1 0x9362) = box12112_7_gram183_run0 :=
  box12112_7_gram183_run0_eq

private def box12112_7_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram183_run0 0 0 2 8 (-134803401766389) false).map Grid.toRows)
private def box12112_7_gram183_left : Option (Grid 12) := box12112_7_gram183_leftRows.map Grid.ofRows
private theorem box12112_7_gram183_left_eq : splitChild? row12112Orientation.signs box12112_7_gram183_run0 0 0 2 8 (-134803401766389) false = box12112_7_gram183_left := by decide +kernel

private def box12112_7_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram183_run0 0 0 2 8 (-134803401766389) true).map Grid.toRows)
private def box12112_7_gram183_right : Option (Grid 12) := box12112_7_gram183_rightRows.map Grid.ofRows
private theorem box12112_7_gram183_right_eq : splitChild? row12112Orientation.signs box12112_7_gram183_run0 0 0 2 8 (-134803401766389) true = box12112_7_gram183_right := by decide +kernel

private def box12112_7_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram183_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132))).map Grid.toRows)
private def box12112_7_gram184_run0 : Option (Grid 12) := box12112_7_gram184_run0Rows.map Grid.ofRows
private theorem box12112_7_gram184_run0_eq : (box12112_7_gram183_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132)) = box12112_7_gram184_run0 := by decide +kernel

private theorem box12112_7_gram184_run : box12112_7_gram183_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132) = box12112_7_gram184_run0 :=
  box12112_7_gram184_run0_eq

private def box12112_7_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram184_run0 0 0 2 3 (62483031798634) false).map Grid.toRows)
private def box12112_7_gram184_left : Option (Grid 12) := box12112_7_gram184_leftRows.map Grid.ofRows
private theorem box12112_7_gram184_left_eq : splitChild? row12112Orientation.signs box12112_7_gram184_run0 0 0 2 3 (62483031798634) false = box12112_7_gram184_left := by decide +kernel

private def box12112_7_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram184_run0 0 0 2 3 (62483031798634) true).map Grid.toRows)
private def box12112_7_gram184_right : Option (Grid 12) := box12112_7_gram184_rightRows.map Grid.ofRows
private theorem box12112_7_gram184_right_eq : splitChild? row12112Orientation.signs box12112_7_gram184_run0 0 0 2 3 (62483031798634) true = box12112_7_gram184_right := by decide +kernel

private def box12112_7_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram184_left.bind (run row12112Orientation.signs 32 0x86418431432142968196619464839183816393628491432186904210429692866194918381638063936290629071403186906480928690627132849143919071869092867285918393629062713270328690928690717521869072857532713270329071403172857532703243917285728391837183936290628652815280528632753265328132613251326032503292712130))).map Grid.toRows)
private def box12112_7_gram185_run0 : Option (Grid 12) := box12112_7_gram185_run0Rows.map Grid.ofRows
private theorem box12112_7_gram185_run0_eq : (box12112_7_gram184_left.bind (run row12112Orientation.signs 32 0x86418431432142968196619464839183816393628491432186904210429692866194918381638063936290629071403186906480928690627132849143919071869092867285918393629062713270328690928690717521869072857532713270329071403172857532703243917285728391837183936290628652815280528632753265328132613251326032503292712130)) = box12112_7_gram185_run0 := by decide +kernel

private def box12112_7_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram185_run0.bind (run row12112Orientation.signs 32 0x864184314321429681966194648391838163936284914321869042104296928661949183816380639362906290714031869064809286906271328491439190718690928672859183936290627132703286909286))).map Grid.toRows)
private def box12112_7_gram185_run32 : Option (Grid 12) := box12112_7_gram185_run32Rows.map Grid.ofRows
private theorem box12112_7_gram185_run32_eq : (box12112_7_gram185_run0.bind (run row12112Orientation.signs 32 0x864184314321429681966194648391838163936284914321869042104296928661949183816380639362906290714031869064809286906271328491439190718690928672859183936290627132703286909286)) = box12112_7_gram185_run32 := by decide +kernel

private def box12112_7_gram185_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram185_run32.bind (run row12112Orientation.signs 10 0x8641843143214296819661946483918381639362))).map Grid.toRows)
private def box12112_7_gram185_run64 : Option (Grid 12) := box12112_7_gram185_run64Rows.map Grid.ofRows
private theorem box12112_7_gram185_run64_eq : (box12112_7_gram185_run32.bind (run row12112Orientation.signs 10 0x8641843143214296819661946483918381639362)) = box12112_7_gram185_run64 := by decide +kernel

private theorem box12112_7_gram185_run : box12112_7_gram184_left.bind (run row12112Orientation.signs 74 0x86418431432142968196619464839183816393628491432186904210429692866194918381638063936290629071403186906480928690627132849143919071869092867285918393629062713270328690928690717521869072857532713270329071403172857532703243917285728391837183936290628652815280528632753265328132613251326032503292712130) = box12112_7_gram185_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0x86418431432142968196619464839183816393628491432186904210429692866194918381638063936290629071403186906480928690627132849143919071869092867285918393629062713270328690928690717521869072857532713270329071403172857532703243917285728391837183936290628652815280528632753265328132613251326032503292712130 box12112_7_gram185_run0_eq (run_from_eq row12112Orientation.signs 32 10 0x864184314321429681966194648391838163936284914321869042104296928661949183816380639362906290714031869064809286906271328491439190718690928672859183936290627132703286909286 box12112_7_gram185_run32_eq (box12112_7_gram185_run64_eq))

def box12112_7_gram185 : Tree 12 := .close 74 0x86418431432142968196619464839183816393628491432186904210429692866194918381638063936290629071403186906480928690627132849143919071869092867285918393629062713270328690928690717521869072857532713270329071403172857532703243917285728391837183936290628652815280528632753265328132613251326032503292712130
private theorem box12112_7_gram185_checked : box12112_7_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram184_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram185_run (by decide +kernel)

private def box12112_7_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram184_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130))).map Grid.toRows)
private def box12112_7_gram186_run0 : Option (Grid 12) := box12112_7_gram186_run0Rows.map Grid.ofRows
private theorem box12112_7_gram186_run0_eq : (box12112_7_gram184_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130)) = box12112_7_gram186_run0 := by decide +kernel

private theorem box12112_7_gram186_run : box12112_7_gram184_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130) = box12112_7_gram186_run0 :=
  box12112_7_gram186_run0_eq

def box12112_7_gram186 : Tree 12 := .close 6 0x829692868692863292712130
private theorem box12112_7_gram186_checked : box12112_7_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram184_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram186_run (by decide +kernel)

def box12112_7_gram184 : Tree 12 := .split 7 0x7285752172857521728391838132 2 3 (62483031798634) box12112_7_gram185 box12112_7_gram186
private theorem box12112_7_gram184_checked : box12112_7_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram183_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram184_run box12112_7_gram184_left_eq box12112_7_gram184_right_eq box12112_7_gram185_checked box12112_7_gram186_checked

private theorem box12112_7_gram187_run : box12112_7_gram183_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram183_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram183_right

private def box12112_7_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram183_right 0 0 2 3 (62483031798634) false).map Grid.toRows)
private def box12112_7_gram187_left : Option (Grid 12) := box12112_7_gram187_leftRows.map Grid.ofRows
private theorem box12112_7_gram187_left_eq : splitChild? row12112Orientation.signs box12112_7_gram183_right 0 0 2 3 (62483031798634) false = box12112_7_gram187_left := by decide +kernel

private def box12112_7_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram183_right 0 0 2 3 (62483031798634) true).map Grid.toRows)
private def box12112_7_gram187_right : Option (Grid 12) := box12112_7_gram187_rightRows.map Grid.ofRows
private theorem box12112_7_gram187_right_eq : splitChild? row12112Orientation.signs box12112_7_gram183_right 0 0 2 3 (62483031798634) true = box12112_7_gram187_right := by decide +kernel

private def box12112_7_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram187_left.bind (run row12112Orientation.signs 9 0x92717285b162865265328132613251322130))).map Grid.toRows)
private def box12112_7_gram188_run0 : Option (Grid 12) := box12112_7_gram188_run0Rows.map Grid.ofRows
private theorem box12112_7_gram188_run0_eq : (box12112_7_gram187_left.bind (run row12112Orientation.signs 9 0x92717285b162865265328132613251322130)) = box12112_7_gram188_run0 := by decide +kernel

private theorem box12112_7_gram188_run : box12112_7_gram187_left.bind (run row12112Orientation.signs 9 0x92717285b162865265328132613251322130) = box12112_7_gram188_run0 :=
  box12112_7_gram188_run0_eq

private def box12112_7_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram188_run0 0 0 3 6 (196549327751) false).map Grid.toRows)
private def box12112_7_gram188_left : Option (Grid 12) := box12112_7_gram188_leftRows.map Grid.ofRows
private theorem box12112_7_gram188_left_eq : splitChild? row12112Orientation.signs box12112_7_gram188_run0 0 0 3 6 (196549327751) false = box12112_7_gram188_left := by decide +kernel

private def box12112_7_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram188_run0 0 0 3 6 (196549327751) true).map Grid.toRows)
private def box12112_7_gram188_right : Option (Grid 12) := box12112_7_gram188_rightRows.map Grid.ofRows
private theorem box12112_7_gram188_right_eq : splitChild? row12112Orientation.signs box12112_7_gram188_run0 0 0 3 6 (196549327751) true = box12112_7_gram188_right := by decide +kernel

private def box12112_7_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram188_left.bind (run row12112Orientation.signs 25 0x7196917676b3b372b321b1a5b563b263b372b172b263b372b263b3727632713272837263a19476839183b263936265326132))).map Grid.toRows)
private def box12112_7_gram189_run0 : Option (Grid 12) := box12112_7_gram189_run0Rows.map Grid.ofRows
private theorem box12112_7_gram189_run0_eq : (box12112_7_gram188_left.bind (run row12112Orientation.signs 25 0x7196917676b3b372b321b1a5b563b263b372b172b263b372b263b3727632713272837263a19476839183b263936265326132)) = box12112_7_gram189_run0 := by decide +kernel

private theorem box12112_7_gram189_run : box12112_7_gram188_left.bind (run row12112Orientation.signs 25 0x7196917676b3b372b321b1a5b563b263b372b172b263b372b263b3727632713272837263a19476839183b263936265326132) = box12112_7_gram189_run0 :=
  box12112_7_gram189_run0_eq

def box12112_7_gram189 : Tree 12 := .close 25 0x7196917676b3b372b321b1a5b563b263b372b172b263b372b263b3727632713272837263a19476839183b263936265326132
private theorem box12112_7_gram189_checked : box12112_7_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram188_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram189_run (by decide +kernel)

private def box12112_7_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram188_right.bind (run row12112Orientation.signs 31 0x7196918691a486b376b3b873b372a152a2b1b321b1a5b563b263b372b172b263b372813271327283726381638632a19476839183b2639362865265326132))).map Grid.toRows)
private def box12112_7_gram190_run0 : Option (Grid 12) := box12112_7_gram190_run0Rows.map Grid.ofRows
private theorem box12112_7_gram190_run0_eq : (box12112_7_gram188_right.bind (run row12112Orientation.signs 31 0x7196918691a486b376b3b873b372a152a2b1b321b1a5b563b263b372b172b263b372813271327283726381638632a19476839183b2639362865265326132)) = box12112_7_gram190_run0 := by decide +kernel

private theorem box12112_7_gram190_run : box12112_7_gram188_right.bind (run row12112Orientation.signs 31 0x7196918691a486b376b3b873b372a152a2b1b321b1a5b563b263b372b172b263b372813271327283726381638632a19476839183b2639362865265326132) = box12112_7_gram190_run0 :=
  box12112_7_gram190_run0_eq

def box12112_7_gram190 : Tree 12 := .close 31 0x7196918691a486b376b3b873b372a152a2b1b321b1a5b563b263b372b172b263b372813271327283726381638632a19476839183b2639362865265326132
private theorem box12112_7_gram190_checked : box12112_7_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram188_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram190_run (by decide +kernel)

def box12112_7_gram188 : Tree 12 := .split 9 0x92717285b162865265328132613251322130 3 6 (196549327751) box12112_7_gram189 box12112_7_gram190
private theorem box12112_7_gram188_checked : box12112_7_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram187_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram188_run box12112_7_gram188_left_eq box12112_7_gram188_right_eq box12112_7_gram189_checked box12112_7_gram190_checked

private def box12112_7_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram187_right.bind (run row12112Orientation.signs 16 0x9071703290217285927175217683728391838652863265328132513272302130))).map Grid.toRows)
private def box12112_7_gram191_run0 : Option (Grid 12) := box12112_7_gram191_run0Rows.map Grid.ofRows
private theorem box12112_7_gram191_run0_eq : (box12112_7_gram187_right.bind (run row12112Orientation.signs 16 0x9071703290217285927175217683728391838652863265328132513272302130)) = box12112_7_gram191_run0 := by decide +kernel

private theorem box12112_7_gram191_run : box12112_7_gram187_right.bind (run row12112Orientation.signs 16 0x9071703290217285927175217683728391838652863265328132513272302130) = box12112_7_gram191_run0 :=
  box12112_7_gram191_run0_eq

private def box12112_7_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram191_run0 0 0 3 6 (196549327751) false).map Grid.toRows)
private def box12112_7_gram191_left : Option (Grid 12) := box12112_7_gram191_leftRows.map Grid.ofRows
private theorem box12112_7_gram191_left_eq : splitChild? row12112Orientation.signs box12112_7_gram191_run0 0 0 3 6 (196549327751) false = box12112_7_gram191_left := by decide +kernel

private def box12112_7_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram191_run0 0 0 3 6 (196549327751) true).map Grid.toRows)
private def box12112_7_gram191_right : Option (Grid 12) := box12112_7_gram191_rightRows.map Grid.ofRows
private theorem box12112_7_gram191_right_eq : splitChild? row12112Orientation.signs box12112_7_gram191_run0 0 0 3 6 (196549327751) true = box12112_7_gram191_right := by decide +kernel

private def box12112_7_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram191_left.bind (run row12112Orientation.signs 32 0x21b7b1a5b563b26372636582b37271325132869053867683b2637263806365828690b37676839062907186909286718381638063706390718690a1947683918370639362b162906286327632653261326032))).map Grid.toRows)
private def box12112_7_gram192_run0 : Option (Grid 12) := box12112_7_gram192_run0Rows.map Grid.ofRows
private theorem box12112_7_gram192_run0_eq : (box12112_7_gram191_left.bind (run row12112Orientation.signs 32 0x21b7b1a5b563b26372636582b37271325132869053867683b2637263806365828690b37676839062907186909286718381638063706390718690a1947683918370639362b162906286327632653261326032)) = box12112_7_gram192_run0 := by decide +kernel

private def box12112_7_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram192_run0.bind (run row12112Orientation.signs 9 0x21b7b1a5b563b26372636582b37271325132))).map Grid.toRows)
private def box12112_7_gram192_run32 : Option (Grid 12) := box12112_7_gram192_run32Rows.map Grid.ofRows
private theorem box12112_7_gram192_run32_eq : (box12112_7_gram192_run0.bind (run row12112Orientation.signs 9 0x21b7b1a5b563b26372636582b37271325132)) = box12112_7_gram192_run32 := by decide +kernel

private theorem box12112_7_gram192_run : box12112_7_gram191_left.bind (run row12112Orientation.signs 41 0x21b7b1a5b563b26372636582b37271325132869053867683b2637263806365828690b37676839062907186909286718381638063706390718690a1947683918370639362b162906286327632653261326032) = box12112_7_gram192_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x21b7b1a5b563b26372636582b37271325132869053867683b2637263806365828690b37676839062907186909286718381638063706390718690a1947683918370639362b162906286327632653261326032 box12112_7_gram192_run0_eq (box12112_7_gram192_run32_eq)

def box12112_7_gram192 : Tree 12 := .close 41 0x21b7b1a5b563b26372636582b37271325132869053867683b2637263806365828690b37676839062907186909286718381638063706390718690a1947683918370639362b162906286327632653261326032
private theorem box12112_7_gram192_checked : box12112_7_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram191_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram192_run (by decide +kernel)

private def box12112_7_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram191_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183b563b263b372936265327132513292715386b2637263b372869076837183b26372638163806390718690b3767683718381638063907186907183816380637063907186907683918370639362b1629062653261326032))).map Grid.toRows)
private def box12112_7_gram193_run0 : Option (Grid 12) := box12112_7_gram193_run0Rows.map Grid.ofRows
private theorem box12112_7_gram193_run0_eq : (box12112_7_gram191_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a1949183b563b263b372936265327132513292715386b2637263b372869076837183b26372638163806390718690b3767683718381638063907186907183816380637063907186907683918370639362b1629062653261326032)) = box12112_7_gram193_run0 := by decide +kernel

private def box12112_7_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram193_run0.bind (run row12112Orientation.signs 15 0x21b7b1a5a1949183b563b263b372936265327132513292715386b2637263))).map Grid.toRows)
private def box12112_7_gram193_run32 : Option (Grid 12) := box12112_7_gram193_run32Rows.map Grid.ofRows
private theorem box12112_7_gram193_run32_eq : (box12112_7_gram193_run0.bind (run row12112Orientation.signs 15 0x21b7b1a5a1949183b563b263b372936265327132513292715386b2637263)) = box12112_7_gram193_run32 := by decide +kernel

private theorem box12112_7_gram193_run : box12112_7_gram191_right.bind (run row12112Orientation.signs 47 0x21b7b1a5a1949183b563b263b372936265327132513292715386b2637263b372869076837183b26372638163806390718690b3767683718381638063907186907183816380637063907186907683918370639362b1629062653261326032) = box12112_7_gram193_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x21b7b1a5a1949183b563b263b372936265327132513292715386b2637263b372869076837183b26372638163806390718690b3767683718381638063907186907183816380637063907186907683918370639362b1629062653261326032 box12112_7_gram193_run0_eq (box12112_7_gram193_run32_eq)

def box12112_7_gram193 : Tree 12 := .close 47 0x21b7b1a5a1949183b563b263b372936265327132513292715386b2637263b372869076837183b26372638163806390718690b3767683718381638063907186907183816380637063907186907683918370639362b1629062653261326032
private theorem box12112_7_gram193_checked : box12112_7_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram191_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram193_run (by decide +kernel)

def box12112_7_gram191 : Tree 12 := .split 16 0x9071703290217285927175217683728391838652863265328132513272302130 3 6 (196549327751) box12112_7_gram192 box12112_7_gram193
private theorem box12112_7_gram191_checked : box12112_7_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram187_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram191_run box12112_7_gram191_left_eq box12112_7_gram191_right_eq box12112_7_gram192_checked box12112_7_gram193_checked

def box12112_7_gram187 : Tree 12 := .split 0 0x0 2 3 (62483031798634) box12112_7_gram188 box12112_7_gram191
private theorem box12112_7_gram187_checked : box12112_7_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram183_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram187_run box12112_7_gram187_left_eq box12112_7_gram187_right_eq box12112_7_gram188_checked box12112_7_gram191_checked

def box12112_7_gram183 : Tree 12 := .split 1 0x9362 2 8 (-134803401766389) box12112_7_gram184 box12112_7_gram187
private theorem box12112_7_gram183_checked : box12112_7_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram171_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram183_run box12112_7_gram183_left_eq box12112_7_gram183_right_eq box12112_7_gram184_checked box12112_7_gram187_checked

def box12112_7_gram171 : Tree 12 := .split 8 0x92715120728350636532513260322130 3 6 (-11866337580396) box12112_7_gram172 box12112_7_gram183
theorem box12112_7_gram171_checked : box12112_7_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram143_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram171_run box12112_7_gram171_left_eq box12112_7_gram171_right_eq box12112_7_gram172_checked box12112_7_gram183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
