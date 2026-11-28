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
private theorem box12112_7_gram492_run : box12112_7_gram304_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram304_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram304_right

private def box12112_7_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram304_right 0 0 2 8 (-111315993433103) false).map Grid.toRows)
private def box12112_7_gram492_left : Option (Grid 12) := box12112_7_gram492_leftRows.map Grid.ofRows
private theorem box12112_7_gram492_left_eq : splitChild? row12112Orientation.signs box12112_7_gram304_right 0 0 2 8 (-111315993433103) false = box12112_7_gram492_left := by decide +kernel

private def box12112_7_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram304_right 0 0 2 8 (-111315993433103) true).map Grid.toRows)
private def box12112_7_gram492_right : Option (Grid 12) := box12112_7_gram492_rightRows.map Grid.ofRows
private theorem box12112_7_gram492_right_eq : splitChild? row12112Orientation.signs box12112_7_gram304_right 0 0 2 8 (-111315993433103) true = box12112_7_gram492_right := by decide +kernel

private def box12112_7_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram492_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
private def box12112_7_gram493_run0 : Option (Grid 12) := box12112_7_gram493_run0Rows.map Grid.ofRows
private theorem box12112_7_gram493_run0_eq : (box12112_7_gram492_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_7_gram493_run0 := by decide +kernel

private theorem box12112_7_gram493_run : box12112_7_gram492_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_7_gram493_run0 :=
  box12112_7_gram493_run0_eq

private def box12112_7_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram493_run0 0 0 2 3 (77521922364859) false).map Grid.toRows)
private def box12112_7_gram493_left : Option (Grid 12) := box12112_7_gram493_leftRows.map Grid.ofRows
private theorem box12112_7_gram493_left_eq : splitChild? row12112Orientation.signs box12112_7_gram493_run0 0 0 2 3 (77521922364859) false = box12112_7_gram493_left := by decide +kernel

private def box12112_7_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram493_run0 0 0 2 3 (77521922364859) true).map Grid.toRows)
private def box12112_7_gram493_right : Option (Grid 12) := box12112_7_gram493_rightRows.map Grid.ofRows
private theorem box12112_7_gram493_right_eq : splitChild? row12112Orientation.signs box12112_7_gram493_run0 0 0 2 3 (77521922364859) true = box12112_7_gram493_right := by decide +kernel

private theorem box12112_7_gram494_run : box12112_7_gram493_left.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram493_left :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram493_left

private def box12112_7_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram493_left 0 0 3 6 (157014079133658) false).map Grid.toRows)
private def box12112_7_gram494_left : Option (Grid 12) := box12112_7_gram494_leftRows.map Grid.ofRows
private theorem box12112_7_gram494_left_eq : splitChild? row12112Orientation.signs box12112_7_gram493_left 0 0 3 6 (157014079133658) false = box12112_7_gram494_left := by decide +kernel

private def box12112_7_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram493_left 0 0 3 6 (157014079133658) true).map Grid.toRows)
private def box12112_7_gram494_right : Option (Grid 12) := box12112_7_gram494_rightRows.map Grid.ofRows
private theorem box12112_7_gram494_right_eq : splitChild? row12112Orientation.signs box12112_7_gram493_left 0 0 3 6 (157014079133658) true = box12112_7_gram494_right := by decide +kernel

private def box12112_7_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram494_left.bind (run row12112Orientation.signs 32 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b387b873b362b387b873b173b263b362b387b873b263b362b2636130))).map Grid.toRows)
private def box12112_7_gram495_run0 : Option (Grid 12) := box12112_7_gram495_run0Rows.map Grid.ofRows
private theorem box12112_7_gram495_run0_eq : (box12112_7_gram494_left.bind (run row12112Orientation.signs 32 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b387b873b362b387b873b173b263b362b387b873b263b362b2636130)) = box12112_7_gram495_run0 := by decide +kernel

private theorem box12112_7_gram495_run : box12112_7_gram494_left.bind (run row12112Orientation.signs 32 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b387b873b362b387b873b173b263b362b387b873b263b362b2636130) = box12112_7_gram495_run0 :=
  box12112_7_gram495_run0_eq

private def box12112_7_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram495_run0 0 0 2 8 (-154492962932724) false).map Grid.toRows)
private def box12112_7_gram495_left : Option (Grid 12) := box12112_7_gram495_leftRows.map Grid.ofRows
private theorem box12112_7_gram495_left_eq : splitChild? row12112Orientation.signs box12112_7_gram495_run0 0 0 2 8 (-154492962932724) false = box12112_7_gram495_left := by decide +kernel

private def box12112_7_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram495_run0 0 0 2 8 (-154492962932724) true).map Grid.toRows)
private def box12112_7_gram495_right : Option (Grid 12) := box12112_7_gram495_rightRows.map Grid.ofRows
private theorem box12112_7_gram495_right_eq : splitChild? row12112Orientation.signs box12112_7_gram495_run0 0 0 2 8 (-154492962932724) true = box12112_7_gram495_right := by decide +kernel

private def box12112_7_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram495_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b2636582b362))).map Grid.toRows)
private def box12112_7_gram496_run0 : Option (Grid 12) := box12112_7_gram496_run0Rows.map Grid.ofRows
private theorem box12112_7_gram496_run0_eq : (box12112_7_gram495_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b2636582b362)) = box12112_7_gram496_run0 := by decide +kernel

private def box12112_7_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram496_run0.bind (run row12112Orientation.signs 28 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873))).map Grid.toRows)
private def box12112_7_gram496_run32 : Option (Grid 12) := box12112_7_gram496_run32Rows.map Grid.ofRows
private theorem box12112_7_gram496_run32_eq : (box12112_7_gram496_run0.bind (run row12112Orientation.signs 28 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873)) = box12112_7_gram496_run32 := by decide +kernel

private theorem box12112_7_gram496_run : box12112_7_gram495_left.bind (run row12112Orientation.signs 60 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b2636582b362) = box12112_7_gram496_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b2636582b362 box12112_7_gram496_run0_eq (box12112_7_gram496_run32_eq)

private def box12112_7_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram496_run32 0 0 3 6 (132888305317364) false).map Grid.toRows)
private def box12112_7_gram496_left : Option (Grid 12) := box12112_7_gram496_leftRows.map Grid.ofRows
private theorem box12112_7_gram496_left_eq : splitChild? row12112Orientation.signs box12112_7_gram496_run32 0 0 3 6 (132888305317364) false = box12112_7_gram496_left := by decide +kernel

private def box12112_7_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram496_run32 0 0 3 6 (132888305317364) true).map Grid.toRows)
private def box12112_7_gram496_right : Option (Grid 12) := box12112_7_gram496_rightRows.map Grid.ofRows
private theorem box12112_7_gram496_right_eq : splitChild? row12112Orientation.signs box12112_7_gram496_run32 0 0 3 6 (132888305317364) true = box12112_7_gram496_right := by decide +kernel

private def box12112_7_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram496_left.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b5a3b563b1729172b3626532a1325132a321213053b8a2b8a3b7b38732b6a8b57285a194b58372837183b873b5637563b2639172b36281526532a132813251328231a721213053b8a2b8a3b7b38732b6a8b5a2857285a19476b3b58372837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b873b5637563b263b3628152813251328231a7212130b38732b65186a8b5a285728576b37283b873b5637563b263b3628132613282315120b38732b6a8b57683b873b563b26350638653b3626532813260322130))).map Grid.toRows)
private def box12112_7_gram497_run0 : Option (Grid 12) := box12112_7_gram497_run0Rows.map Grid.ofRows
private theorem box12112_7_gram497_run0_eq : (box12112_7_gram496_left.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b5a3b563b1729172b3626532a1325132a321213053b8a2b8a3b7b38732b6a8b57285a194b58372837183b873b5637563b2639172b36281526532a132813251328231a721213053b8a2b8a3b7b38732b6a8b5a2857285a19476b3b58372837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b873b5637563b263b3628152813251328231a7212130b38732b65186a8b5a285728576b37283b873b5637563b263b3628132613282315120b38732b6a8b57683b873b563b26350638653b3626532813260322130)) = box12112_7_gram497_run0 := by decide +kernel

private def box12112_7_gram497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram497_run0.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b5a3b563b1729172b3626532a1325132a321213053b8a2b8a3b7b38732b6a8b57285a194b58372837183b873b5637563b2639172b36281526532a132813251328231a721213053b8a2b8a3b7b38732b6a8b5a2857285a19476b3b58372837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b873b5637563b263b3628152813251328231a721))).map Grid.toRows)
private def box12112_7_gram497_run32 : Option (Grid 12) := box12112_7_gram497_run32Rows.map Grid.ofRows
private theorem box12112_7_gram497_run32_eq : (box12112_7_gram497_run0.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b5a3b563b1729172b3626532a1325132a321213053b8a2b8a3b7b38732b6a8b57285a194b58372837183b873b5637563b2639172b36281526532a132813251328231a721213053b8a2b8a3b7b38732b6a8b5a2857285a19476b3b58372837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b873b5637563b263b3628152813251328231a721)) = box12112_7_gram497_run32 := by decide +kernel

private def box12112_7_gram497_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram497_run32.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b5a3b563b1729172b3626532a1325132a321213053b8a2b8a3b7b38732b6a8b57285a194b58372837183b873b5637563b2639172b36281526532a132813251328231a721213053b8a2b8a3b7b38732b6a8b5a2857285a19476b3b58372837183b873b563))).map Grid.toRows)
private def box12112_7_gram497_run64 : Option (Grid 12) := box12112_7_gram497_run64Rows.map Grid.ofRows
private theorem box12112_7_gram497_run64_eq : (box12112_7_gram497_run32.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a194b5a3b563b1729172b3626532a1325132a321213053b8a2b8a3b7b38732b6a8b57285a194b58372837183b873b5637563b2639172b36281526532a132813251328231a721213053b8a2b8a3b7b38732b6a8b5a2857285a19476b3b58372837183b873b563)) = box12112_7_gram497_run64 := by decide +kernel

private def box12112_7_gram497_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram497_run64.bind (run row12112Orientation.signs 23 0x8032325151bab1a5a194b5a3b563b1729172b3626532a1325132a321213053b8a2b8a3b7b38732b6a8b57285a194))).map Grid.toRows)
private def box12112_7_gram497_run96 : Option (Grid 12) := box12112_7_gram497_run96Rows.map Grid.ofRows
private theorem box12112_7_gram497_run96_eq : (box12112_7_gram497_run64.bind (run row12112Orientation.signs 23 0x8032325151bab1a5a194b5a3b563b1729172b3626532a1325132a321213053b8a2b8a3b7b38732b6a8b57285a194)) = box12112_7_gram497_run96 := by decide +kernel

private theorem box12112_7_gram497_run : box12112_7_gram496_left.bind (run row12112Orientation.signs 119 0x8032325151bab1a5a194b5a3b563b1729172b3626532a1325132a321213053b8a2b8a3b7b38732b6a8b57285a194b58372837183b873b5637563b2639172b36281526532a132813251328231a721213053b8a2b8a3b7b38732b6a8b5a2857285a19476b3b58372837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b873b5637563b263b3628152813251328231a7212130b38732b65186a8b5a285728576b37283b873b5637563b263b3628132613282315120b38732b6a8b57683b873b563b26350638653b3626532813260322130) = box12112_7_gram497_run96 :=
  run_from_eq row12112Orientation.signs 32 87 0x8032325151bab1a5a194b5a3b563b1729172b3626532a1325132a321213053b8a2b8a3b7b38732b6a8b57285a194b58372837183b873b5637563b2639172b36281526532a132813251328231a721213053b8a2b8a3b7b38732b6a8b5a2857285a19476b3b58372837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b873b5637563b263b3628152813251328231a7212130b38732b65186a8b5a285728576b37283b873b5637563b263b3628132613282315120b38732b6a8b57683b873b563b26350638653b3626532813260322130 box12112_7_gram497_run0_eq (run_from_eq row12112Orientation.signs 32 55 0x8032325151bab1a5a194b5a3b563b1729172b3626532a1325132a321213053b8a2b8a3b7b38732b6a8b57285a194b58372837183b873b5637563b2639172b36281526532a132813251328231a721213053b8a2b8a3b7b38732b6a8b5a2857285a19476b3b58372837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b873b5637563b263b3628152813251328231a721 box12112_7_gram497_run32_eq (run_from_eq row12112Orientation.signs 32 23 0x8032325151bab1a5a194b5a3b563b1729172b3626532a1325132a321213053b8a2b8a3b7b38732b6a8b57285a194b58372837183b873b5637563b2639172b36281526532a132813251328231a721213053b8a2b8a3b7b38732b6a8b5a2857285a19476b3b58372837183b873b563 box12112_7_gram497_run64_eq (box12112_7_gram497_run96_eq)))

def box12112_7_gram497 : Tree 12 := .close 119 0x8032325151bab1a5a194b5a3b563b1729172b3626532a1325132a321213053b8a2b8a3b7b38732b6a8b57285a194b58372837183b873b5637563b2639172b36281526532a132813251328231a721213053b8a2b8a3b7b38732b6a8b5a2857285a19476b3b58372837183b873b5637563b2639172b36281526532a132813251328231a7212130a3b853b8a3b7b38732b6a8b5a285728576b372b3b873b5637563b263b3628152813251328231a7212130b38732b65186a8b5a285728576b37283b873b5637563b263b3628132613282315120b38732b6a8b57683b873b563b26350638653b3626532813260322130
private theorem box12112_7_gram497_checked : box12112_7_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram496_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram497_run (by decide +kernel)

private def box12112_7_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram496_right.bind (run row12112Orientation.signs 6 0x8231213032b6813282312130))).map Grid.toRows)
private def box12112_7_gram498_run0 : Option (Grid 12) := box12112_7_gram498_run0Rows.map Grid.ofRows
private theorem box12112_7_gram498_run0_eq : (box12112_7_gram496_right.bind (run row12112Orientation.signs 6 0x8231213032b6813282312130)) = box12112_7_gram498_run0 := by decide +kernel

private theorem box12112_7_gram498_run : box12112_7_gram496_right.bind (run row12112Orientation.signs 6 0x8231213032b6813282312130) = box12112_7_gram498_run0 :=
  box12112_7_gram498_run0_eq

def box12112_7_gram498 : Tree 12 := .close 6 0x8231213032b6813282312130
private theorem box12112_7_gram498_checked : box12112_7_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram496_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram498_run (by decide +kernel)

def box12112_7_gram496 : Tree 12 := .split 60 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b38732b6b873b2636582b362 3 6 (132888305317364) box12112_7_gram497 box12112_7_gram498
private theorem box12112_7_gram496_checked : box12112_7_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram495_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram496_run box12112_7_gram496_left_eq box12112_7_gram496_right_eq box12112_7_gram497_checked box12112_7_gram498_checked

private def box12112_7_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram495_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362))).map Grid.toRows)
private def box12112_7_gram499_run0 : Option (Grid 12) := box12112_7_gram499_run0Rows.map Grid.ofRows
private theorem box12112_7_gram499_run0_eq : (box12112_7_gram495_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362)) = box12112_7_gram499_run0 := by decide +kernel

private def box12112_7_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram499_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263))).map Grid.toRows)
private def box12112_7_gram499_run32 : Option (Grid 12) := box12112_7_gram499_run32Rows.map Grid.ofRows
private theorem box12112_7_gram499_run32_eq : (box12112_7_gram499_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263)) = box12112_7_gram499_run32 := by decide +kernel

private theorem box12112_7_gram499_run : box12112_7_gram495_right.bind (run row12112Orientation.signs 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362) = box12112_7_gram499_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 box12112_7_gram499_run0_eq (box12112_7_gram499_run32_eq)

private def box12112_7_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram499_run32 0 0 3 6 (132888305317364) false).map Grid.toRows)
private def box12112_7_gram499_left : Option (Grid 12) := box12112_7_gram499_leftRows.map Grid.ofRows
private theorem box12112_7_gram499_left_eq : splitChild? row12112Orientation.signs box12112_7_gram499_run32 0 0 3 6 (132888305317364) false = box12112_7_gram499_left := by decide +kernel

private def box12112_7_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram499_run32 0 0 3 6 (132888305317364) true).map Grid.toRows)
private def box12112_7_gram499_right : Option (Grid 12) := box12112_7_gram499_rightRows.map Grid.ofRows
private theorem box12112_7_gram499_right_eq : splitChild? row12112Orientation.signs box12112_7_gram499_run32 0 0 3 6 (132888305317364) true = box12112_7_gram499_right := by decide +kernel

private def box12112_7_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram499_left.bind (run row12112Orientation.signs 18 0x32b6b273b36232b672857563b263b372728576b372b37563b2637263b36265327683b263))).map Grid.toRows)
private def box12112_7_gram500_run0 : Option (Grid 12) := box12112_7_gram500_run0Rows.map Grid.ofRows
private theorem box12112_7_gram500_run0_eq : (box12112_7_gram499_left.bind (run row12112Orientation.signs 18 0x32b6b273b36232b672857563b263b372728576b372b37563b2637263b36265327683b263)) = box12112_7_gram500_run0 := by decide +kernel

private theorem box12112_7_gram500_run : box12112_7_gram499_left.bind (run row12112Orientation.signs 18 0x32b6b273b36232b672857563b263b372728576b372b37563b2637263b36265327683b263) = box12112_7_gram500_run0 :=
  box12112_7_gram500_run0_eq

def box12112_7_gram500 : Tree 12 := .close 18 0x32b6b273b36232b672857563b263b372728576b372b37563b2637263b36265327683b263
private theorem box12112_7_gram500_checked : box12112_7_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram499_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram500_run (by decide +kernel)

private def box12112_7_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram499_right.bind (run row12112Orientation.signs 14 0xb365b583b873b362653253b8b38732b6b286b873b5638653b3626532))).map Grid.toRows)
private def box12112_7_gram501_run0 : Option (Grid 12) := box12112_7_gram501_run0Rows.map Grid.ofRows
private theorem box12112_7_gram501_run0_eq : (box12112_7_gram499_right.bind (run row12112Orientation.signs 14 0xb365b583b873b362653253b8b38732b6b286b873b5638653b3626532)) = box12112_7_gram501_run0 := by decide +kernel

private theorem box12112_7_gram501_run : box12112_7_gram499_right.bind (run row12112Orientation.signs 14 0xb365b583b873b362653253b8b38732b6b286b873b5638653b3626532) = box12112_7_gram501_run0 :=
  box12112_7_gram501_run0_eq

def box12112_7_gram501 : Tree 12 := .close 14 0xb365b583b873b362653253b8b38732b6b286b873b5638653b3626532
private theorem box12112_7_gram501_checked : box12112_7_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram499_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram501_run (by decide +kernel)

def box12112_7_gram499 : Tree 12 := .split 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 3 6 (132888305317364) box12112_7_gram500 box12112_7_gram501
private theorem box12112_7_gram499_checked : box12112_7_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram495_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram499_run box12112_7_gram499_left_eq box12112_7_gram499_right_eq box12112_7_gram500_checked box12112_7_gram501_checked

def box12112_7_gram495 : Tree 12 := .split 32 0xb38732b6b8738673b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b387b873b362b387b873b173b263b362b387b873b263b362b2636130 2 8 (-154492962932724) box12112_7_gram496 box12112_7_gram499
private theorem box12112_7_gram495_checked : box12112_7_gram495.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram494_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram495_run box12112_7_gram495_left_eq box12112_7_gram495_right_eq box12112_7_gram496_checked box12112_7_gram499_checked

private def box12112_7_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram494_right.bind (run row12112Orientation.signs 6 0x806386528231213032b66583))).map Grid.toRows)
private def box12112_7_gram502_run0 : Option (Grid 12) := box12112_7_gram502_run0Rows.map Grid.ofRows
private theorem box12112_7_gram502_run0_eq : (box12112_7_gram494_right.bind (run row12112Orientation.signs 6 0x806386528231213032b66583)) = box12112_7_gram502_run0 := by decide +kernel

private theorem box12112_7_gram502_run : box12112_7_gram494_right.bind (run row12112Orientation.signs 6 0x806386528231213032b66583) = box12112_7_gram502_run0 :=
  box12112_7_gram502_run0_eq

def box12112_7_gram502 : Tree 12 := .close 6 0x806386528231213032b66583
private theorem box12112_7_gram502_checked : box12112_7_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram494_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram502_run (by decide +kernel)

def box12112_7_gram494 : Tree 12 := .split 0 0x0 3 6 (157014079133658) box12112_7_gram495 box12112_7_gram502
private theorem box12112_7_gram494_checked : box12112_7_gram494.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram493_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram494_run box12112_7_gram494_left_eq box12112_7_gram494_right_eq box12112_7_gram495_checked box12112_7_gram502_checked

private def box12112_7_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram493_right.bind (run row12112Orientation.signs 21 0x32106582b062813260322130321086739271823176212130612032108132613221303210728372302130))).map Grid.toRows)
private def box12112_7_gram503_run0 : Option (Grid 12) := box12112_7_gram503_run0Rows.map Grid.ofRows
private theorem box12112_7_gram503_run0_eq : (box12112_7_gram493_right.bind (run row12112Orientation.signs 21 0x32106582b062813260322130321086739271823176212130612032108132613221303210728372302130)) = box12112_7_gram503_run0 := by decide +kernel

private theorem box12112_7_gram503_run : box12112_7_gram493_right.bind (run row12112Orientation.signs 21 0x32106582b062813260322130321086739271823176212130612032108132613221303210728372302130) = box12112_7_gram503_run0 :=
  box12112_7_gram503_run0_eq

private def box12112_7_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram503_run0 0 0 3 6 (157014079133658) false).map Grid.toRows)
private def box12112_7_gram503_left : Option (Grid 12) := box12112_7_gram503_leftRows.map Grid.ofRows
private theorem box12112_7_gram503_left_eq : splitChild? row12112Orientation.signs box12112_7_gram503_run0 0 0 3 6 (157014079133658) false = box12112_7_gram503_left := by decide +kernel

private def box12112_7_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram503_run0 0 0 3 6 (157014079133658) true).map Grid.toRows)
private def box12112_7_gram503_right : Option (Grid 12) := box12112_7_gram503_rightRows.map Grid.ofRows
private theorem box12112_7_gram503_right_eq : splitChild? row12112Orientation.signs box12112_7_gram503_run0 0 0 3 6 (157014079133658) true = box12112_7_gram503_right := by decide +kernel

private def box12112_7_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram503_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2634031b387b8734391b3629362513292715186b173b26386539162516265326132))).map Grid.toRows)
private def box12112_7_gram504_run0 : Option (Grid 12) := box12112_7_gram504_run0Rows.map Grid.ofRows
private theorem box12112_7_gram504_run0_eq : (box12112_7_gram503_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2634031b387b8734391b3629362513292715186b173b26386539162516265326132)) = box12112_7_gram504_run0 := by decide +kernel

private def box12112_7_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram504_run0.bind (run row12112Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12112_7_gram504_run32 : Option (Grid 12) := box12112_7_gram504_run32Rows.map Grid.ofRows
private theorem box12112_7_gram504_run32_eq : (box12112_7_gram504_run0.bind (run row12112Orientation.signs 1 0xb387)) = box12112_7_gram504_run32 := by decide +kernel

private theorem box12112_7_gram504_run : box12112_7_gram503_left.bind (run row12112Orientation.signs 33 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2634031b387b8734391b3629362513292715186b173b26386539162516265326132) = box12112_7_gram504_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2634031b387b8734391b3629362513292715186b173b26386539162516265326132 box12112_7_gram504_run0_eq (box12112_7_gram504_run32_eq)

private def box12112_7_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram504_run32 0 0 3 6 (132888305317364) false).map Grid.toRows)
private def box12112_7_gram504_left : Option (Grid 12) := box12112_7_gram504_leftRows.map Grid.ofRows
private theorem box12112_7_gram504_left_eq : splitChild? row12112Orientation.signs box12112_7_gram504_run32 0 0 3 6 (132888305317364) false = box12112_7_gram504_left := by decide +kernel

private def box12112_7_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram504_run32 0 0 3 6 (132888305317364) true).map Grid.toRows)
private def box12112_7_gram504_right : Option (Grid 12) := box12112_7_gram504_rightRows.map Grid.ofRows
private theorem box12112_7_gram504_right_eq : splitChild? row12112Orientation.signs box12112_7_gram504_run32 0 0 3 6 (132888305317364) true = box12112_7_gram504_right := by decide +kernel

private def box12112_7_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram504_left.bind (run row12112Orientation.signs 21 0xb263b372b3624031b263b37243917285b263b362936292717521b2637263a19476839162653261326032))).map Grid.toRows)
private def box12112_7_gram505_run0 : Option (Grid 12) := box12112_7_gram505_run0Rows.map Grid.ofRows
private theorem box12112_7_gram505_run0_eq : (box12112_7_gram504_left.bind (run row12112Orientation.signs 21 0xb263b372b3624031b263b37243917285b263b362936292717521b2637263a19476839162653261326032)) = box12112_7_gram505_run0 := by decide +kernel

private theorem box12112_7_gram505_run : box12112_7_gram504_left.bind (run row12112Orientation.signs 21 0xb263b372b3624031b263b37243917285b263b362936292717521b2637263a19476839162653261326032) = box12112_7_gram505_run0 :=
  box12112_7_gram505_run0_eq

private def box12112_7_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram505_run0 0 0 2 8 (-132375370416800) false).map Grid.toRows)
private def box12112_7_gram505_left : Option (Grid 12) := box12112_7_gram505_leftRows.map Grid.ofRows
private theorem box12112_7_gram505_left_eq : splitChild? row12112Orientation.signs box12112_7_gram505_run0 0 0 2 8 (-132375370416800) false = box12112_7_gram505_left := by decide +kernel

private def box12112_7_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram505_run0 0 0 2 8 (-132375370416800) true).map Grid.toRows)
private def box12112_7_gram505_right : Option (Grid 12) := box12112_7_gram505_rightRows.map Grid.ofRows
private theorem box12112_7_gram505_right_eq : splitChild? row12112Orientation.signs box12112_7_gram505_run0 0 0 2 8 (-132375370416800) true = box12112_7_gram505_right := by decide +kernel

private def box12112_7_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram505_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_7_gram506_run0 : Option (Grid 12) := box12112_7_gram506_run0Rows.map Grid.ofRows
private theorem box12112_7_gram506_run0_eq : (box12112_7_gram505_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_7_gram506_run0 := by decide +kernel

private theorem box12112_7_gram506_run : box12112_7_gram505_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_7_gram506_run0 :=
  box12112_7_gram506_run0_eq

def box12112_7_gram506 : Tree 12 := .close 1 0x8032
private theorem box12112_7_gram506_checked : box12112_7_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram505_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram506_run (by decide +kernel)

private def box12112_7_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram505_right.bind (run row12112Orientation.signs 32 0xb241b421421042a5b1a4b263b372b172b362a152a2b14031b480b1a472b3b873b263b372b172b362a152b1324391b480a2b893b6a8b572b3b873b563b263b063b372b962b36272b3b263b372b3627285b263b372b362))).map Grid.toRows)
private def box12112_7_gram507_run0 : Option (Grid 12) := box12112_7_gram507_run0Rows.map Grid.ofRows
private theorem box12112_7_gram507_run0_eq : (box12112_7_gram505_right.bind (run row12112Orientation.signs 32 0xb241b421421042a5b1a4b263b372b172b362a152a2b14031b480b1a472b3b873b263b372b172b362a152b1324391b480a2b893b6a8b572b3b873b563b263b063b372b962b36272b3b263b372b3627285b263b372b362)) = box12112_7_gram507_run0 := by decide +kernel

private def box12112_7_gram507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram507_run0.bind (run row12112Orientation.signs 11 0xb241b421421042a5b1a4b263b372b172b362a152a2b1))).map Grid.toRows)
private def box12112_7_gram507_run32 : Option (Grid 12) := box12112_7_gram507_run32Rows.map Grid.ofRows
private theorem box12112_7_gram507_run32_eq : (box12112_7_gram507_run0.bind (run row12112Orientation.signs 11 0xb241b421421042a5b1a4b263b372b172b362a152a2b1)) = box12112_7_gram507_run32 := by decide +kernel

private theorem box12112_7_gram507_run : box12112_7_gram505_right.bind (run row12112Orientation.signs 43 0xb241b421421042a5b1a4b263b372b172b362a152a2b14031b480b1a472b3b873b263b372b172b362a152b1324391b480a2b893b6a8b572b3b873b563b263b063b372b962b36272b3b263b372b3627285b263b372b362) = box12112_7_gram507_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb241b421421042a5b1a4b263b372b172b362a152a2b14031b480b1a472b3b873b263b372b172b362a152b1324391b480a2b893b6a8b572b3b873b563b263b063b372b962b36272b3b263b372b3627285b263b372b362 box12112_7_gram507_run0_eq (box12112_7_gram507_run32_eq)

def box12112_7_gram507 : Tree 12 := .close 43 0xb241b421421042a5b1a4b263b372b172b362a152a2b14031b480b1a472b3b873b263b372b172b362a152b1324391b480a2b893b6a8b572b3b873b563b263b063b372b962b36272b3b263b372b3627285b263b372b362
private theorem box12112_7_gram507_checked : box12112_7_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram505_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram507_run (by decide +kernel)

def box12112_7_gram505 : Tree 12 := .split 21 0xb263b372b3624031b263b37243917285b263b362936292717521b2637263a19476839162653261326032 2 8 (-132375370416800) box12112_7_gram506 box12112_7_gram507
private theorem box12112_7_gram505_checked : box12112_7_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram504_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram505_run box12112_7_gram505_left_eq box12112_7_gram505_right_eq box12112_7_gram506_checked box12112_7_gram507_checked

private def box12112_7_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram504_right.bind (run row12112Orientation.signs 32 0x543254b142b14251b421b4802130421054ba51ba32b6b58642a5b1a4a194b583b8738673a953b372b1729172b362a152b132513276216521b480a3b8a2b8a3b7b38793b65386a8b5728572b3b5839583b8738673b073b563b263b063b3629362513292718231762175216521b980a7b8b3875386a8b572b3b8738673b563b26372638163b063b36290627632653261326032))).map Grid.toRows)
private def box12112_7_gram508_run0 : Option (Grid 12) := box12112_7_gram508_run0Rows.map Grid.ofRows
private theorem box12112_7_gram508_run0_eq : (box12112_7_gram504_right.bind (run row12112Orientation.signs 32 0x543254b142b14251b421b4802130421054ba51ba32b6b58642a5b1a4a194b583b8738673a953b372b1729172b362a152b132513276216521b480a3b8a2b8a3b7b38793b65386a8b5728572b3b5839583b8738673b073b563b263b063b3629362513292718231762175216521b980a7b8b3875386a8b572b3b8738673b563b26372638163b063b36290627632653261326032)) = box12112_7_gram508_run0 := by decide +kernel

private def box12112_7_gram508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram508_run0.bind (run row12112Orientation.signs 32 0x543254b142b14251b421b4802130421054ba51ba32b6b58642a5b1a4a194b583b8738673a953b372b1729172b362a152b132513276216521b480a3b8a2b8a3b7b38793b65386a8b5728572b3b5839583b873))).map Grid.toRows)
private def box12112_7_gram508_run32 : Option (Grid 12) := box12112_7_gram508_run32Rows.map Grid.ofRows
private theorem box12112_7_gram508_run32_eq : (box12112_7_gram508_run0.bind (run row12112Orientation.signs 32 0x543254b142b14251b421b4802130421054ba51ba32b6b58642a5b1a4a194b583b8738673a953b372b1729172b362a152b132513276216521b480a3b8a2b8a3b7b38793b65386a8b5728572b3b5839583b873)) = box12112_7_gram508_run32 := by decide +kernel

private def box12112_7_gram508_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram508_run32.bind (run row12112Orientation.signs 9 0x543254b142b14251b421b4802130421054ba))).map Grid.toRows)
private def box12112_7_gram508_run64 : Option (Grid 12) := box12112_7_gram508_run64Rows.map Grid.ofRows
private theorem box12112_7_gram508_run64_eq : (box12112_7_gram508_run32.bind (run row12112Orientation.signs 9 0x543254b142b14251b421b4802130421054ba)) = box12112_7_gram508_run64 := by decide +kernel

private theorem box12112_7_gram508_run : box12112_7_gram504_right.bind (run row12112Orientation.signs 73 0x543254b142b14251b421b4802130421054ba51ba32b6b58642a5b1a4a194b583b8738673a953b372b1729172b362a152b132513276216521b480a3b8a2b8a3b7b38793b65386a8b5728572b3b5839583b8738673b073b563b263b063b3629362513292718231762175216521b980a7b8b3875386a8b572b3b8738673b563b26372638163b063b36290627632653261326032) = box12112_7_gram508_run64 :=
  run_from_eq row12112Orientation.signs 32 41 0x543254b142b14251b421b4802130421054ba51ba32b6b58642a5b1a4a194b583b8738673a953b372b1729172b362a152b132513276216521b480a3b8a2b8a3b7b38793b65386a8b5728572b3b5839583b8738673b073b563b263b063b3629362513292718231762175216521b980a7b8b3875386a8b572b3b8738673b563b26372638163b063b36290627632653261326032 box12112_7_gram508_run0_eq (run_from_eq row12112Orientation.signs 32 9 0x543254b142b14251b421b4802130421054ba51ba32b6b58642a5b1a4a194b583b8738673a953b372b1729172b362a152b132513276216521b480a3b8a2b8a3b7b38793b65386a8b5728572b3b5839583b873 box12112_7_gram508_run32_eq (box12112_7_gram508_run64_eq))

def box12112_7_gram508 : Tree 12 := .close 73 0x543254b142b14251b421b4802130421054ba51ba32b6b58642a5b1a4a194b583b8738673a953b372b1729172b362a152b132513276216521b480a3b8a2b8a3b7b38793b65386a8b5728572b3b5839583b8738673b073b563b263b063b3629362513292718231762175216521b980a7b8b3875386a8b572b3b8738673b563b26372638163b063b36290627632653261326032
private theorem box12112_7_gram508_checked : box12112_7_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram504_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram508_run (by decide +kernel)

def box12112_7_gram504 : Tree 12 := .split 33 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b2634031b387b8734391b3629362513292715186b173b26386539162516265326132 3 6 (132888305317364) box12112_7_gram505 box12112_7_gram508
private theorem box12112_7_gram504_checked : box12112_7_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram503_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram504_run box12112_7_gram504_left_eq box12112_7_gram504_right_eq box12112_7_gram505_checked box12112_7_gram508_checked

private def box12112_7_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram503_right.bind (run row12112Orientation.signs 14 0x60536582638253625062865263528265658360838673653276216130))).map Grid.toRows)
private def box12112_7_gram509_run0 : Option (Grid 12) := box12112_7_gram509_run0Rows.map Grid.ofRows
private theorem box12112_7_gram509_run0_eq : (box12112_7_gram503_right.bind (run row12112Orientation.signs 14 0x60536582638253625062865263528265658360838673653276216130)) = box12112_7_gram509_run0 := by decide +kernel

private theorem box12112_7_gram509_run : box12112_7_gram503_right.bind (run row12112Orientation.signs 14 0x60536582638253625062865263528265658360838673653276216130) = box12112_7_gram509_run0 :=
  box12112_7_gram509_run0_eq

def box12112_7_gram509 : Tree 12 := .close 14 0x60536582638253625062865263528265658360838673653276216130
private theorem box12112_7_gram509_checked : box12112_7_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram503_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram509_run (by decide +kernel)

def box12112_7_gram503 : Tree 12 := .split 21 0x32106582b062813260322130321086739271823176212130612032108132613221303210728372302130 3 6 (157014079133658) box12112_7_gram504 box12112_7_gram509
private theorem box12112_7_gram503_checked : box12112_7_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram493_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram503_run box12112_7_gram503_left_eq box12112_7_gram503_right_eq box12112_7_gram504_checked box12112_7_gram509_checked

def box12112_7_gram493 : Tree 12 := .split 1 0x3280 2 3 (77521922364859) box12112_7_gram494 box12112_7_gram503
private theorem box12112_7_gram493_checked : box12112_7_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram492_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram493_run box12112_7_gram493_left_eq box12112_7_gram493_right_eq box12112_7_gram494_checked box12112_7_gram503_checked

private theorem box12112_7_gram510_run : box12112_7_gram492_right.bind (run row12112Orientation.signs 0 0x0) = box12112_7_gram492_right :=
  run_from_zero row12112Orientation.signs 0 box12112_7_gram492_right

private def box12112_7_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram492_right 0 0 2 3 (83627175105542) false).map Grid.toRows)
private def box12112_7_gram510_left : Option (Grid 12) := box12112_7_gram510_leftRows.map Grid.ofRows
private theorem box12112_7_gram510_left_eq : splitChild? row12112Orientation.signs box12112_7_gram492_right 0 0 2 3 (83627175105542) false = box12112_7_gram510_left := by decide +kernel

private def box12112_7_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram492_right 0 0 2 3 (83627175105542) true).map Grid.toRows)
private def box12112_7_gram510_right : Option (Grid 12) := box12112_7_gram510_rightRows.map Grid.ofRows
private theorem box12112_7_gram510_right_eq : splitChild? row12112Orientation.signs box12112_7_gram492_right 0 0 2 3 (83627175105542) true = box12112_7_gram510_right := by decide +kernel

private def box12112_7_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram510_left.bind (run row12112Orientation.signs 3 0xb387b873b362))).map Grid.toRows)
private def box12112_7_gram511_run0 : Option (Grid 12) := box12112_7_gram511_run0Rows.map Grid.ofRows
private theorem box12112_7_gram511_run0_eq : (box12112_7_gram510_left.bind (run row12112Orientation.signs 3 0xb387b873b362)) = box12112_7_gram511_run0 := by decide +kernel

private theorem box12112_7_gram511_run : box12112_7_gram510_left.bind (run row12112Orientation.signs 3 0xb387b873b362) = box12112_7_gram511_run0 :=
  box12112_7_gram511_run0_eq

private def box12112_7_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram511_run0 0 0 3 6 (157014079133658) false).map Grid.toRows)
private def box12112_7_gram511_left : Option (Grid 12) := box12112_7_gram511_leftRows.map Grid.ofRows
private theorem box12112_7_gram511_left_eq : splitChild? row12112Orientation.signs box12112_7_gram511_run0 0 0 3 6 (157014079133658) false = box12112_7_gram511_left := by decide +kernel

private def box12112_7_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram511_run0 0 0 3 6 (157014079133658) true).map Grid.toRows)
private def box12112_7_gram511_right : Option (Grid 12) := box12112_7_gram511_rightRows.map Grid.ofRows
private theorem box12112_7_gram511_right_eq : splitChild? row12112Orientation.signs box12112_7_gram511_run0 0 0 3 6 (157014079133658) true = box12112_7_gram511_right := by decide +kernel

private def box12112_7_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram511_left.bind (run row12112Orientation.signs 24 0xb38732b6b873b263b3626032b38732b6b873b263b387b873b362b263b362b387b873b263b362b387b8738673b2636130))).map Grid.toRows)
private def box12112_7_gram512_run0 : Option (Grid 12) := box12112_7_gram512_run0Rows.map Grid.ofRows
private theorem box12112_7_gram512_run0_eq : (box12112_7_gram511_left.bind (run row12112Orientation.signs 24 0xb38732b6b873b263b3626032b38732b6b873b263b387b873b362b263b362b387b873b263b362b387b8738673b2636130)) = box12112_7_gram512_run0 := by decide +kernel

private theorem box12112_7_gram512_run : box12112_7_gram511_left.bind (run row12112Orientation.signs 24 0xb38732b6b873b263b3626032b38732b6b873b263b387b873b362b263b362b387b873b263b362b387b8738673b2636130) = box12112_7_gram512_run0 :=
  box12112_7_gram512_run0_eq

private def box12112_7_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram512_run0 0 0 2 8 (-66700083116836) false).map Grid.toRows)
private def box12112_7_gram512_left : Option (Grid 12) := box12112_7_gram512_leftRows.map Grid.ofRows
private theorem box12112_7_gram512_left_eq : splitChild? row12112Orientation.signs box12112_7_gram512_run0 0 0 2 8 (-66700083116836) false = box12112_7_gram512_left := by decide +kernel

private def box12112_7_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram512_run0 0 0 2 8 (-66700083116836) true).map Grid.toRows)
private def box12112_7_gram512_right : Option (Grid 12) := box12112_7_gram512_rightRows.map Grid.ofRows
private theorem box12112_7_gram512_right_eq : splitChild? row12112Orientation.signs box12112_7_gram512_run0 0 0 2 8 (-66700083116836) true = box12112_7_gram512_right := by decide +kernel

private def box12112_7_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram512_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b263b38732b6b873b362b387b873b263b362b38732b6b873b2636582b362))).map Grid.toRows)
private def box12112_7_gram513_run0 : Option (Grid 12) := box12112_7_gram513_run0Rows.map Grid.ofRows
private theorem box12112_7_gram513_run0_eq : (box12112_7_gram512_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b263b38732b6b873b362b387b873b263b362b38732b6b873b2636582b362)) = box12112_7_gram513_run0 := by decide +kernel

private def box12112_7_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram513_run0.bind (run row12112Orientation.signs 8 0xb38732b6b873b263b362b38732b6b873))).map Grid.toRows)
private def box12112_7_gram513_run32 : Option (Grid 12) := box12112_7_gram513_run32Rows.map Grid.ofRows
private theorem box12112_7_gram513_run32_eq : (box12112_7_gram513_run0.bind (run row12112Orientation.signs 8 0xb38732b6b873b263b362b38732b6b873)) = box12112_7_gram513_run32 := by decide +kernel

private theorem box12112_7_gram513_run : box12112_7_gram512_left.bind (run row12112Orientation.signs 40 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b263b38732b6b873b362b387b873b263b362b38732b6b873b2636582b362) = box12112_7_gram513_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b263b38732b6b873b362b387b873b263b362b38732b6b873b2636582b362 box12112_7_gram513_run0_eq (box12112_7_gram513_run32_eq)

private def box12112_7_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram513_run32 0 0 2 3 (57069312103898) false).map Grid.toRows)
private def box12112_7_gram513_left : Option (Grid 12) := box12112_7_gram513_leftRows.map Grid.ofRows
private theorem box12112_7_gram513_left_eq : splitChild? row12112Orientation.signs box12112_7_gram513_run32 0 0 2 3 (57069312103898) false = box12112_7_gram513_left := by decide +kernel

private def box12112_7_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram513_run32 0 0 2 3 (57069312103898) true).map Grid.toRows)
private def box12112_7_gram513_right : Option (Grid 12) := box12112_7_gram513_rightRows.map Grid.ofRows
private theorem box12112_7_gram513_right_eq : splitChild? row12112Orientation.signs box12112_7_gram513_run32 0 0 2 3 (57069312103898) true = box12112_7_gram513_right := by decide +kernel

private def box12112_7_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram513_left.bind (run row12112Orientation.signs 5 0xb283b873b263b362b832))).map Grid.toRows)
private def box12112_7_gram514_run0 : Option (Grid 12) := box12112_7_gram514_run0Rows.map Grid.ofRows
private theorem box12112_7_gram514_run0_eq : (box12112_7_gram513_left.bind (run row12112Orientation.signs 5 0xb283b873b263b362b832)) = box12112_7_gram514_run0 := by decide +kernel

private theorem box12112_7_gram514_run : box12112_7_gram513_left.bind (run row12112Orientation.signs 5 0xb283b873b263b362b832) = box12112_7_gram514_run0 :=
  box12112_7_gram514_run0_eq

def box12112_7_gram514 : Tree 12 := .close 5 0xb283b873b263b362b832
private theorem box12112_7_gram514_checked : box12112_7_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram513_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram514_run (by decide +kernel)

private def box12112_7_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram513_right.bind (run row12112Orientation.signs 15 0x218581325132823181305186865361828162516280626532613260322130))).map Grid.toRows)
private def box12112_7_gram515_run0 : Option (Grid 12) := box12112_7_gram515_run0Rows.map Grid.ofRows
private theorem box12112_7_gram515_run0_eq : (box12112_7_gram513_right.bind (run row12112Orientation.signs 15 0x218581325132823181305186865361828162516280626532613260322130)) = box12112_7_gram515_run0 := by decide +kernel

private theorem box12112_7_gram515_run : box12112_7_gram513_right.bind (run row12112Orientation.signs 15 0x218581325132823181305186865361828162516280626532613260322130) = box12112_7_gram515_run0 :=
  box12112_7_gram515_run0_eq

def box12112_7_gram515 : Tree 12 := .close 15 0x218581325132823181305186865361828162516280626532613260322130
private theorem box12112_7_gram515_checked : box12112_7_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram513_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram515_run (by decide +kernel)

def box12112_7_gram513 : Tree 12 := .split 40 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6b263b38732b6b873b362b387b873b263b362b38732b6b873b2636582b362 2 3 (57069312103898) box12112_7_gram514 box12112_7_gram515
private theorem box12112_7_gram513_checked : box12112_7_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram512_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram513_run box12112_7_gram513_left_eq box12112_7_gram513_right_eq box12112_7_gram514_checked box12112_7_gram515_checked

private def box12112_7_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram512_right.bind (run row12112Orientation.signs 3 0xb863b8328620))).map Grid.toRows)
private def box12112_7_gram516_run0 : Option (Grid 12) := box12112_7_gram516_run0Rows.map Grid.ofRows
private theorem box12112_7_gram516_run0_eq : (box12112_7_gram512_right.bind (run row12112Orientation.signs 3 0xb863b8328620)) = box12112_7_gram516_run0 := by decide +kernel

private theorem box12112_7_gram516_run : box12112_7_gram512_right.bind (run row12112Orientation.signs 3 0xb863b8328620) = box12112_7_gram516_run0 :=
  box12112_7_gram516_run0_eq

def box12112_7_gram516 : Tree 12 := .close 3 0xb863b8328620
private theorem box12112_7_gram516_checked : box12112_7_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram512_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram516_run (by decide +kernel)

def box12112_7_gram512 : Tree 12 := .split 24 0xb38732b6b873b263b3626032b38732b6b873b263b387b873b362b263b362b387b873b263b362b387b8738673b2636130 2 8 (-66700083116836) box12112_7_gram513 box12112_7_gram516
private theorem box12112_7_gram512_checked : box12112_7_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram511_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram512_run box12112_7_gram512_left_eq box12112_7_gram512_right_eq box12112_7_gram513_checked box12112_7_gram516_checked

private def box12112_7_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram511_right.bind (run row12112Orientation.signs 9 0x2183816261326130213032b6b38660838673))).map Grid.toRows)
private def box12112_7_gram517_run0 : Option (Grid 12) := box12112_7_gram517_run0Rows.map Grid.ofRows
private theorem box12112_7_gram517_run0_eq : (box12112_7_gram511_right.bind (run row12112Orientation.signs 9 0x2183816261326130213032b6b38660838673)) = box12112_7_gram517_run0 := by decide +kernel

private theorem box12112_7_gram517_run : box12112_7_gram511_right.bind (run row12112Orientation.signs 9 0x2183816261326130213032b6b38660838673) = box12112_7_gram517_run0 :=
  box12112_7_gram517_run0_eq

def box12112_7_gram517 : Tree 12 := .close 9 0x2183816261326130213032b6b38660838673
private theorem box12112_7_gram517_checked : box12112_7_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram511_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram517_run (by decide +kernel)

def box12112_7_gram511 : Tree 12 := .split 3 0xb387b873b362 3 6 (157014079133658) box12112_7_gram512 box12112_7_gram517
private theorem box12112_7_gram511_checked : box12112_7_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram510_left = true :=
  Tree.checkToFrom_split_eq box12112_7_gram511_run box12112_7_gram511_left_eq box12112_7_gram511_right_eq box12112_7_gram512_checked box12112_7_gram517_checked

private def box12112_7_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram510_right.bind (run row12112Orientation.signs 32 0x72837183816280626132823121303210b387b87386736582b3628162603282317621213032107283867381627632613282312130321072838673816276326132213061203210867321303210425372302130))).map Grid.toRows)
private def box12112_7_gram518_run0 : Option (Grid 12) := box12112_7_gram518_run0Rows.map Grid.ofRows
private theorem box12112_7_gram518_run0_eq : (box12112_7_gram510_right.bind (run row12112Orientation.signs 32 0x72837183816280626132823121303210b387b87386736582b3628162603282317621213032107283867381627632613282312130321072838673816276326132213061203210867321303210425372302130)) = box12112_7_gram518_run0 := by decide +kernel

private def box12112_7_gram518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram518_run0.bind (run row12112Orientation.signs 9 0x72837183816280626132823121303210b387))).map Grid.toRows)
private def box12112_7_gram518_run32 : Option (Grid 12) := box12112_7_gram518_run32Rows.map Grid.ofRows
private theorem box12112_7_gram518_run32_eq : (box12112_7_gram518_run0.bind (run row12112Orientation.signs 9 0x72837183816280626132823121303210b387)) = box12112_7_gram518_run32 := by decide +kernel

private theorem box12112_7_gram518_run : box12112_7_gram510_right.bind (run row12112Orientation.signs 41 0x72837183816280626132823121303210b387b87386736582b3628162603282317621213032107283867381627632613282312130321072838673816276326132213061203210867321303210425372302130) = box12112_7_gram518_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x72837183816280626132823121303210b387b87386736582b3628162603282317621213032107283867381627632613282312130321072838673816276326132213061203210867321303210425372302130 box12112_7_gram518_run0_eq (box12112_7_gram518_run32_eq)

private def box12112_7_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram518_run32 0 0 3 6 (157014079133658) false).map Grid.toRows)
private def box12112_7_gram518_left : Option (Grid 12) := box12112_7_gram518_leftRows.map Grid.ofRows
private theorem box12112_7_gram518_left_eq : splitChild? row12112Orientation.signs box12112_7_gram518_run32 0 0 3 6 (157014079133658) false = box12112_7_gram518_left := by decide +kernel

private def box12112_7_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_7_gram518_run32 0 0 3 6 (157014079133658) true).map Grid.toRows)
private def box12112_7_gram518_right : Option (Grid 12) := box12112_7_gram518_rightRows.map Grid.ofRows
private theorem box12112_7_gram518_right_eq : splitChild? row12112Orientation.signs box12112_7_gram518_run32 0 0 3 6 (157014079133658) true = box12112_7_gram518_right := by decide +kernel

private def box12112_7_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram518_left.bind (run row12112Orientation.signs 32 0xb2414296b172b4216421648042304296b286b1a4b8736482b172b362b4324031432184904230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210b3877285b873b263b362439140317521b387b873b263b362936291629062513243919271907172318621b1206120b3875186a1947083b873b2637263b063706360829362916251629062865265326132603292718231))).map Grid.toRows)
private def box12112_7_gram519_run0 : Option (Grid 12) := box12112_7_gram519_run0Rows.map Grid.ofRows
private theorem box12112_7_gram519_run0_eq : (box12112_7_gram518_left.bind (run row12112Orientation.signs 32 0xb2414296b172b4216421648042304296b286b1a4b8736482b172b362b4324031432184904230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210b3877285b873b263b362439140317521b387b873b263b362936291629062513243919271907172318621b1206120b3875186a1947083b873b2637263b063706360829362916251629062865265326132603292718231)) = box12112_7_gram519_run0 := by decide +kernel

private def box12112_7_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram519_run0.bind (run row12112Orientation.signs 32 0xb2414296b172b4216421648042304296b286b1a4b8736482b172b362b4324031432184904230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210b3877285b873b263b362439140317521b387b873b263))).map Grid.toRows)
private def box12112_7_gram519_run32 : Option (Grid 12) := box12112_7_gram519_run32Rows.map Grid.ofRows
private theorem box12112_7_gram519_run32_eq : (box12112_7_gram519_run0.bind (run row12112Orientation.signs 32 0xb2414296b172b4216421648042304296b286b1a4b8736482b172b362b4324031432184904230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210b3877285b873b263b362439140317521b387b873b263)) = box12112_7_gram519_run32 := by decide +kernel

private def box12112_7_gram519_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram519_run32.bind (run row12112Orientation.signs 16 0xb2414296b172b4216421648042304296b286b1a4b8736482b172b362b4324031))).map Grid.toRows)
private def box12112_7_gram519_run64 : Option (Grid 12) := box12112_7_gram519_run64Rows.map Grid.ofRows
private theorem box12112_7_gram519_run64_eq : (box12112_7_gram519_run32.bind (run row12112Orientation.signs 16 0xb2414296b172b4216421648042304296b286b1a4b8736482b172b362b4324031)) = box12112_7_gram519_run64 := by decide +kernel

private theorem box12112_7_gram519_run : box12112_7_gram518_left.bind (run row12112Orientation.signs 80 0xb2414296b172b4216421648042304296b286b1a4b8736482b172b362b4324031432184904230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210b3877285b873b263b362439140317521b387b873b263b362936291629062513243919271907172318621b1206120b3875186a1947083b873b2637263b063706360829362916251629062865265326132603292718231) = box12112_7_gram519_run64 :=
  run_from_eq row12112Orientation.signs 32 48 0xb2414296b172b4216421648042304296b286b1a4b8736482b172b362b4324031432184904230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210b3877285b873b263b362439140317521b387b873b263b362936291629062513243919271907172318621b1206120b3875186a1947083b873b2637263b063706360829362916251629062865265326132603292718231 box12112_7_gram519_run0_eq (run_from_eq row12112Orientation.signs 32 16 0xb2414296b172b4216421648042304296b286b1a4b8736482b172b362b4324031432184904230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210b3877285b873b263b362439140317521b387b873b263 box12112_7_gram519_run32_eq (box12112_7_gram519_run64_eq))

def box12112_7_gram519 : Tree 12 := .close 80 0xb2414296b172b4216421648042304296b286b1a4b8736482b172b362b4324031432184904230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210b3877285b873b263b362439140317521b387b873b263b362936291629062513243919271907172318621b1206120b3875186a1947083b873b2637263b063706360829362916251629062865265326132603292718231
private theorem box12112_7_gram519_checked : box12112_7_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram518_left = true :=
  Tree.checkToFrom_close_eq box12112_7_gram519_run (by decide +kernel)

private def box12112_7_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_7_gram518_right.bind (run row12112Orientation.signs 4 0x6083608260328630))).map Grid.toRows)
private def box12112_7_gram520_run0 : Option (Grid 12) := box12112_7_gram520_run0Rows.map Grid.ofRows
private theorem box12112_7_gram520_run0_eq : (box12112_7_gram518_right.bind (run row12112Orientation.signs 4 0x6083608260328630)) = box12112_7_gram520_run0 := by decide +kernel

private theorem box12112_7_gram520_run : box12112_7_gram518_right.bind (run row12112Orientation.signs 4 0x6083608260328630) = box12112_7_gram520_run0 :=
  box12112_7_gram520_run0_eq

def box12112_7_gram520 : Tree 12 := .close 4 0x6083608260328630
private theorem box12112_7_gram520_checked : box12112_7_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram518_right = true :=
  Tree.checkToFrom_close_eq box12112_7_gram520_run (by decide +kernel)

def box12112_7_gram518 : Tree 12 := .split 41 0x72837183816280626132823121303210b387b87386736582b3628162603282317621213032107283867381627632613282312130321072838673816276326132213061203210867321303210425372302130 3 6 (157014079133658) box12112_7_gram519 box12112_7_gram520
private theorem box12112_7_gram518_checked : box12112_7_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram510_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram518_run box12112_7_gram518_left_eq box12112_7_gram518_right_eq box12112_7_gram519_checked box12112_7_gram520_checked

def box12112_7_gram510 : Tree 12 := .split 0 0x0 2 3 (83627175105542) box12112_7_gram511 box12112_7_gram518
private theorem box12112_7_gram510_checked : box12112_7_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram492_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram510_run box12112_7_gram510_left_eq box12112_7_gram510_right_eq box12112_7_gram511_checked box12112_7_gram518_checked

def box12112_7_gram492 : Tree 12 := .split 0 0x0 2 8 (-111315993433103) box12112_7_gram493 box12112_7_gram510
theorem box12112_7_gram492_checked : box12112_7_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_7_gram304_right = true :=
  Tree.checkToFrom_split_eq box12112_7_gram492_run box12112_7_gram492_left_eq box12112_7_gram492_right_eq box12112_7_gram493_checked box12112_7_gram510_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
