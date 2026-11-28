module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

/-! # Gram checks for row 12112 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_0_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram131_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_0_gram132_run0 : Option (Grid 12) := box12112_0_gram132_run0Rows.map Grid.ofRows
private theorem box12112_0_gram132_run0_eq : (box12112_0_gram131_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_0_gram132_run0 := by decide +kernel

private theorem box12112_0_gram132_run : box12112_0_gram131_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_0_gram132_run0 :=
  box12112_0_gram132_run0_eq

private def box12112_0_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram132_run0 0 0 3 6 (-14848526844376) false).map Grid.toRows)
private def box12112_0_gram132_left : Option (Grid 12) := box12112_0_gram132_leftRows.map Grid.ofRows
private theorem box12112_0_gram132_left_eq : splitChild? row12112Orientation.signs box12112_0_gram132_run0 0 0 3 6 (-14848526844376) false = box12112_0_gram132_left := by decide +kernel

private def box12112_0_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram132_run0 0 0 3 6 (-14848526844376) true).map Grid.toRows)
private def box12112_0_gram132_right : Option (Grid 12) := box12112_0_gram132_rightRows.map Grid.ofRows
private theorem box12112_0_gram132_right_eq : splitChild? row12112Orientation.signs box12112_0_gram132_run0 0 0 3 6 (-14848526844376) true = box12112_0_gram132_right := by decide +kernel

private def box12112_0_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram132_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_0_gram133_run0 : Option (Grid 12) := box12112_0_gram133_run0Rows.map Grid.ofRows
private theorem box12112_0_gram133_run0_eq : (box12112_0_gram132_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_0_gram133_run0 := by decide +kernel

private theorem box12112_0_gram133_run : box12112_0_gram132_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_0_gram133_run0 :=
  box12112_0_gram133_run0_eq

private def box12112_0_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram133_run0 0 0 2 8 (-132586579960204) false).map Grid.toRows)
private def box12112_0_gram133_left : Option (Grid 12) := box12112_0_gram133_leftRows.map Grid.ofRows
private theorem box12112_0_gram133_left_eq : splitChild? row12112Orientation.signs box12112_0_gram133_run0 0 0 2 8 (-132586579960204) false = box12112_0_gram133_left := by decide +kernel

private def box12112_0_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram133_run0 0 0 2 8 (-132586579960204) true).map Grid.toRows)
private def box12112_0_gram133_right : Option (Grid 12) := box12112_0_gram133_rightRows.map Grid.ofRows
private theorem box12112_0_gram133_right_eq : splitChild? row12112Orientation.signs box12112_0_gram133_run0 0 0 2 8 (-132586579960204) true = box12112_0_gram133_right := by decide +kernel

private theorem box12112_0_gram134_run : box12112_0_gram133_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram133_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram133_left

private def box12112_0_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram133_left 0 0 2 3 (29519347427611) false).map Grid.toRows)
private def box12112_0_gram134_left : Option (Grid 12) := box12112_0_gram134_leftRows.map Grid.ofRows
private theorem box12112_0_gram134_left_eq : splitChild? row12112Orientation.signs box12112_0_gram133_left 0 0 2 3 (29519347427611) false = box12112_0_gram134_left := by decide +kernel

private def box12112_0_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram133_left 0 0 2 3 (29519347427611) true).map Grid.toRows)
private def box12112_0_gram134_right : Option (Grid 12) := box12112_0_gram134_rightRows.map Grid.ofRows
private theorem box12112_0_gram134_right_eq : splitChild? row12112Orientation.signs box12112_0_gram133_left 0 0 2 3 (29519347427611) true = box12112_0_gram134_right := by decide +kernel

private def box12112_0_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram134_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4a152b432b132425154baa2b8a8b542a5b873b263b372b532b432425154baa2b8a8b5b873b263b372b832b563b263b372b263b3728132b276b16576837283726381638632513242107683516351628652653261322130))).map Grid.toRows)
private def box12112_0_gram135_run0 : Option (Grid 12) := box12112_0_gram135_run0Rows.map Grid.ofRows
private theorem box12112_0_gram135_run0_eq : (box12112_0_gram134_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4a152b432b132425154baa2b8a8b542a5b873b263b372b532b432425154baa2b8a8b5b873b263b372b832b563b263b372b263b3728132b276b16576837283726381638632513242107683516351628652653261322130)) = box12112_0_gram135_run0 := by decide +kernel

private def box12112_0_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram135_run0.bind (run row12112Orientation.signs 14 0x51baa1b8b1a4a152b432b132425154baa2b8a8b542a5b873b263b372))).map Grid.toRows)
private def box12112_0_gram135_run32 : Option (Grid 12) := box12112_0_gram135_run32Rows.map Grid.ofRows
private theorem box12112_0_gram135_run32_eq : (box12112_0_gram135_run0.bind (run row12112Orientation.signs 14 0x51baa1b8b1a4a152b432b132425154baa2b8a8b542a5b873b263b372)) = box12112_0_gram135_run32 := by decide +kernel

private theorem box12112_0_gram135_run : box12112_0_gram134_left.bind (run row12112Orientation.signs 46 0x51baa1b8b1a4a152b432b132425154baa2b8a8b542a5b873b263b372b532b432425154baa2b8a8b5b873b263b372b832b563b263b372b263b3728132b276b16576837283726381638632513242107683516351628652653261322130) = box12112_0_gram135_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x51baa1b8b1a4a152b432b132425154baa2b8a8b542a5b873b263b372b532b432425154baa2b8a8b5b873b263b372b832b563b263b372b263b3728132b276b16576837283726381638632513242107683516351628652653261322130 box12112_0_gram135_run0_eq (box12112_0_gram135_run32_eq)

def box12112_0_gram135 : Tree 12 := .close 46 0x51baa1b8b1a4a152b432b132425154baa2b8a8b542a5b873b263b372b532b432425154baa2b8a8b5b873b263b372b832b563b263b372b263b3728132b276b16576837283726381638632513242107683516351628652653261322130
private theorem box12112_0_gram135_checked : box12112_0_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram134_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram135_run (by decide +kernel)

private def box12112_0_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram134_right.bind (run row12112Orientation.signs 21 0x713270329271728372857532752172855132503275217283726351635063516281326132513260322130))).map Grid.toRows)
private def box12112_0_gram136_run0 : Option (Grid 12) := box12112_0_gram136_run0Rows.map Grid.ofRows
private theorem box12112_0_gram136_run0_eq : (box12112_0_gram134_right.bind (run row12112Orientation.signs 21 0x713270329271728372857532752172855132503275217283726351635063516281326132513260322130)) = box12112_0_gram136_run0 := by decide +kernel

private theorem box12112_0_gram136_run : box12112_0_gram134_right.bind (run row12112Orientation.signs 21 0x713270329271728372857532752172855132503275217283726351635063516281326132513260322130) = box12112_0_gram136_run0 :=
  box12112_0_gram136_run0_eq

private def box12112_0_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram136_run0 0 0 3 6 (-27005256174174) false).map Grid.toRows)
private def box12112_0_gram136_left : Option (Grid 12) := box12112_0_gram136_leftRows.map Grid.ofRows
private theorem box12112_0_gram136_left_eq : splitChild? row12112Orientation.signs box12112_0_gram136_run0 0 0 3 6 (-27005256174174) false = box12112_0_gram136_left := by decide +kernel

private def box12112_0_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram136_run0 0 0 3 6 (-27005256174174) true).map Grid.toRows)
private def box12112_0_gram136_right : Option (Grid 12) := box12112_0_gram136_rightRows.map Grid.ofRows
private theorem box12112_0_gram136_right_eq : splitChild? row12112Orientation.signs box12112_0_gram136_run0 0 0 3 6 (-27005256174174) true = box12112_0_gram136_right := by decide +kernel

private def box12112_0_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram136_left.bind (run row12112Orientation.signs 32 0xb273b2637263b37272b1b321b1a5a19476839183b563b2637263b372936265325132869053989586928676839563b26372638063b3729052653286905398928576839563b263806395829052653286905398b376928576839563806395829052653286905398928595638692958295629071b1659183926393629062863265326032))).map Grid.toRows)
private def box12112_0_gram137_run0 : Option (Grid 12) := box12112_0_gram137_run0Rows.map Grid.ofRows
private theorem box12112_0_gram137_run0_eq : (box12112_0_gram136_left.bind (run row12112Orientation.signs 32 0xb273b2637263b37272b1b321b1a5a19476839183b563b2637263b372936265325132869053989586928676839563b26372638063b3729052653286905398928576839563b263806395829052653286905398b376928576839563806395829052653286905398928595638692958295629071b1659183926393629062863265326032)) = box12112_0_gram137_run0 := by decide +kernel

private def box12112_0_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram137_run0.bind (run row12112Orientation.signs 32 0xb273b2637263b37272b1b321b1a5a19476839183b563b2637263b372936265325132869053989586928676839563b26372638063b372905265328690539892857683))).map Grid.toRows)
private def box12112_0_gram137_run32 : Option (Grid 12) := box12112_0_gram137_run32Rows.map Grid.ofRows
private theorem box12112_0_gram137_run32_eq : (box12112_0_gram137_run0.bind (run row12112Orientation.signs 32 0xb273b2637263b37272b1b321b1a5a19476839183b563b2637263b372936265325132869053989586928676839563b26372638063b372905265328690539892857683)) = box12112_0_gram137_run32 := by decide +kernel

private def box12112_0_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram137_run32.bind (run row12112Orientation.signs 1 0xb273))).map Grid.toRows)
private def box12112_0_gram137_run64 : Option (Grid 12) := box12112_0_gram137_run64Rows.map Grid.ofRows
private theorem box12112_0_gram137_run64_eq : (box12112_0_gram137_run32.bind (run row12112Orientation.signs 1 0xb273)) = box12112_0_gram137_run64 := by decide +kernel

private theorem box12112_0_gram137_run : box12112_0_gram136_left.bind (run row12112Orientation.signs 65 0xb273b2637263b37272b1b321b1a5a19476839183b563b2637263b372936265325132869053989586928676839563b26372638063b3729052653286905398928576839563b263806395829052653286905398b376928576839563806395829052653286905398928595638692958295629071b1659183926393629062863265326032) = box12112_0_gram137_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0xb273b2637263b37272b1b321b1a5a19476839183b563b2637263b372936265325132869053989586928676839563b26372638063b3729052653286905398928576839563b263806395829052653286905398b376928576839563806395829052653286905398928595638692958295629071b1659183926393629062863265326032 box12112_0_gram137_run0_eq (run_from_eq row12112Orientation.signs 32 1 0xb273b2637263b37272b1b321b1a5a19476839183b563b2637263b372936265325132869053989586928676839563b26372638063b372905265328690539892857683 box12112_0_gram137_run32_eq (box12112_0_gram137_run64_eq))

def box12112_0_gram137 : Tree 12 := .close 65 0xb273b2637263b37272b1b321b1a5a19476839183b563b2637263b372936265325132869053989586928676839563b26372638063b3729052653286905398928576839563b263806395829052653286905398b376928576839563806395829052653286905398928595638692958295629071b1659183926393629062863265326032
private theorem box12112_0_gram137_checked : box12112_0_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram136_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram137_run (by decide +kernel)

private def box12112_0_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram136_right.bind (run row12112Orientation.signs 10 0x86909071b1659183936290628652653261326032))).map Grid.toRows)
private def box12112_0_gram138_run0 : Option (Grid 12) := box12112_0_gram138_run0Rows.map Grid.ofRows
private theorem box12112_0_gram138_run0_eq : (box12112_0_gram136_right.bind (run row12112Orientation.signs 10 0x86909071b1659183936290628652653261326032)) = box12112_0_gram138_run0 := by decide +kernel

private theorem box12112_0_gram138_run : box12112_0_gram136_right.bind (run row12112Orientation.signs 10 0x86909071b1659183936290628652653261326032) = box12112_0_gram138_run0 :=
  box12112_0_gram138_run0_eq

private def box12112_0_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram138_run0 0 0 2 8 (-144484250148834) false).map Grid.toRows)
private def box12112_0_gram138_left : Option (Grid 12) := box12112_0_gram138_leftRows.map Grid.ofRows
private theorem box12112_0_gram138_left_eq : splitChild? row12112Orientation.signs box12112_0_gram138_run0 0 0 2 8 (-144484250148834) false = box12112_0_gram138_left := by decide +kernel

private def box12112_0_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram138_run0 0 0 2 8 (-144484250148834) true).map Grid.toRows)
private def box12112_0_gram138_right : Option (Grid 12) := box12112_0_gram138_rightRows.map Grid.ofRows
private theorem box12112_0_gram138_right_eq : splitChild? row12112Orientation.signs box12112_0_gram138_run0 0 0 2 8 (-144484250148834) true = box12112_0_gram138_right := by decide +kernel

private def box12112_0_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram138_left.bind (run row12112Orientation.signs 32 0x86418690849061b781969086b1a57683b5638063b372b17284919071403186909086906581939183b2639582b3729362713270324391907186909286b276a1947683728391835082805286328132))).map Grid.toRows)
private def box12112_0_gram139_run0 : Option (Grid 12) := box12112_0_gram139_run0Rows.map Grid.ofRows
private theorem box12112_0_gram139_run0_eq : (box12112_0_gram138_left.bind (run row12112Orientation.signs 32 0x86418690849061b781969086b1a57683b5638063b372b17284919071403186909086906581939183b2639582b3729362713270324391907186909286b276a1947683728391835082805286328132)) = box12112_0_gram139_run0 := by decide +kernel

private def box12112_0_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram139_run0.bind (run row12112Orientation.signs 7 0x86418690849061b781969086b1a5))).map Grid.toRows)
private def box12112_0_gram139_run32 : Option (Grid 12) := box12112_0_gram139_run32Rows.map Grid.ofRows
private theorem box12112_0_gram139_run32_eq : (box12112_0_gram139_run0.bind (run row12112Orientation.signs 7 0x86418690849061b781969086b1a5)) = box12112_0_gram139_run32 := by decide +kernel

private theorem box12112_0_gram139_run : box12112_0_gram138_left.bind (run row12112Orientation.signs 39 0x86418690849061b781969086b1a57683b5638063b372b17284919071403186909086906581939183b2639582b3729362713270324391907186909286b276a1947683728391835082805286328132) = box12112_0_gram139_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x86418690849061b781969086b1a57683b5638063b372b17284919071403186909086906581939183b2639582b3729362713270324391907186909286b276a1947683728391835082805286328132 box12112_0_gram139_run0_eq (box12112_0_gram139_run32_eq)

def box12112_0_gram139 : Tree 12 := .close 39 0x86418690849061b781969086b1a57683b5638063b372b17284919071403186909086906581939183b2639582b3729362713270324391907186909286b276a1947683728391835082805286328132
private theorem box12112_0_gram139_checked : box12112_0_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram138_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram139_run (by decide +kernel)

private def box12112_0_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram138_right.bind (run row12112Orientation.signs 17 0xb1a5a1949183b563b372b17293626532713251329286b27676837283538286328132))).map Grid.toRows)
private def box12112_0_gram140_run0 : Option (Grid 12) := box12112_0_gram140_run0Rows.map Grid.ofRows
private theorem box12112_0_gram140_run0_eq : (box12112_0_gram138_right.bind (run row12112Orientation.signs 17 0xb1a5a1949183b563b372b17293626532713251329286b27676837283538286328132)) = box12112_0_gram140_run0 := by decide +kernel

private theorem box12112_0_gram140_run : box12112_0_gram138_right.bind (run row12112Orientation.signs 17 0xb1a5a1949183b563b372b17293626532713251329286b27676837283538286328132) = box12112_0_gram140_run0 :=
  box12112_0_gram140_run0_eq

def box12112_0_gram140 : Tree 12 := .close 17 0xb1a5a1949183b563b372b17293626532713251329286b27676837283538286328132
private theorem box12112_0_gram140_checked : box12112_0_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram138_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram140_run (by decide +kernel)

def box12112_0_gram138 : Tree 12 := .split 10 0x86909071b1659183936290628652653261326032 2 8 (-144484250148834) box12112_0_gram139 box12112_0_gram140
private theorem box12112_0_gram138_checked : box12112_0_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram136_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram138_run box12112_0_gram138_left_eq box12112_0_gram138_right_eq box12112_0_gram139_checked box12112_0_gram140_checked

def box12112_0_gram136 : Tree 12 := .split 21 0x713270329271728372857532752172855132503275217283726351635063516281326132513260322130 3 6 (-27005256174174) box12112_0_gram137 box12112_0_gram138
private theorem box12112_0_gram136_checked : box12112_0_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram134_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram136_run box12112_0_gram136_left_eq box12112_0_gram136_right_eq box12112_0_gram137_checked box12112_0_gram138_checked

def box12112_0_gram134 : Tree 12 := .split 0 0x0 2 3 (29519347427611) box12112_0_gram135 box12112_0_gram136
private theorem box12112_0_gram134_checked : box12112_0_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram133_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram134_run box12112_0_gram134_left_eq box12112_0_gram134_right_eq box12112_0_gram135_checked box12112_0_gram136_checked

private def box12112_0_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram133_right.bind (run row12112Orientation.signs 32 0xb194b983b4539172213054ba32b8b38793865386928686b3b873b2637263b832b532b432b1324298b38742a5b873b263b832a2b8b387b873b263b832b387a8b576b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b863b263b3729283b173b263b3729362653253869286b276768372837263863276838652))).map Grid.toRows)
private def box12112_0_gram141_run0 : Option (Grid 12) := box12112_0_gram141_run0Rows.map Grid.ofRows
private theorem box12112_0_gram141_run0_eq : (box12112_0_gram133_right.bind (run row12112Orientation.signs 32 0xb194b983b4539172213054ba32b8b38793865386928686b3b873b2637263b832b532b432b1324298b38742a5b873b263b832a2b8b387b873b263b832b387a8b576b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b863b263b3729283b173b263b3729362653253869286b276768372837263863276838652)) = box12112_0_gram141_run0 := by decide +kernel

private def box12112_0_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram141_run0.bind (run row12112Orientation.signs 32 0xb194b983b4539172213054ba32b8b38793865386928686b3b873b2637263b832b532b432b1324298b38742a5b873b263b832a2b8b387b873b263b832b387a8b576b3))).map Grid.toRows)
private def box12112_0_gram141_run32 : Option (Grid 12) := box12112_0_gram141_run32Rows.map Grid.ofRows
private theorem box12112_0_gram141_run32_eq : (box12112_0_gram141_run0.bind (run row12112Orientation.signs 32 0xb194b983b4539172213054ba32b8b38793865386928686b3b873b2637263b832b532b432b1324298b38742a5b873b263b832a2b8b387b873b263b832b387a8b576b3)) = box12112_0_gram141_run32 := by decide +kernel

private def box12112_0_gram141_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram141_run32.bind (run row12112Orientation.signs 1 0xb194))).map Grid.toRows)
private def box12112_0_gram141_run64 : Option (Grid 12) := box12112_0_gram141_run64Rows.map Grid.ofRows
private theorem box12112_0_gram141_run64_eq : (box12112_0_gram141_run32.bind (run row12112Orientation.signs 1 0xb194)) = box12112_0_gram141_run64 := by decide +kernel

private theorem box12112_0_gram141_run : box12112_0_gram133_right.bind (run row12112Orientation.signs 65 0xb194b983b4539172213054ba32b8b38793865386928686b3b873b2637263b832b532b432b1324298b38742a5b873b263b832a2b8b387b873b263b832b387a8b576b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b863b263b3729283b173b263b3729362653253869286b276768372837263863276838652) = box12112_0_gram141_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0xb194b983b4539172213054ba32b8b38793865386928686b3b873b2637263b832b532b432b1324298b38742a5b873b263b832a2b8b387b873b263b832b387a8b576b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b863b263b3729283b173b263b3729362653253869286b276768372837263863276838652 box12112_0_gram141_run0_eq (run_from_eq row12112Orientation.signs 32 1 0xb194b983b4539172213054ba32b8b38793865386928686b3b873b2637263b832b532b432b1324298b38742a5b873b263b832a2b8b387b873b263b832b387a8b576b3 box12112_0_gram141_run32_eq (box12112_0_gram141_run64_eq))

def box12112_0_gram141 : Tree 12 := .close 65 0xb194b983b4539172213054ba32b8b38793865386928686b3b873b2637263b832b532b432b1324298b38742a5b873b263b832a2b8b387b873b263b832b387a8b576b3b873b563b263b832b387b873b263b832b387b873b263b832b387b873b863b263b3729283b173b263b3729362653253869286b276768372837263863276838652
private theorem box12112_0_gram141_checked : box12112_0_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram133_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram141_run (by decide +kernel)

def box12112_0_gram133 : Tree 12 := .split 1 0x6532 2 8 (-132586579960204) box12112_0_gram134 box12112_0_gram141
private theorem box12112_0_gram133_checked : box12112_0_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram132_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram133_run box12112_0_gram133_left_eq box12112_0_gram133_right_eq box12112_0_gram134_checked box12112_0_gram141_checked

private def box12112_0_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram132_right.bind (run row12112Orientation.signs 6 0x7683b2635162865265326132))).map Grid.toRows)
private def box12112_0_gram142_run0 : Option (Grid 12) := box12112_0_gram142_run0Rows.map Grid.ofRows
private theorem box12112_0_gram142_run0_eq : (box12112_0_gram132_right.bind (run row12112Orientation.signs 6 0x7683b2635162865265326132)) = box12112_0_gram142_run0 := by decide +kernel

private theorem box12112_0_gram142_run : box12112_0_gram132_right.bind (run row12112Orientation.signs 6 0x7683b2635162865265326132) = box12112_0_gram142_run0 :=
  box12112_0_gram142_run0_eq

private def box12112_0_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram142_run0 0 0 2 8 (-132586579960204) false).map Grid.toRows)
private def box12112_0_gram142_left : Option (Grid 12) := box12112_0_gram142_leftRows.map Grid.ofRows
private theorem box12112_0_gram142_left_eq : splitChild? row12112Orientation.signs box12112_0_gram142_run0 0 0 2 8 (-132586579960204) false = box12112_0_gram142_left := by decide +kernel

private def box12112_0_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram142_run0 0 0 2 8 (-132586579960204) true).map Grid.toRows)
private def box12112_0_gram142_right : Option (Grid 12) := box12112_0_gram142_rightRows.map Grid.ofRows
private theorem box12112_0_gram142_right_eq : splitChild? row12112Orientation.signs box12112_0_gram142_run0 0 0 2 8 (-132586579960204) true = box12112_0_gram142_right := by decide +kernel

private def box12112_0_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram142_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_0_gram143_run0 : Option (Grid 12) := box12112_0_gram143_run0Rows.map Grid.ofRows
private theorem box12112_0_gram143_run0_eq : (box12112_0_gram142_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_0_gram143_run0 := by decide +kernel

private theorem box12112_0_gram143_run : box12112_0_gram142_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_0_gram143_run0 :=
  box12112_0_gram143_run0_eq

private def box12112_0_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram143_run0 0 0 2 3 (29519347427611) false).map Grid.toRows)
private def box12112_0_gram143_left : Option (Grid 12) := box12112_0_gram143_leftRows.map Grid.ofRows
private theorem box12112_0_gram143_left_eq : splitChild? row12112Orientation.signs box12112_0_gram143_run0 0 0 2 3 (29519347427611) false = box12112_0_gram143_left := by decide +kernel

private def box12112_0_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram143_run0 0 0 2 3 (29519347427611) true).map Grid.toRows)
private def box12112_0_gram143_right : Option (Grid 12) := box12112_0_gram143_rightRows.map Grid.ofRows
private theorem box12112_0_gram143_right_eq : splitChild? row12112Orientation.signs box12112_0_gram143_run0 0 0 2 3 (29519347427611) true = box12112_0_gram143_right := by decide +kernel

private def box12112_0_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram143_left.bind (run row12112Orientation.signs 32 0x51bab1a5b132a132a341a3b8a387a187a8b5a7b5b873b56343b2b372b832753265324251b13054bab563b263b063b37281325132421053867283b2637263816351638632653261322130))).map Grid.toRows)
private def box12112_0_gram144_run0 : Option (Grid 12) := box12112_0_gram144_run0Rows.map Grid.ofRows
private theorem box12112_0_gram144_run0_eq : (box12112_0_gram143_left.bind (run row12112Orientation.signs 32 0x51bab1a5b132a132a341a3b8a387a187a8b5a7b5b873b56343b2b372b832753265324251b13054bab563b263b063b37281325132421053867283b2637263816351638632653261322130)) = box12112_0_gram144_run0 := by decide +kernel

private def box12112_0_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram144_run0.bind (run row12112Orientation.signs 5 0x51bab1a5b132a132a341))).map Grid.toRows)
private def box12112_0_gram144_run32 : Option (Grid 12) := box12112_0_gram144_run32Rows.map Grid.ofRows
private theorem box12112_0_gram144_run32_eq : (box12112_0_gram144_run0.bind (run row12112Orientation.signs 5 0x51bab1a5b132a132a341)) = box12112_0_gram144_run32 := by decide +kernel

private theorem box12112_0_gram144_run : box12112_0_gram143_left.bind (run row12112Orientation.signs 37 0x51bab1a5b132a132a341a3b8a387a187a8b5a7b5b873b56343b2b372b832753265324251b13054bab563b263b063b37281325132421053867283b2637263816351638632653261322130) = box12112_0_gram144_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51bab1a5b132a132a341a3b8a387a187a8b5a7b5b873b56343b2b372b832753265324251b13054bab563b263b063b37281325132421053867283b2637263816351638632653261322130 box12112_0_gram144_run0_eq (box12112_0_gram144_run32_eq)

def box12112_0_gram144 : Tree 12 := .close 37 0x51bab1a5b132a132a341a3b8a387a187a8b5a7b5b873b56343b2b372b832753265324251b13054bab563b263b063b37281325132421053867283b2637263816351638632653261322130
private theorem box12112_0_gram144_checked : box12112_0_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram143_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram144_run (by decide +kernel)

private def box12112_0_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram143_right.bind (run row12112Orientation.signs 32 0xb1a5b563b372a152b132a2b1b321b1a5b563b263b372b172b132b263b372a194b263b372917271327283728575327285752172837263b162a152653251322130))).map Grid.toRows)
private def box12112_0_gram145_run0 : Option (Grid 12) := box12112_0_gram145_run0Rows.map Grid.ofRows
private theorem box12112_0_gram145_run0_eq : (box12112_0_gram143_right.bind (run row12112Orientation.signs 32 0xb1a5b563b372a152b132a2b1b321b1a5b563b263b372b172b132b263b372a194b263b372917271327283728575327285752172837263b162a152653251322130)) = box12112_0_gram145_run0 := by decide +kernel

private theorem box12112_0_gram145_run : box12112_0_gram143_right.bind (run row12112Orientation.signs 32 0xb1a5b563b372a152b132a2b1b321b1a5b563b263b372b172b132b263b372a194b263b372917271327283728575327285752172837263b162a152653251322130) = box12112_0_gram145_run0 :=
  box12112_0_gram145_run0_eq

def box12112_0_gram145 : Tree 12 := .close 32 0xb1a5b563b372a152b132a2b1b321b1a5b563b263b372b172b132b263b372a194b263b372917271327283728575327285752172837263b162a152653251322130
private theorem box12112_0_gram145_checked : box12112_0_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram143_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram145_run (by decide +kernel)

def box12112_0_gram143 : Tree 12 := .split 1 0xa285 2 3 (29519347427611) box12112_0_gram144 box12112_0_gram145
private theorem box12112_0_gram143_checked : box12112_0_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram142_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram143_run box12112_0_gram143_left_eq box12112_0_gram143_right_eq box12112_0_gram144_checked box12112_0_gram145_checked

private def box12112_0_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram142_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b563b1325132b387a187a8b5a7b5b873b5637563b263b8327532b387538676b3b873b863b26351636532b3875386b873b173b863b3728132b2767683728372638163863276838652))).map Grid.toRows)
private def box12112_0_gram146_run0 : Option (Grid 12) := box12112_0_gram146_run0Rows.map Grid.ofRows
private theorem box12112_0_gram146_run0_eq : (box12112_0_gram142_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b563b1325132b387a187a8b5a7b5b873b5637563b263b8327532b387538676b3b873b863b26351636532b3875386b873b173b863b3728132b2767683728372638163863276838652)) = box12112_0_gram146_run0 := by decide +kernel

private def box12112_0_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram146_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a8b5b1a5b873b563b1325132b387))).map Grid.toRows)
private def box12112_0_gram146_run32 : Option (Grid 12) := box12112_0_gram146_run32Rows.map Grid.ofRows
private theorem box12112_0_gram146_run32_eq : (box12112_0_gram146_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a8b5b1a5b873b563b1325132b387)) = box12112_0_gram146_run32 := by decide +kernel

private theorem box12112_0_gram146_run : box12112_0_gram142_right.bind (run row12112Orientation.signs 41 0x51baa1b8a8b5b1a5b873b563b1325132b387a187a8b5a7b5b873b5637563b263b8327532b387538676b3b873b863b26351636532b3875386b873b173b863b3728132b2767683728372638163863276838652) = box12112_0_gram146_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51baa1b8a8b5b1a5b873b563b1325132b387a187a8b5a7b5b873b5637563b263b8327532b387538676b3b873b863b26351636532b3875386b873b173b863b3728132b2767683728372638163863276838652 box12112_0_gram146_run0_eq (box12112_0_gram146_run32_eq)

def box12112_0_gram146 : Tree 12 := .close 41 0x51baa1b8a8b5b1a5b873b563b1325132b387a187a8b5a7b5b873b5637563b263b8327532b387538676b3b873b863b26351636532b3875386b873b173b863b3728132b2767683728372638163863276838652
private theorem box12112_0_gram146_checked : box12112_0_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram142_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram146_run (by decide +kernel)

def box12112_0_gram142 : Tree 12 := .split 6 0x7683b2635162865265326132 2 8 (-132586579960204) box12112_0_gram143 box12112_0_gram146
private theorem box12112_0_gram142_checked : box12112_0_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram132_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram142_run box12112_0_gram142_left_eq box12112_0_gram142_right_eq box12112_0_gram143_checked box12112_0_gram146_checked

def box12112_0_gram132 : Tree 12 := .split 1 0x2130 3 6 (-14848526844376) box12112_0_gram133 box12112_0_gram142
theorem box12112_0_gram132_checked : box12112_0_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram131_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram132_run box12112_0_gram132_left_eq box12112_0_gram132_right_eq box12112_0_gram133_checked box12112_0_gram142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
