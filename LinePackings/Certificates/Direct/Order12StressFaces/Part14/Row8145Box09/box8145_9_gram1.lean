module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box09.Bounds

/-! # Gram checks for row 8145 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_9_gram1_run : box8145_9_gram0_left.bind (run row8145Orientation.signs 0 0x0) = box8145_9_gram0_left :=
  run_from_zero row8145Orientation.signs 0 box8145_9_gram0_left

private def box8145_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram0_left 0 0 5 6 (109761809411350) false).map Grid.toRows)
private def box8145_9_gram1_left : Option (Grid 12) := box8145_9_gram1_leftRows.map Grid.ofRows
private theorem box8145_9_gram1_left_eq : splitChild? row8145Orientation.signs box8145_9_gram0_left 0 0 5 6 (109761809411350) false = box8145_9_gram1_left := by decide +kernel

private def box8145_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram0_left 0 0 5 6 (109761809411350) true).map Grid.toRows)
private def box8145_9_gram1_right : Option (Grid 12) := box8145_9_gram1_rightRows.map Grid.ofRows
private theorem box8145_9_gram1_right_eq : splitChild? row8145Orientation.signs box8145_9_gram0_left 0 0 5 6 (109761809411350) true = box8145_9_gram1_right := by decide +kernel

private theorem box8145_9_gram2_run : box8145_9_gram1_left.bind (run row8145Orientation.signs 0 0x0) = box8145_9_gram1_left :=
  run_from_zero row8145Orientation.signs 0 box8145_9_gram1_left

private def box8145_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram1_left 0 0 1 5 (-9157891317178) false).map Grid.toRows)
private def box8145_9_gram2_left : Option (Grid 12) := box8145_9_gram2_leftRows.map Grid.ofRows
private theorem box8145_9_gram2_left_eq : splitChild? row8145Orientation.signs box8145_9_gram1_left 0 0 1 5 (-9157891317178) false = box8145_9_gram2_left := by decide +kernel

private def box8145_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram1_left 0 0 1 5 (-9157891317178) true).map Grid.toRows)
private def box8145_9_gram2_right : Option (Grid 12) := box8145_9_gram2_rightRows.map Grid.ofRows
private theorem box8145_9_gram2_right_eq : splitChild? row8145Orientation.signs box8145_9_gram1_left 0 0 1 5 (-9157891317178) true = box8145_9_gram2_right := by decide +kernel

private def box8145_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram2_left.bind (run row8145Orientation.signs 32 0xa18686a561a5a1846154a1525142a4328651425185416521542143213210218461542154a3b2a3628142514242516341824165215421632143213210b298b38782a6a265816521842154834251428651925182416521542143213210a38782a6816521846154215483429142514286516521542143214310321081652184514282a6816521848651824182a6a26581652154546186516521))).map Grid.toRows)
private def box8145_9_gram3_run0 : Option (Grid 12) := box8145_9_gram3_run0Rows.map Grid.ofRows
private theorem box8145_9_gram3_run0_eq : (box8145_9_gram2_left.bind (run row8145Orientation.signs 32 0xa18686a561a5a1846154a1525142a4328651425185416521542143213210218461542154a3b2a3628142514242516341824165215421632143213210b298b38782a6a265816521842154834251428651925182416521542143213210a38782a6816521846154215483429142514286516521542143214310321081652184514282a6816521848651824182a6a26581652154546186516521)) = box8145_9_gram3_run0 := by decide +kernel

private def box8145_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram3_run0.bind (run row8145Orientation.signs 32 0xa18686a561a5a1846154a1525142a4328651425185416521542143213210218461542154a3b2a3628142514242516341824165215421632143213210b298b38782a6a2658165218421548342514286519251824165215421))).map Grid.toRows)
private def box8145_9_gram3_run32 : Option (Grid 12) := box8145_9_gram3_run32Rows.map Grid.ofRows
private theorem box8145_9_gram3_run32_eq : (box8145_9_gram3_run0.bind (run row8145Orientation.signs 32 0xa18686a561a5a1846154a1525142a4328651425185416521542143213210218461542154a3b2a3628142514242516341824165215421632143213210b298b38782a6a2658165218421548342514286519251824165215421)) = box8145_9_gram3_run32 := by decide +kernel

private def box8145_9_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram3_run32.bind (run row8145Orientation.signs 12 0xa18686a561a5a1846154a1525142a4328651425185416521))).map Grid.toRows)
private def box8145_9_gram3_run64 : Option (Grid 12) := box8145_9_gram3_run64Rows.map Grid.ofRows
private theorem box8145_9_gram3_run64_eq : (box8145_9_gram3_run32.bind (run row8145Orientation.signs 12 0xa18686a561a5a1846154a1525142a4328651425185416521)) = box8145_9_gram3_run64 := by decide +kernel

private theorem box8145_9_gram3_run : box8145_9_gram2_left.bind (run row8145Orientation.signs 76 0xa18686a561a5a1846154a1525142a4328651425185416521542143213210218461542154a3b2a3628142514242516341824165215421632143213210b298b38782a6a265816521842154834251428651925182416521542143213210a38782a6816521846154215483429142514286516521542143214310321081652184514282a6816521848651824182a6a26581652154546186516521) = box8145_9_gram3_run64 :=
  run_from_eq row8145Orientation.signs 32 44 0xa18686a561a5a1846154a1525142a4328651425185416521542143213210218461542154a3b2a3628142514242516341824165215421632143213210b298b38782a6a265816521842154834251428651925182416521542143213210a38782a6816521846154215483429142514286516521542143214310321081652184514282a6816521848651824182a6a26581652154546186516521 box8145_9_gram3_run0_eq (run_from_eq row8145Orientation.signs 32 12 0xa18686a561a5a1846154a1525142a4328651425185416521542143213210218461542154a3b2a3628142514242516341824165215421632143213210b298b38782a6a2658165218421548342514286519251824165215421 box8145_9_gram3_run32_eq (box8145_9_gram3_run64_eq))

def box8145_9_gram3 : Tree 12 := .close 76 0xa18686a561a5a1846154a1525142a4328651425185416521542143213210218461542154a3b2a3628142514242516341824165215421632143213210b298b38782a6a265816521842154834251428651925182416521542143213210a38782a6816521846154215483429142514286516521542143214310321081652184514282a6816521848651824182a6a26581652154546186516521
private theorem box8145_9_gram3_checked : box8145_9_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram3_run (by decide +kernel)

private theorem box8145_9_gram4_run : box8145_9_gram2_right.bind (run row8145Orientation.signs 0 0x0) = box8145_9_gram2_right :=
  run_from_zero row8145Orientation.signs 0 box8145_9_gram2_right

private def box8145_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram2_right 0 0 4 5 (86919243143317) false).map Grid.toRows)
private def box8145_9_gram4_left : Option (Grid 12) := box8145_9_gram4_leftRows.map Grid.ofRows
private theorem box8145_9_gram4_left_eq : splitChild? row8145Orientation.signs box8145_9_gram2_right 0 0 4 5 (86919243143317) false = box8145_9_gram4_left := by decide +kernel

private def box8145_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram2_right 0 0 4 5 (86919243143317) true).map Grid.toRows)
private def box8145_9_gram4_right : Option (Grid 12) := box8145_9_gram4_rightRows.map Grid.ofRows
private theorem box8145_9_gram4_right_eq : splitChild? row8145Orientation.signs box8145_9_gram2_right 0 0 4 5 (86919243143317) true = box8145_9_gram4_right := by decide +kernel

private def box8145_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram4_left.bind (run row8145Orientation.signs 1 0x5341))).map Grid.toRows)
private def box8145_9_gram5_run0 : Option (Grid 12) := box8145_9_gram5_run0Rows.map Grid.ofRows
private theorem box8145_9_gram5_run0_eq : (box8145_9_gram4_left.bind (run row8145Orientation.signs 1 0x5341)) = box8145_9_gram5_run0 := by decide +kernel

private theorem box8145_9_gram5_run : box8145_9_gram4_left.bind (run row8145Orientation.signs 1 0x5341) = box8145_9_gram5_run0 :=
  box8145_9_gram5_run0_eq

private def box8145_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram5_run0 0 0 5 6 (66539608136632) false).map Grid.toRows)
private def box8145_9_gram5_left : Option (Grid 12) := box8145_9_gram5_leftRows.map Grid.ofRows
private theorem box8145_9_gram5_left_eq : splitChild? row8145Orientation.signs box8145_9_gram5_run0 0 0 5 6 (66539608136632) false = box8145_9_gram5_left := by decide +kernel

private def box8145_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram5_run0 0 0 5 6 (66539608136632) true).map Grid.toRows)
private def box8145_9_gram5_right : Option (Grid 12) := box8145_9_gram5_rightRows.map Grid.ofRows
private theorem box8145_9_gram5_right_eq : splitChild? row8145Orientation.signs box8145_9_gram5_run0 0 0 5 6 (66539608136632) true = box8145_9_gram5_right := by decide +kernel

private def box8145_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram5_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_9_gram6_run0 : Option (Grid 12) := box8145_9_gram6_run0Rows.map Grid.ofRows
private theorem box8145_9_gram6_run0_eq : (box8145_9_gram5_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_9_gram6_run0 := by decide +kernel

private theorem box8145_9_gram6_run : box8145_9_gram5_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_9_gram6_run0 :=
  box8145_9_gram6_run0_eq

def box8145_9_gram6 : Tree 12 := .close 2 0xa652a265
private theorem box8145_9_gram6_checked : box8145_9_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram6_run (by decide +kernel)

private def box8145_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram5_right.bind (run row8145Orientation.signs 2 0xa2658654))).map Grid.toRows)
private def box8145_9_gram7_run0 : Option (Grid 12) := box8145_9_gram7_run0Rows.map Grid.ofRows
private theorem box8145_9_gram7_run0_eq : (box8145_9_gram5_right.bind (run row8145Orientation.signs 2 0xa2658654)) = box8145_9_gram7_run0 := by decide +kernel

private theorem box8145_9_gram7_run : box8145_9_gram5_right.bind (run row8145Orientation.signs 2 0xa2658654) = box8145_9_gram7_run0 :=
  box8145_9_gram7_run0_eq

private def box8145_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram7_run0 0 0 1 5 (26948797603658) false).map Grid.toRows)
private def box8145_9_gram7_left : Option (Grid 12) := box8145_9_gram7_leftRows.map Grid.ofRows
private theorem box8145_9_gram7_left_eq : splitChild? row8145Orientation.signs box8145_9_gram7_run0 0 0 1 5 (26948797603658) false = box8145_9_gram7_left := by decide +kernel

private def box8145_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram7_run0 0 0 1 5 (26948797603658) true).map Grid.toRows)
private def box8145_9_gram7_right : Option (Grid 12) := box8145_9_gram7_rightRows.map Grid.ofRows
private theorem box8145_9_gram7_right_eq : splitChild? row8145Orientation.signs box8145_9_gram7_run0 0 0 1 5 (26948797603658) true = box8145_9_gram7_right := by decide +kernel

private def box8145_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram7_left.bind (run row8145Orientation.signs 6 0xa461a184a461a1658165a152))).map Grid.toRows)
private def box8145_9_gram8_run0 : Option (Grid 12) := box8145_9_gram8_run0Rows.map Grid.ofRows
private theorem box8145_9_gram8_run0_eq : (box8145_9_gram7_left.bind (run row8145Orientation.signs 6 0xa461a184a461a1658165a152)) = box8145_9_gram8_run0 := by decide +kernel

private theorem box8145_9_gram8_run : box8145_9_gram7_left.bind (run row8145Orientation.signs 6 0xa461a184a461a1658165a152) = box8145_9_gram8_run0 :=
  box8145_9_gram8_run0_eq

private def box8145_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram8_run0 0 0 4 5 (55118325002615) false).map Grid.toRows)
private def box8145_9_gram8_left : Option (Grid 12) := box8145_9_gram8_leftRows.map Grid.ofRows
private theorem box8145_9_gram8_left_eq : splitChild? row8145Orientation.signs box8145_9_gram8_run0 0 0 4 5 (55118325002615) false = box8145_9_gram8_left := by decide +kernel

private def box8145_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram8_run0 0 0 4 5 (55118325002615) true).map Grid.toRows)
private def box8145_9_gram8_right : Option (Grid 12) := box8145_9_gram8_rightRows.map Grid.ofRows
private theorem box8145_9_gram8_right_eq : splitChild? row8145Orientation.signs box8145_9_gram8_run0 0 0 4 5 (55118325002615) true = box8145_9_gram8_right := by decide +kernel

private def box8145_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram8_left.bind (run row8145Orientation.signs 21 0x658185618651854185a681a686a5a165a18461848651854181a686a5a184865185418165865461548541))).map Grid.toRows)
private def box8145_9_gram9_run0 : Option (Grid 12) := box8145_9_gram9_run0Rows.map Grid.ofRows
private theorem box8145_9_gram9_run0_eq : (box8145_9_gram8_left.bind (run row8145Orientation.signs 21 0x658185618651854185a681a686a5a165a18461848651854181a686a5a184865185418165865461548541)) = box8145_9_gram9_run0 := by decide +kernel

private theorem box8145_9_gram9_run : box8145_9_gram8_left.bind (run row8145Orientation.signs 21 0x658185618651854185a681a686a5a165a18461848651854181a686a5a184865185418165865461548541) = box8145_9_gram9_run0 :=
  box8145_9_gram9_run0_eq

def box8145_9_gram9 : Tree 12 := .close 21 0x658185618651854185a681a686a5a165a18461848651854181a686a5a184865185418165865461548541
private theorem box8145_9_gram9_checked : box8145_9_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram9_run (by decide +kernel)

private def box8145_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram8_right.bind (run row8145Orientation.signs 23 0x51a8a19885a681a686a5a1655194a1848691a461854196b891a881a6a165a18491649654865491546154a4526541))).map Grid.toRows)
private def box8145_9_gram10_run0 : Option (Grid 12) := box8145_9_gram10_run0Rows.map Grid.ofRows
private theorem box8145_9_gram10_run0_eq : (box8145_9_gram8_right.bind (run row8145Orientation.signs 23 0x51a8a19885a681a686a5a1655194a1848691a461854196b891a881a6a165a18491649654865491546154a4526541)) = box8145_9_gram10_run0 := by decide +kernel

private theorem box8145_9_gram10_run : box8145_9_gram8_right.bind (run row8145Orientation.signs 23 0x51a8a19885a681a686a5a1655194a1848691a461854196b891a881a6a165a18491649654865491546154a4526541) = box8145_9_gram10_run0 :=
  box8145_9_gram10_run0_eq

def box8145_9_gram10 : Tree 12 := .close 23 0x51a8a19885a681a686a5a1655194a1848691a461854196b891a881a6a165a18491649654865491546154a4526541
private theorem box8145_9_gram10_checked : box8145_9_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram10_run (by decide +kernel)

def box8145_9_gram8 : Tree 12 := .split 6 0xa461a184a461a1658165a152 4 5 (55118325002615) box8145_9_gram9 box8145_9_gram10
private theorem box8145_9_gram8_checked : box8145_9_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram8_run box8145_9_gram8_left_eq box8145_9_gram8_right_eq box8145_9_gram9_checked box8145_9_gram10_checked

private def box8145_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram7_right.bind (run row8145Orientation.signs 2 0x4310a152))).map Grid.toRows)
private def box8145_9_gram11_run0 : Option (Grid 12) := box8145_9_gram11_run0Rows.map Grid.ofRows
private theorem box8145_9_gram11_run0_eq : (box8145_9_gram7_right.bind (run row8145Orientation.signs 2 0x4310a152)) = box8145_9_gram11_run0 := by decide +kernel

private theorem box8145_9_gram11_run : box8145_9_gram7_right.bind (run row8145Orientation.signs 2 0x4310a152) = box8145_9_gram11_run0 :=
  box8145_9_gram11_run0_eq

private def box8145_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram11_run0 0 0 4 5 (55118325002615) false).map Grid.toRows)
private def box8145_9_gram11_left : Option (Grid 12) := box8145_9_gram11_leftRows.map Grid.ofRows
private theorem box8145_9_gram11_left_eq : splitChild? row8145Orientation.signs box8145_9_gram11_run0 0 0 4 5 (55118325002615) false = box8145_9_gram11_left := by decide +kernel

private def box8145_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram11_run0 0 0 4 5 (55118325002615) true).map Grid.toRows)
private def box8145_9_gram11_right : Option (Grid 12) := box8145_9_gram11_rightRows.map Grid.ofRows
private theorem box8145_9_gram11_right_eq : splitChild? row8145Orientation.signs box8145_9_gram11_run0 0 0 4 5 (55118325002615) true = box8145_9_gram11_right := by decide +kernel

private def box8145_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram11_left.bind (run row8145Orientation.signs 9 0x81658654854143108165402186b996542154))).map Grid.toRows)
private def box8145_9_gram12_run0 : Option (Grid 12) := box8145_9_gram12_run0Rows.map Grid.ofRows
private theorem box8145_9_gram12_run0_eq : (box8145_9_gram11_left.bind (run row8145Orientation.signs 9 0x81658654854143108165402186b996542154)) = box8145_9_gram12_run0 := by decide +kernel

private theorem box8145_9_gram12_run : box8145_9_gram11_left.bind (run row8145Orientation.signs 9 0x81658654854143108165402186b996542154) = box8145_9_gram12_run0 :=
  box8145_9_gram12_run0_eq

private def box8145_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram12_run0 0 0 5 6 (88150708773991) false).map Grid.toRows)
private def box8145_9_gram12_left : Option (Grid 12) := box8145_9_gram12_leftRows.map Grid.ofRows
private theorem box8145_9_gram12_left_eq : splitChild? row8145Orientation.signs box8145_9_gram12_run0 0 0 5 6 (88150708773991) false = box8145_9_gram12_left := by decide +kernel

private def box8145_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram12_run0 0 0 5 6 (88150708773991) true).map Grid.toRows)
private def box8145_9_gram12_right : Option (Grid 12) := box8145_9_gram12_rightRows.map Grid.ofRows
private theorem box8145_9_gram12_right_eq : splitChild? row8145Orientation.signs box8145_9_gram12_run0 0 0 5 6 (88150708773991) true = box8145_9_gram12_right := by decide +kernel

private def box8145_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram12_left.bind (run row8145Orientation.signs 32 0x312032b8b298b38782a686a5b38521848654b35443828342854182415321432121303210b59885a682a681a621a686a5a1846184865485412130321042a681a621a686a5a465a1848654a4525342854121303210a465a265a165816586548541))).map Grid.toRows)
private def box8145_9_gram13_run0 : Option (Grid 12) := box8145_9_gram13_run0Rows.map Grid.ofRows
private theorem box8145_9_gram13_run0_eq : (box8145_9_gram12_left.bind (run row8145Orientation.signs 32 0x312032b8b298b38782a686a5b38521848654b35443828342854182415321432121303210b59885a682a681a621a686a5a1846184865485412130321042a681a621a686a5a465a1848654a4525342854121303210a465a265a165816586548541)) = box8145_9_gram13_run0 := by decide +kernel

private def box8145_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram13_run0.bind (run row8145Orientation.signs 16 0x312032b8b298b38782a686a5b38521848654b354438283428541824153214321))).map Grid.toRows)
private def box8145_9_gram13_run32 : Option (Grid 12) := box8145_9_gram13_run32Rows.map Grid.ofRows
private theorem box8145_9_gram13_run32_eq : (box8145_9_gram13_run0.bind (run row8145Orientation.signs 16 0x312032b8b298b38782a686a5b38521848654b354438283428541824153214321)) = box8145_9_gram13_run32 := by decide +kernel

private theorem box8145_9_gram13_run : box8145_9_gram12_left.bind (run row8145Orientation.signs 48 0x312032b8b298b38782a686a5b38521848654b35443828342854182415321432121303210b59885a682a681a621a686a5a1846184865485412130321042a681a621a686a5a465a1848654a4525342854121303210a465a265a165816586548541) = box8145_9_gram13_run32 :=
  run_from_eq row8145Orientation.signs 32 16 0x312032b8b298b38782a686a5b38521848654b35443828342854182415321432121303210b59885a682a681a621a686a5a1846184865485412130321042a681a621a686a5a465a1848654a4525342854121303210a465a265a165816586548541 box8145_9_gram13_run0_eq (box8145_9_gram13_run32_eq)

def box8145_9_gram13 : Tree 12 := .close 48 0x312032b8b298b38782a686a5b38521848654b35443828342854182415321432121303210b59885a682a681a621a686a5a1846184865485412130321042a681a621a686a5a465a1848654a4525342854121303210a465a265a165816586548541
private theorem box8145_9_gram13_checked : box8145_9_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram13_run (by decide +kernel)

private def box8145_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram12_right.bind (run row8145Orientation.signs 27 0x823183212130321082a681a686a5a18421848654a452815283428541824143212130321085a682a686a5a265a1658165216586548541))).map Grid.toRows)
private def box8145_9_gram14_run0 : Option (Grid 12) := box8145_9_gram14_run0Rows.map Grid.ofRows
private theorem box8145_9_gram14_run0_eq : (box8145_9_gram12_right.bind (run row8145Orientation.signs 27 0x823183212130321082a681a686a5a18421848654a452815283428541824143212130321085a682a686a5a265a1658165216586548541)) = box8145_9_gram14_run0 := by decide +kernel

private theorem box8145_9_gram14_run : box8145_9_gram12_right.bind (run row8145Orientation.signs 27 0x823183212130321082a681a686a5a18421848654a452815283428541824143212130321085a682a686a5a265a1658165216586548541) = box8145_9_gram14_run0 :=
  box8145_9_gram14_run0_eq

def box8145_9_gram14 : Tree 12 := .close 27 0x823183212130321082a681a686a5a18421848654a452815283428541824143212130321085a682a686a5a265a1658165216586548541
private theorem box8145_9_gram14_checked : box8145_9_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram14_run (by decide +kernel)

def box8145_9_gram12 : Tree 12 := .split 9 0x81658654854143108165402186b996542154 5 6 (88150708773991) box8145_9_gram13 box8145_9_gram14
private theorem box8145_9_gram12_checked : box8145_9_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram12_run box8145_9_gram12_left_eq box8145_9_gram12_right_eq box8145_9_gram13_checked box8145_9_gram14_checked

private def box8145_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram11_right.bind (run row8145Orientation.signs 32 0x4073748274517241713070a970434382a052834290514051a03170314321502171302130321070a9a3872184a392a062a152a05283428291a35190516051532143215021213032102184914282912130321071a9a184218472648192829182a9a4b874b882a6b465a16575648654925491542154a45250425341))).map Grid.toRows)
private def box8145_9_gram15_run0 : Option (Grid 12) := box8145_9_gram15_run0Rows.map Grid.ofRows
private theorem box8145_9_gram15_run0_eq : (box8145_9_gram11_right.bind (run row8145Orientation.signs 32 0x4073748274517241713070a970434382a052834290514051a03170314321502171302130321070a9a3872184a392a062a152a05283428291a35190516051532143215021213032102184914282912130321071a9a184218472648192829182a9a4b874b882a6b465a16575648654925491542154a45250425341)) = box8145_9_gram15_run0 := by decide +kernel

private def box8145_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram15_run0.bind (run row8145Orientation.signs 29 0x4073748274517241713070a970434382a052834290514051a03170314321502171302130321070a9a3872184a392a062a152a05283428291a351))).map Grid.toRows)
private def box8145_9_gram15_run32 : Option (Grid 12) := box8145_9_gram15_run32Rows.map Grid.ofRows
private theorem box8145_9_gram15_run32_eq : (box8145_9_gram15_run0.bind (run row8145Orientation.signs 29 0x4073748274517241713070a970434382a052834290514051a03170314321502171302130321070a9a3872184a392a062a152a05283428291a351)) = box8145_9_gram15_run32 := by decide +kernel

private theorem box8145_9_gram15_run : box8145_9_gram11_right.bind (run row8145Orientation.signs 61 0x4073748274517241713070a970434382a052834290514051a03170314321502171302130321070a9a3872184a392a062a152a05283428291a35190516051532143215021213032102184914282912130321071a9a184218472648192829182a9a4b874b882a6b465a16575648654925491542154a45250425341) = box8145_9_gram15_run32 :=
  run_from_eq row8145Orientation.signs 32 29 0x4073748274517241713070a970434382a052834290514051a03170314321502171302130321070a9a3872184a392a062a152a05283428291a35190516051532143215021213032102184914282912130321071a9a184218472648192829182a9a4b874b882a6b465a16575648654925491542154a45250425341 box8145_9_gram15_run0_eq (box8145_9_gram15_run32_eq)

def box8145_9_gram15 : Tree 12 := .close 61 0x4073748274517241713070a970434382a052834290514051a03170314321502171302130321070a9a3872184a392a062a152a05283428291a35190516051532143215021213032102184914282912130321071a9a184218472648192829182a9a4b874b882a6b465a16575648654925491542154a45250425341
private theorem box8145_9_gram15_checked : box8145_9_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram15_run (by decide +kernel)

def box8145_9_gram11 : Tree 12 := .split 2 0x4310a152 4 5 (55118325002615) box8145_9_gram12 box8145_9_gram15
private theorem box8145_9_gram11_checked : box8145_9_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram11_run box8145_9_gram11_left_eq box8145_9_gram11_right_eq box8145_9_gram12_checked box8145_9_gram15_checked

def box8145_9_gram7 : Tree 12 := .split 2 0xa2658654 1 5 (26948797603658) box8145_9_gram8 box8145_9_gram11
private theorem box8145_9_gram7_checked : box8145_9_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram7_run box8145_9_gram7_left_eq box8145_9_gram7_right_eq box8145_9_gram8_checked box8145_9_gram11_checked

def box8145_9_gram5 : Tree 12 := .split 1 0x5341 5 6 (66539608136632) box8145_9_gram6 box8145_9_gram7
private theorem box8145_9_gram5_checked : box8145_9_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram5_run box8145_9_gram5_left_eq box8145_9_gram5_right_eq box8145_9_gram6_checked box8145_9_gram7_checked

private def box8145_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram4_right.bind (run row8145Orientation.signs 10 0xa152a1848165a452865454616541a4b8b465a265))).map Grid.toRows)
private def box8145_9_gram16_run0 : Option (Grid 12) := box8145_9_gram16_run0Rows.map Grid.ofRows
private theorem box8145_9_gram16_run0_eq : (box8145_9_gram4_right.bind (run row8145Orientation.signs 10 0xa152a1848165a452865454616541a4b8b465a265)) = box8145_9_gram16_run0 := by decide +kernel

private theorem box8145_9_gram16_run : box8145_9_gram4_right.bind (run row8145Orientation.signs 10 0xa152a1848165a452865454616541a4b8b465a265) = box8145_9_gram16_run0 :=
  box8145_9_gram16_run0_eq

private def box8145_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram16_run0 0 0 5 6 (58265471359697) false).map Grid.toRows)
private def box8145_9_gram16_left : Option (Grid 12) := box8145_9_gram16_leftRows.map Grid.ofRows
private theorem box8145_9_gram16_left_eq : splitChild? row8145Orientation.signs box8145_9_gram16_run0 0 0 5 6 (58265471359697) false = box8145_9_gram16_left := by decide +kernel

private def box8145_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram16_run0 0 0 5 6 (58265471359697) true).map Grid.toRows)
private def box8145_9_gram16_right : Option (Grid 12) := box8145_9_gram16_rightRows.map Grid.ofRows
private theorem box8145_9_gram16_right_eq : splitChild? row8145Orientation.signs box8145_9_gram16_run0 0 0 5 6 (58265471359697) true = box8145_9_gram16_right := by decide +kernel

private def box8145_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram16_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_9_gram17_run0 : Option (Grid 12) := box8145_9_gram17_run0Rows.map Grid.ofRows
private theorem box8145_9_gram17_run0_eq : (box8145_9_gram16_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_9_gram17_run0 := by decide +kernel

private theorem box8145_9_gram17_run : box8145_9_gram16_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_9_gram17_run0 :=
  box8145_9_gram17_run0_eq

def box8145_9_gram17 : Tree 12 := .close 1 0xa652
private theorem box8145_9_gram17_checked : box8145_9_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram17_run (by decide +kernel)

private def box8145_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram16_right.bind (run row8145Orientation.signs 29 0x7261723172307130321071a991a8a19821a6a165a1849164915461542154546196516541703171a9a4b881a6b465a16551648654915461545461))).map Grid.toRows)
private def box8145_9_gram18_run0 : Option (Grid 12) := box8145_9_gram18_run0Rows.map Grid.ofRows
private theorem box8145_9_gram18_run0_eq : (box8145_9_gram16_right.bind (run row8145Orientation.signs 29 0x7261723172307130321071a991a8a19821a6a165a1849164915461542154546196516541703171a9a4b881a6b465a16551648654915461545461)) = box8145_9_gram18_run0 := by decide +kernel

private theorem box8145_9_gram18_run : box8145_9_gram16_right.bind (run row8145Orientation.signs 29 0x7261723172307130321071a991a8a19821a6a165a1849164915461542154546196516541703171a9a4b881a6b465a16551648654915461545461) = box8145_9_gram18_run0 :=
  box8145_9_gram18_run0_eq

def box8145_9_gram18 : Tree 12 := .close 29 0x7261723172307130321071a991a8a19821a6a165a1849164915461542154546196516541703171a9a4b881a6b465a16551648654915461545461
private theorem box8145_9_gram18_checked : box8145_9_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram18_run (by decide +kernel)

def box8145_9_gram16 : Tree 12 := .split 10 0xa152a1848165a452865454616541a4b8b465a265 5 6 (58265471359697) box8145_9_gram17 box8145_9_gram18
private theorem box8145_9_gram16_checked : box8145_9_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram16_run box8145_9_gram16_left_eq box8145_9_gram16_right_eq box8145_9_gram17_checked box8145_9_gram18_checked

def box8145_9_gram4 : Tree 12 := .split 0 0x0 4 5 (86919243143317) box8145_9_gram5 box8145_9_gram16
private theorem box8145_9_gram4_checked : box8145_9_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram4_run box8145_9_gram4_left_eq box8145_9_gram4_right_eq box8145_9_gram5_checked box8145_9_gram16_checked

def box8145_9_gram2 : Tree 12 := .split 0 0x0 1 5 (-9157891317178) box8145_9_gram3 box8145_9_gram4
private theorem box8145_9_gram2_checked : box8145_9_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram2_run box8145_9_gram2_left_eq box8145_9_gram2_right_eq box8145_9_gram3_checked box8145_9_gram4_checked

private def box8145_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram1_right.bind (run row8145Orientation.signs 14 0xa18481b5b15496b8a195b194b1649164965486545461a4b8b4655164))).map Grid.toRows)
private def box8145_9_gram19_run0 : Option (Grid 12) := box8145_9_gram19_run0Rows.map Grid.ofRows
private theorem box8145_9_gram19_run0_eq : (box8145_9_gram1_right.bind (run row8145Orientation.signs 14 0xa18481b5b15496b8a195b194b1649164965486545461a4b8b4655164)) = box8145_9_gram19_run0 := by decide +kernel

private theorem box8145_9_gram19_run : box8145_9_gram1_right.bind (run row8145Orientation.signs 14 0xa18481b5b15496b8a195b194b1649164965486545461a4b8b4655164) = box8145_9_gram19_run0 :=
  box8145_9_gram19_run0_eq

private def box8145_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram19_run0 0 0 5 6 (147383618108751) false).map Grid.toRows)
private def box8145_9_gram19_left : Option (Grid 12) := box8145_9_gram19_leftRows.map Grid.ofRows
private theorem box8145_9_gram19_left_eq : splitChild? row8145Orientation.signs box8145_9_gram19_run0 0 0 5 6 (147383618108751) false = box8145_9_gram19_left := by decide +kernel

private def box8145_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_9_gram19_run0 0 0 5 6 (147383618108751) true).map Grid.toRows)
private def box8145_9_gram19_right : Option (Grid 12) := box8145_9_gram19_rightRows.map Grid.ofRows
private theorem box8145_9_gram19_right_eq : splitChild? row8145Orientation.signs box8145_9_gram19_run0 0 0 5 6 (147383618108751) true = box8145_9_gram19_right := by decide +kernel

private def box8145_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram19_left.bind (run row8145Orientation.signs 32 0x21a5a265a284a1845162a432a3518241652153214321213053103210a38751a621a6a184834282414321502121304310321081a621a6a165a15240212130321082a621a6a265))).map Grid.toRows)
private def box8145_9_gram20_run0 : Option (Grid 12) := box8145_9_gram20_run0Rows.map Grid.ofRows
private theorem box8145_9_gram20_run0_eq : (box8145_9_gram19_left.bind (run row8145Orientation.signs 32 0x21a5a265a284a1845162a432a3518241652153214321213053103210a38751a621a6a184834282414321502121304310321081a621a6a165a15240212130321082a621a6a265)) = box8145_9_gram20_run0 := by decide +kernel

private def box8145_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram20_run0.bind (run row8145Orientation.signs 3 0x21a5a265a284))).map Grid.toRows)
private def box8145_9_gram20_run32 : Option (Grid 12) := box8145_9_gram20_run32Rows.map Grid.ofRows
private theorem box8145_9_gram20_run32_eq : (box8145_9_gram20_run0.bind (run row8145Orientation.signs 3 0x21a5a265a284)) = box8145_9_gram20_run32 := by decide +kernel

private theorem box8145_9_gram20_run : box8145_9_gram19_left.bind (run row8145Orientation.signs 35 0x21a5a265a284a1845162a432a3518241652153214321213053103210a38751a621a6a184834282414321502121304310321081a621a6a165a15240212130321082a621a6a265) = box8145_9_gram20_run32 :=
  run_from_eq row8145Orientation.signs 32 3 0x21a5a265a284a1845162a432a3518241652153214321213053103210a38751a621a6a184834282414321502121304310321081a621a6a165a15240212130321082a621a6a265 box8145_9_gram20_run0_eq (box8145_9_gram20_run32_eq)

def box8145_9_gram20 : Tree 12 := .close 35 0x21a5a265a284a1845162a432a3518241652153214321213053103210a38751a621a6a184834282414321502121304310321081a621a6a165a15240212130321082a621a6a265
private theorem box8145_9_gram20_checked : box8145_9_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box8145_9_gram20_run (by decide +kernel)

private def box8145_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_9_gram19_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_9_gram21_run0 : Option (Grid 12) := box8145_9_gram21_run0Rows.map Grid.ofRows
private theorem box8145_9_gram21_run0_eq : (box8145_9_gram19_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_9_gram21_run0 := by decide +kernel

private theorem box8145_9_gram21_run : box8145_9_gram19_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_9_gram21_run0 :=
  box8145_9_gram21_run0_eq

def box8145_9_gram21 : Tree 12 := .close 1 0x9065
private theorem box8145_9_gram21_checked : box8145_9_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box8145_9_gram21_run (by decide +kernel)

def box8145_9_gram19 : Tree 12 := .split 14 0xa18481b5b15496b8a195b194b1649164965486545461a4b8b4655164 5 6 (147383618108751) box8145_9_gram20 box8145_9_gram21
private theorem box8145_9_gram19_checked : box8145_9_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box8145_9_gram19_run box8145_9_gram19_left_eq box8145_9_gram19_right_eq box8145_9_gram20_checked box8145_9_gram21_checked

def box8145_9_gram1 : Tree 12 := .split 0 0x0 5 6 (109761809411350) box8145_9_gram2 box8145_9_gram19
theorem box8145_9_gram1_checked : box8145_9_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_9_gram1_run box8145_9_gram1_left_eq box8145_9_gram1_right_eq box8145_9_gram2_checked box8145_9_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
