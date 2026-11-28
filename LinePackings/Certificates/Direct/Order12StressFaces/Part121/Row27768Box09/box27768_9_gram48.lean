module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box09.Bounds

/-! # Gram checks for row 27768 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27768_9_gram48_run : box27768_9_gram0_right.bind (run row27768Orientation.signs 0 0x0) = box27768_9_gram0_right :=
  run_from_zero row27768Orientation.signs 0 box27768_9_gram0_right

private def box27768_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram0_right 0 0 1 2 (88332935587362) false).map Grid.toRows)
private def box27768_9_gram48_left : Option (Grid 12) := box27768_9_gram48_leftRows.map Grid.ofRows
private theorem box27768_9_gram48_left_eq : splitChild? row27768Orientation.signs box27768_9_gram0_right 0 0 1 2 (88332935587362) false = box27768_9_gram48_left := by decide +kernel

private def box27768_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram0_right 0 0 1 2 (88332935587362) true).map Grid.toRows)
private def box27768_9_gram48_right : Option (Grid 12) := box27768_9_gram48_rightRows.map Grid.ofRows
private theorem box27768_9_gram48_right_eq : splitChild? row27768Orientation.signs box27768_9_gram0_right 0 0 1 2 (88332935587362) true = box27768_9_gram48_right := by decide +kernel

private def box27768_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram48_left.bind (run row27768Orientation.signs 1 0x52a1))).map Grid.toRows)
private def box27768_9_gram49_run0 : Option (Grid 12) := box27768_9_gram49_run0Rows.map Grid.ofRows
private theorem box27768_9_gram49_run0_eq : (box27768_9_gram48_left.bind (run row27768Orientation.signs 1 0x52a1)) = box27768_9_gram49_run0 := by decide +kernel

private theorem box27768_9_gram49_run : box27768_9_gram48_left.bind (run row27768Orientation.signs 1 0x52a1) = box27768_9_gram49_run0 :=
  box27768_9_gram49_run0_eq

private def box27768_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram49_run0 0 0 0 5 (162505405643904) false).map Grid.toRows)
private def box27768_9_gram49_left : Option (Grid 12) := box27768_9_gram49_leftRows.map Grid.ofRows
private theorem box27768_9_gram49_left_eq : splitChild? row27768Orientation.signs box27768_9_gram49_run0 0 0 0 5 (162505405643904) false = box27768_9_gram49_left := by decide +kernel

private def box27768_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram49_run0 0 0 0 5 (162505405643904) true).map Grid.toRows)
private def box27768_9_gram49_right : Option (Grid 12) := box27768_9_gram49_rightRows.map Grid.ofRows
private theorem box27768_9_gram49_right_eq : splitChild? row27768Orientation.signs box27768_9_gram49_run0 0 0 0 5 (162505405643904) true = box27768_9_gram49_right := by decide +kernel

private def box27768_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram49_left.bind (run row27768Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27768_9_gram50_run0 : Option (Grid 12) := box27768_9_gram50_run0Rows.map Grid.ofRows
private theorem box27768_9_gram50_run0_eq : (box27768_9_gram49_left.bind (run row27768Orientation.signs 1 0x4051)) = box27768_9_gram50_run0 := by decide +kernel

private theorem box27768_9_gram50_run : box27768_9_gram49_left.bind (run row27768Orientation.signs 1 0x4051) = box27768_9_gram50_run0 :=
  box27768_9_gram50_run0_eq

private def box27768_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram50_run0 0 0 1 2 (55825171224638) false).map Grid.toRows)
private def box27768_9_gram50_left : Option (Grid 12) := box27768_9_gram50_leftRows.map Grid.ofRows
private theorem box27768_9_gram50_left_eq : splitChild? row27768Orientation.signs box27768_9_gram50_run0 0 0 1 2 (55825171224638) false = box27768_9_gram50_left := by decide +kernel

private def box27768_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram50_run0 0 0 1 2 (55825171224638) true).map Grid.toRows)
private def box27768_9_gram50_right : Option (Grid 12) := box27768_9_gram50_rightRows.map Grid.ofRows
private theorem box27768_9_gram50_right_eq : splitChild? row27768Orientation.signs box27768_9_gram50_run0 0 0 1 2 (55825171224638) true = box27768_9_gram50_right := by decide +kernel

private def box27768_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram50_left.bind (run row27768Orientation.signs 3 0x82a182a7a271))).map Grid.toRows)
private def box27768_9_gram51_run0 : Option (Grid 12) := box27768_9_gram51_run0Rows.map Grid.ofRows
private theorem box27768_9_gram51_run0_eq : (box27768_9_gram50_left.bind (run row27768Orientation.signs 3 0x82a182a7a271)) = box27768_9_gram51_run0 := by decide +kernel

private theorem box27768_9_gram51_run : box27768_9_gram50_left.bind (run row27768Orientation.signs 3 0x82a182a7a271) = box27768_9_gram51_run0 :=
  box27768_9_gram51_run0_eq

private def box27768_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram51_run0 0 0 0 5 (140016987361936) false).map Grid.toRows)
private def box27768_9_gram51_left : Option (Grid 12) := box27768_9_gram51_leftRows.map Grid.ofRows
private theorem box27768_9_gram51_left_eq : splitChild? row27768Orientation.signs box27768_9_gram51_run0 0 0 0 5 (140016987361936) false = box27768_9_gram51_left := by decide +kernel

private def box27768_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram51_run0 0 0 0 5 (140016987361936) true).map Grid.toRows)
private def box27768_9_gram51_right : Option (Grid 12) := box27768_9_gram51_rightRows.map Grid.ofRows
private theorem box27768_9_gram51_right_eq : splitChild? row27768Orientation.signs box27768_9_gram51_run0 0 0 0 5 (140016987361936) true = box27768_9_gram51_right := by decide +kernel

private def box27768_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram51_left.bind (run row27768Orientation.signs 16 0x90534390954090539540a0839253905373a240518431a3214350325053105210))).map Grid.toRows)
private def box27768_9_gram52_run0 : Option (Grid 12) := box27768_9_gram52_run0Rows.map Grid.ofRows
private theorem box27768_9_gram52_run0_eq : (box27768_9_gram51_left.bind (run row27768Orientation.signs 16 0x90534390954090539540a0839253905373a240518431a3214350325053105210)) = box27768_9_gram52_run0 := by decide +kernel

private theorem box27768_9_gram52_run : box27768_9_gram51_left.bind (run row27768Orientation.signs 16 0x90534390954090539540a0839253905373a240518431a3214350325053105210) = box27768_9_gram52_run0 :=
  box27768_9_gram52_run0_eq

private def box27768_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram52_run0 0 0 1 2 (39571289043276) false).map Grid.toRows)
private def box27768_9_gram52_left : Option (Grid 12) := box27768_9_gram52_leftRows.map Grid.ofRows
private theorem box27768_9_gram52_left_eq : splitChild? row27768Orientation.signs box27768_9_gram52_run0 0 0 1 2 (39571289043276) false = box27768_9_gram52_left := by decide +kernel

private def box27768_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram52_run0 0 0 1 2 (39571289043276) true).map Grid.toRows)
private def box27768_9_gram52_right : Option (Grid 12) := box27768_9_gram52_rightRows.map Grid.ofRows
private theorem box27768_9_gram52_right_eq : splitChild? row27768Orientation.signs box27768_9_gram52_run0 0 0 1 2 (39571289043276) true = box27768_9_gram52_right := by decide +kernel

private def box27768_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram52_left.bind (run row27768Orientation.signs 32 0x96b875a882b6b285708485a281a2a1828472607287a1a27187218021864082b6708481a2a1828472607287a18721802184909840864082b6708481a28472607287a18721802184909840864082b6708481a28472607287a18721864082b6708481a28472607287a1872184909840864082b6708484726072813287a18721802184909840864082b6708484728132872184909840864082b684a5b28585a2864082b684a5b28585a282b6b5938490a4808640b3a8a02180218490b2648593647260529832843282a1a081a27142517521a3218021925052103210))).map Grid.toRows)
private def box27768_9_gram53_run0 : Option (Grid 12) := box27768_9_gram53_run0Rows.map Grid.ofRows
private theorem box27768_9_gram53_run0_eq : (box27768_9_gram52_left.bind (run row27768Orientation.signs 32 0x96b875a882b6b285708485a281a2a1828472607287a1a27187218021864082b6708481a2a1828472607287a18721802184909840864082b6708481a28472607287a18721802184909840864082b6708481a28472607287a18721864082b6708481a28472607287a1872184909840864082b6708484726072813287a18721802184909840864082b6708484728132872184909840864082b684a5b28585a2864082b684a5b28585a282b6b5938490a4808640b3a8a02180218490b2648593647260529832843282a1a081a27142517521a3218021925052103210)) = box27768_9_gram53_run0 := by decide +kernel

private def box27768_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram53_run0.bind (run row27768Orientation.signs 32 0x96b875a882b6b285708485a281a2a1828472607287a1a27187218021864082b6708481a2a1828472607287a18721802184909840864082b6708481a28472607287a18721802184909840864082b6708481a28472607287a18721864082b6708481a28472607287a1872184909840864082b6708484726072813287a18721802184909840864082b6708484728132872184909840864082b684a5))).map Grid.toRows)
private def box27768_9_gram53_run32 : Option (Grid 12) := box27768_9_gram53_run32Rows.map Grid.ofRows
private theorem box27768_9_gram53_run32_eq : (box27768_9_gram53_run0.bind (run row27768Orientation.signs 32 0x96b875a882b6b285708485a281a2a1828472607287a1a27187218021864082b6708481a2a1828472607287a18721802184909840864082b6708481a28472607287a18721802184909840864082b6708481a28472607287a18721864082b6708481a28472607287a1872184909840864082b6708484726072813287a18721802184909840864082b6708484728132872184909840864082b684a5)) = box27768_9_gram53_run32 := by decide +kernel

private def box27768_9_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram53_run32.bind (run row27768Orientation.signs 32 0x96b875a882b6b285708485a281a2a1828472607287a1a27187218021864082b6708481a2a1828472607287a18721802184909840864082b6708481a28472607287a18721802184909840864082b6708481a28472607287a18721))).map Grid.toRows)
private def box27768_9_gram53_run64 : Option (Grid 12) := box27768_9_gram53_run64Rows.map Grid.ofRows
private theorem box27768_9_gram53_run64_eq : (box27768_9_gram53_run32.bind (run row27768Orientation.signs 32 0x96b875a882b6b285708485a281a2a1828472607287a1a27187218021864082b6708481a2a1828472607287a18721802184909840864082b6708481a28472607287a18721802184909840864082b6708481a28472607287a18721)) = box27768_9_gram53_run64 := by decide +kernel

private def box27768_9_gram53_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram53_run64.bind (run row27768Orientation.signs 13 0x96b875a882b6b285708485a281a2a1828472607287a1a2718721))).map Grid.toRows)
private def box27768_9_gram53_run96 : Option (Grid 12) := box27768_9_gram53_run96Rows.map Grid.ofRows
private theorem box27768_9_gram53_run96_eq : (box27768_9_gram53_run64.bind (run row27768Orientation.signs 13 0x96b875a882b6b285708485a281a2a1828472607287a1a2718721)) = box27768_9_gram53_run96 := by decide +kernel

private theorem box27768_9_gram53_run : box27768_9_gram52_left.bind (run row27768Orientation.signs 109 0x96b875a882b6b285708485a281a2a1828472607287a1a27187218021864082b6708481a2a1828472607287a18721802184909840864082b6708481a28472607287a18721802184909840864082b6708481a28472607287a18721864082b6708481a28472607287a1872184909840864082b6708484726072813287a18721802184909840864082b6708484728132872184909840864082b684a5b28585a2864082b684a5b28585a282b6b5938490a4808640b3a8a02180218490b2648593647260529832843282a1a081a27142517521a3218021925052103210) = box27768_9_gram53_run96 :=
  run_from_eq row27768Orientation.signs 32 77 0x96b875a882b6b285708485a281a2a1828472607287a1a27187218021864082b6708481a2a1828472607287a18721802184909840864082b6708481a28472607287a18721802184909840864082b6708481a28472607287a18721864082b6708481a28472607287a1872184909840864082b6708484726072813287a18721802184909840864082b6708484728132872184909840864082b684a5b28585a2864082b684a5b28585a282b6b5938490a4808640b3a8a02180218490b2648593647260529832843282a1a081a27142517521a3218021925052103210 box27768_9_gram53_run0_eq (run_from_eq row27768Orientation.signs 32 45 0x96b875a882b6b285708485a281a2a1828472607287a1a27187218021864082b6708481a2a1828472607287a18721802184909840864082b6708481a28472607287a18721802184909840864082b6708481a28472607287a18721864082b6708481a28472607287a1872184909840864082b6708484726072813287a18721802184909840864082b6708484728132872184909840864082b684a5 box27768_9_gram53_run32_eq (run_from_eq row27768Orientation.signs 32 13 0x96b875a882b6b285708485a281a2a1828472607287a1a27187218021864082b6708481a2a1828472607287a18721802184909840864082b6708481a28472607287a18721802184909840864082b6708481a28472607287a18721 box27768_9_gram53_run64_eq (box27768_9_gram53_run96_eq)))

private def box27768_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram53_run96 0 0 0 5 (128772778220952) false).map Grid.toRows)
private def box27768_9_gram53_left : Option (Grid 12) := box27768_9_gram53_leftRows.map Grid.ofRows
private theorem box27768_9_gram53_left_eq : splitChild? row27768Orientation.signs box27768_9_gram53_run96 0 0 0 5 (128772778220952) false = box27768_9_gram53_left := by decide +kernel

private def box27768_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram53_run96 0 0 0 5 (128772778220952) true).map Grid.toRows)
private def box27768_9_gram53_right : Option (Grid 12) := box27768_9_gram53_rightRows.map Grid.ofRows
private theorem box27768_9_gram53_right_eq : splitChild? row27768Orientation.signs box27768_9_gram53_run96 0 0 0 5 (128772778220952) true = box27768_9_gram53_right := by decide +kernel

private def box27768_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram53_left.bind (run row27768Orientation.signs 19 0x92b8b29898b692b682b6b285b564965485939853925385a2647282a1a2714251864053105210))).map Grid.toRows)
private def box27768_9_gram54_run0 : Option (Grid 12) := box27768_9_gram54_run0Rows.map Grid.ofRows
private theorem box27768_9_gram54_run0_eq : (box27768_9_gram53_left.bind (run row27768Orientation.signs 19 0x92b8b29898b692b682b6b285b564965485939853925385a2647282a1a2714251864053105210)) = box27768_9_gram54_run0 := by decide +kernel

private theorem box27768_9_gram54_run : box27768_9_gram53_left.bind (run row27768Orientation.signs 19 0x92b8b29898b692b682b6b285b564965485939853925385a2647282a1a2714251864053105210) = box27768_9_gram54_run0 :=
  box27768_9_gram54_run0_eq

def box27768_9_gram54 : Tree 12 := .close 19 0x92b8b29898b692b682b6b285b564965485939853925385a2647282a1a2714251864053105210
private theorem box27768_9_gram54_checked : box27768_9_gram54.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram53_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram54_run (by decide +kernel)

private def box27768_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram53_right.bind (run row27768Orientation.signs 31 0xb28686b4847287a182a1a27184b0b4908640b09882b671549853905385a281a2a18284726072b062605287a182a1a2714051802184909840864095405310))).map Grid.toRows)
private def box27768_9_gram55_run0 : Option (Grid 12) := box27768_9_gram55_run0Rows.map Grid.ofRows
private theorem box27768_9_gram55_run0_eq : (box27768_9_gram53_right.bind (run row27768Orientation.signs 31 0xb28686b4847287a182a1a27184b0b4908640b09882b671549853905385a281a2a18284726072b062605287a182a1a2714051802184909840864095405310)) = box27768_9_gram55_run0 := by decide +kernel

private theorem box27768_9_gram55_run : box27768_9_gram53_right.bind (run row27768Orientation.signs 31 0xb28686b4847287a182a1a27184b0b4908640b09882b671549853905385a281a2a18284726072b062605287a182a1a2714051802184909840864095405310) = box27768_9_gram55_run0 :=
  box27768_9_gram55_run0_eq

def box27768_9_gram55 : Tree 12 := .close 31 0xb28686b4847287a182a1a27184b0b4908640b09882b671549853905385a281a2a18284726072b062605287a182a1a2714051802184909840864095405310
private theorem box27768_9_gram55_checked : box27768_9_gram55.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram53_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram55_run (by decide +kernel)

def box27768_9_gram53 : Tree 12 := .split 109 0x96b875a882b6b285708485a281a2a1828472607287a1a27187218021864082b6708481a2a1828472607287a18721802184909840864082b6708481a28472607287a18721802184909840864082b6708481a28472607287a18721864082b6708481a28472607287a1872184909840864082b6708484726072813287a18721802184909840864082b6708484728132872184909840864082b684a5b28585a2864082b684a5b28585a282b6b5938490a4808640b3a8a02180218490b2648593647260529832843282a1a081a27142517521a3218021925052103210 0 5 (128772778220952) box27768_9_gram54 box27768_9_gram55
private theorem box27768_9_gram53_checked : box27768_9_gram53.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram52_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram53_run box27768_9_gram53_left_eq box27768_9_gram53_right_eq box27768_9_gram54_checked box27768_9_gram55_checked

private def box27768_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram52_right.bind (run row27768Orientation.signs 5 0x63727642732182103210))).map Grid.toRows)
private def box27768_9_gram56_run0 : Option (Grid 12) := box27768_9_gram56_run0Rows.map Grid.ofRows
private theorem box27768_9_gram56_run0_eq : (box27768_9_gram52_right.bind (run row27768Orientation.signs 5 0x63727642732182103210)) = box27768_9_gram56_run0 := by decide +kernel

private theorem box27768_9_gram56_run : box27768_9_gram52_right.bind (run row27768Orientation.signs 5 0x63727642732182103210) = box27768_9_gram56_run0 :=
  box27768_9_gram56_run0_eq

private def box27768_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram56_run0 0 0 0 5 (128772778220952) false).map Grid.toRows)
private def box27768_9_gram56_left : Option (Grid 12) := box27768_9_gram56_leftRows.map Grid.ofRows
private theorem box27768_9_gram56_left_eq : splitChild? row27768Orientation.signs box27768_9_gram56_run0 0 0 0 5 (128772778220952) false = box27768_9_gram56_left := by decide +kernel

private def box27768_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram56_run0 0 0 0 5 (128772778220952) true).map Grid.toRows)
private def box27768_9_gram56_right : Option (Grid 12) := box27768_9_gram56_rightRows.map Grid.ofRows
private theorem box27768_9_gram56_right_eq : splitChild? row27768Orientation.signs box27768_9_gram56_run0 0 0 0 5 (128772778220952) true = box27768_9_gram56_right := by decide +kernel

private def box27768_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram56_left.bind (run row27768Orientation.signs 7 0x9150b26490534251405153105210))).map Grid.toRows)
private def box27768_9_gram57_run0 : Option (Grid 12) := box27768_9_gram57_run0Rows.map Grid.ofRows
private theorem box27768_9_gram57_run0_eq : (box27768_9_gram56_left.bind (run row27768Orientation.signs 7 0x9150b26490534251405153105210)) = box27768_9_gram57_run0 := by decide +kernel

private theorem box27768_9_gram57_run : box27768_9_gram56_left.bind (run row27768Orientation.signs 7 0x9150b26490534251405153105210) = box27768_9_gram57_run0 :=
  box27768_9_gram57_run0_eq

private def box27768_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram57_run0 0 0 1 2 (47698230133957) false).map Grid.toRows)
private def box27768_9_gram57_left : Option (Grid 12) := box27768_9_gram57_leftRows.map Grid.ofRows
private theorem box27768_9_gram57_left_eq : splitChild? row27768Orientation.signs box27768_9_gram57_run0 0 0 1 2 (47698230133957) false = box27768_9_gram57_left := by decide +kernel

private def box27768_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram57_run0 0 0 1 2 (47698230133957) true).map Grid.toRows)
private def box27768_9_gram57_right : Option (Grid 12) := box27768_9_gram57_rightRows.map Grid.ofRows
private theorem box27768_9_gram57_right_eq : splitChild? row27768Orientation.signs box27768_9_gram57_run0 0 0 1 2 (47698230133957) true = box27768_9_gram57_right := by decide +kernel

private def box27768_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram57_left.bind (run row27768Orientation.signs 32 0x81b7b187b194b764715481a2b182b472b16287a182a1b781b281a271872176217521b49082b6b17686a5b2857154b5938593b193b783b083b792b492b362b06297429832753287a182a1b281a271a62176217521732163218021b3a897547154925364726072b16263526152605270427532703282a1a2714251a3217321821052103210))).map Grid.toRows)
private def box27768_9_gram58_run0 : Option (Grid 12) := box27768_9_gram58_run0Rows.map Grid.ofRows
private theorem box27768_9_gram58_run0_eq : (box27768_9_gram57_left.bind (run row27768Orientation.signs 32 0x81b7b187b194b764715481a2b182b472b16287a182a1b781b281a271872176217521b49082b6b17686a5b2857154b5938593b193b783b083b792b492b362b06297429832753287a182a1b281a271a62176217521732163218021b3a897547154925364726072b16263526152605270427532703282a1a2714251a3217321821052103210)) = box27768_9_gram58_run0 := by decide +kernel

private def box27768_9_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram58_run0.bind (run row27768Orientation.signs 32 0x81b7b187b194b764715481a2b182b472b16287a182a1b781b281a271872176217521b49082b6b17686a5b2857154b5938593b193b783b083b792b492b362b06297429832))).map Grid.toRows)
private def box27768_9_gram58_run32 : Option (Grid 12) := box27768_9_gram58_run32Rows.map Grid.ofRows
private theorem box27768_9_gram58_run32_eq : (box27768_9_gram58_run0.bind (run row27768Orientation.signs 32 0x81b7b187b194b764715481a2b182b472b16287a182a1b781b281a271872176217521b49082b6b17686a5b2857154b5938593b193b783b083b792b492b362b06297429832)) = box27768_9_gram58_run32 := by decide +kernel

private def box27768_9_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram58_run32.bind (run row27768Orientation.signs 2 0x81b7b187))).map Grid.toRows)
private def box27768_9_gram58_run64 : Option (Grid 12) := box27768_9_gram58_run64Rows.map Grid.ofRows
private theorem box27768_9_gram58_run64_eq : (box27768_9_gram58_run32.bind (run row27768Orientation.signs 2 0x81b7b187)) = box27768_9_gram58_run64 := by decide +kernel

private theorem box27768_9_gram58_run : box27768_9_gram57_left.bind (run row27768Orientation.signs 66 0x81b7b187b194b764715481a2b182b472b16287a182a1b781b281a271872176217521b49082b6b17686a5b2857154b5938593b193b783b083b792b492b362b06297429832753287a182a1b281a271a62176217521732163218021b3a897547154925364726072b16263526152605270427532703282a1a2714251a3217321821052103210) = box27768_9_gram58_run64 :=
  run_from_eq row27768Orientation.signs 32 34 0x81b7b187b194b764715481a2b182b472b16287a182a1b781b281a271872176217521b49082b6b17686a5b2857154b5938593b193b783b083b792b492b362b06297429832753287a182a1b281a271a62176217521732163218021b3a897547154925364726072b16263526152605270427532703282a1a2714251a3217321821052103210 box27768_9_gram58_run0_eq (run_from_eq row27768Orientation.signs 32 2 0x81b7b187b194b764715481a2b182b472b16287a182a1b781b281a271872176217521b49082b6b17686a5b2857154b5938593b193b783b083b792b492b362b06297429832 box27768_9_gram58_run32_eq (box27768_9_gram58_run64_eq))

def box27768_9_gram58 : Tree 12 := .close 66 0x81b7b187b194b764715481a2b182b472b16287a182a1b781b281a271872176217521b49082b6b17686a5b2857154b5938593b193b783b083b792b492b362b06297429832753287a182a1b281a271a62176217521732163218021b3a897547154925364726072b16263526152605270427532703282a1a2714251a3217321821052103210
private theorem box27768_9_gram58_checked : box27768_9_gram58.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram58_run (by decide +kernel)

private def box27768_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram57_right.bind (run row27768Orientation.signs 17 0x86b996b898b6983282a18671a2717621965071546152605275327321925052103210))).map Grid.toRows)
private def box27768_9_gram59_run0 : Option (Grid 12) := box27768_9_gram59_run0Rows.map Grid.ofRows
private theorem box27768_9_gram59_run0_eq : (box27768_9_gram57_right.bind (run row27768Orientation.signs 17 0x86b996b898b6983282a18671a2717621965071546152605275327321925052103210)) = box27768_9_gram59_run0 := by decide +kernel

private theorem box27768_9_gram59_run : box27768_9_gram57_right.bind (run row27768Orientation.signs 17 0x86b996b898b6983282a18671a2717621965071546152605275327321925052103210) = box27768_9_gram59_run0 :=
  box27768_9_gram59_run0_eq

def box27768_9_gram59 : Tree 12 := .close 17 0x86b996b898b6983282a18671a2717621965071546152605275327321925052103210
private theorem box27768_9_gram59_checked : box27768_9_gram59.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram59_run (by decide +kernel)

def box27768_9_gram57 : Tree 12 := .split 7 0x9150b26490534251405153105210 1 2 (47698230133957) box27768_9_gram58 box27768_9_gram59
private theorem box27768_9_gram57_checked : box27768_9_gram57.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram57_run box27768_9_gram57_left_eq box27768_9_gram57_right_eq box27768_9_gram58_checked box27768_9_gram59_checked

private def box27768_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram56_right.bind (run row27768Orientation.signs 11 0x91549540905396409540905391436052405153105210))).map Grid.toRows)
private def box27768_9_gram60_run0 : Option (Grid 12) := box27768_9_gram60_run0Rows.map Grid.ofRows
private theorem box27768_9_gram60_run0_eq : (box27768_9_gram56_right.bind (run row27768Orientation.signs 11 0x91549540905396409540905391436052405153105210)) = box27768_9_gram60_run0 := by decide +kernel

private theorem box27768_9_gram60_run : box27768_9_gram56_right.bind (run row27768Orientation.signs 11 0x91549540905396409540905391436052405153105210) = box27768_9_gram60_run0 :=
  box27768_9_gram60_run0_eq

private def box27768_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram60_run0 0 0 1 2 (47698230133957) false).map Grid.toRows)
private def box27768_9_gram60_left : Option (Grid 12) := box27768_9_gram60_leftRows.map Grid.ofRows
private theorem box27768_9_gram60_left_eq : splitChild? row27768Orientation.signs box27768_9_gram60_run0 0 0 1 2 (47698230133957) false = box27768_9_gram60_left := by decide +kernel

private def box27768_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram60_run0 0 0 1 2 (47698230133957) true).map Grid.toRows)
private def box27768_9_gram60_right : Option (Grid 12) := box27768_9_gram60_rightRows.map Grid.ofRows
private theorem box27768_9_gram60_right_eq : splitChild? row27768Orientation.signs box27768_9_gram60_run0 0 0 1 2 (47698230133957) true = box27768_9_gram60_right := by decide +kernel

private def box27768_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram60_left.bind (run row27768Orientation.signs 14 0x86b996b898b698328621965096406152605282a1a271923152103210))).map Grid.toRows)
private def box27768_9_gram61_run0 : Option (Grid 12) := box27768_9_gram61_run0Rows.map Grid.ofRows
private theorem box27768_9_gram61_run0_eq : (box27768_9_gram60_left.bind (run row27768Orientation.signs 14 0x86b996b898b698328621965096406152605282a1a271923152103210)) = box27768_9_gram61_run0 := by decide +kernel

private theorem box27768_9_gram61_run : box27768_9_gram60_left.bind (run row27768Orientation.signs 14 0x86b996b898b698328621965096406152605282a1a271923152103210) = box27768_9_gram61_run0 :=
  box27768_9_gram61_run0_eq

def box27768_9_gram61 : Tree 12 := .close 14 0x86b996b898b698328621965096406152605282a1a271923152103210
private theorem box27768_9_gram61_checked : box27768_9_gram61.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram61_run (by decide +kernel)

private def box27768_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram60_right.bind (run row27768Orientation.signs 24 0x8162813282a1a271826186b996b898b686a571548593a6539652635261529832753282a1a2719231a321732152103210))).map Grid.toRows)
private def box27768_9_gram62_run0 : Option (Grid 12) := box27768_9_gram62_run0Rows.map Grid.ofRows
private theorem box27768_9_gram62_run0_eq : (box27768_9_gram60_right.bind (run row27768Orientation.signs 24 0x8162813282a1a271826186b996b898b686a571548593a6539652635261529832753282a1a2719231a321732152103210)) = box27768_9_gram62_run0 := by decide +kernel

private theorem box27768_9_gram62_run : box27768_9_gram60_right.bind (run row27768Orientation.signs 24 0x8162813282a1a271826186b996b898b686a571548593a6539652635261529832753282a1a2719231a321732152103210) = box27768_9_gram62_run0 :=
  box27768_9_gram62_run0_eq

def box27768_9_gram62 : Tree 12 := .close 24 0x8162813282a1a271826186b996b898b686a571548593a6539652635261529832753282a1a2719231a321732152103210
private theorem box27768_9_gram62_checked : box27768_9_gram62.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram62_run (by decide +kernel)

def box27768_9_gram60 : Tree 12 := .split 11 0x91549540905396409540905391436052405153105210 1 2 (47698230133957) box27768_9_gram61 box27768_9_gram62
private theorem box27768_9_gram60_checked : box27768_9_gram60.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram56_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram60_run box27768_9_gram60_left_eq box27768_9_gram60_right_eq box27768_9_gram61_checked box27768_9_gram62_checked

def box27768_9_gram56 : Tree 12 := .split 5 0x63727642732182103210 0 5 (128772778220952) box27768_9_gram57 box27768_9_gram60
private theorem box27768_9_gram56_checked : box27768_9_gram56.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram56_run box27768_9_gram56_left_eq box27768_9_gram56_right_eq box27768_9_gram57_checked box27768_9_gram60_checked

def box27768_9_gram52 : Tree 12 := .split 16 0x90534390954090539540a0839253905373a240518431a3214350325053105210 1 2 (39571289043276) box27768_9_gram53 box27768_9_gram56
private theorem box27768_9_gram52_checked : box27768_9_gram52.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram52_run box27768_9_gram52_left_eq box27768_9_gram52_right_eq box27768_9_gram53_checked box27768_9_gram56_checked

private def box27768_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram51_right.bind (run row27768Orientation.signs 32 0x9054409390534351905153415390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431050949053534140314390954090434390431090534051435095405310))).map Grid.toRows)
private def box27768_9_gram63_run0 : Option (Grid 12) := box27768_9_gram63_run0Rows.map Grid.ofRows
private theorem box27768_9_gram63_run0_eq : (box27768_9_gram51_right.bind (run row27768Orientation.signs 32 0x9054409390534351905153415390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431050949053534140314390954090434390431090534051435095405310)) = box27768_9_gram63_run0 := by decide +kernel

private def box27768_9_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram63_run0.bind (run row27768Orientation.signs 32 0x90544093905343519051534153904390954043105094905340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031))).map Grid.toRows)
private def box27768_9_gram63_run32 : Option (Grid 12) := box27768_9_gram63_run32Rows.map Grid.ofRows
private theorem box27768_9_gram63_run32_eq : (box27768_9_gram63_run0.bind (run row27768Orientation.signs 32 0x90544093905343519051534153904390954043105094905340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031)) = box27768_9_gram63_run32 := by decide +kernel

private def box27768_9_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram63_run32.bind (run row27768Orientation.signs 24 0x905440939053435190515341539043909540431050949053405153414031439095405310431050949053405153414031))).map Grid.toRows)
private def box27768_9_gram63_run64 : Option (Grid 12) := box27768_9_gram63_run64Rows.map Grid.ofRows
private theorem box27768_9_gram63_run64_eq : (box27768_9_gram63_run32.bind (run row27768Orientation.signs 24 0x905440939053435190515341539043909540431050949053405153414031439095405310431050949053405153414031)) = box27768_9_gram63_run64 := by decide +kernel

private theorem box27768_9_gram63_run : box27768_9_gram51_right.bind (run row27768Orientation.signs 88 0x9054409390534351905153415390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431050949053534140314390954090434390431090534051435095405310) = box27768_9_gram63_run64 :=
  run_from_eq row27768Orientation.signs 32 56 0x9054409390534351905153415390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431050949053534140314390954090434390431090534051435095405310 box27768_9_gram63_run0_eq (run_from_eq row27768Orientation.signs 32 24 0x90544093905343519051534153904390954043105094905340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031 box27768_9_gram63_run32_eq (box27768_9_gram63_run64_eq))

def box27768_9_gram63 : Tree 12 := .close 88 0x9054409390534351905153415390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431050949053534140314390954090434390431090534051435095405310
private theorem box27768_9_gram63_checked : box27768_9_gram63.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram63_run (by decide +kernel)

def box27768_9_gram51 : Tree 12 := .split 3 0x82a182a7a271 0 5 (140016987361936) box27768_9_gram52 box27768_9_gram63
private theorem box27768_9_gram51_checked : box27768_9_gram51.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram51_run box27768_9_gram51_left_eq box27768_9_gram51_right_eq box27768_9_gram52_checked box27768_9_gram63_checked

private def box27768_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram50_right.bind (run row27768Orientation.signs 8 0x73a1a32182a77642a271a25152103210))).map Grid.toRows)
private def box27768_9_gram64_run0 : Option (Grid 12) := box27768_9_gram64_run0Rows.map Grid.ofRows
private theorem box27768_9_gram64_run0_eq : (box27768_9_gram50_right.bind (run row27768Orientation.signs 8 0x73a1a32182a77642a271a25152103210)) = box27768_9_gram64_run0 := by decide +kernel

private theorem box27768_9_gram64_run : box27768_9_gram50_right.bind (run row27768Orientation.signs 8 0x73a1a32182a77642a271a25152103210) = box27768_9_gram64_run0 :=
  box27768_9_gram64_run0_eq

private def box27768_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram64_run0 0 0 0 5 (140016987361936) false).map Grid.toRows)
private def box27768_9_gram64_left : Option (Grid 12) := box27768_9_gram64_leftRows.map Grid.ofRows
private theorem box27768_9_gram64_left_eq : splitChild? row27768Orientation.signs box27768_9_gram64_run0 0 0 0 5 (140016987361936) false = box27768_9_gram64_left := by decide +kernel

private def box27768_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram64_run0 0 0 0 5 (140016987361936) true).map Grid.toRows)
private def box27768_9_gram64_right : Option (Grid 12) := box27768_9_gram64_rightRows.map Grid.ofRows
private theorem box27768_9_gram64_right_eq : splitChild? row27768Orientation.signs box27768_9_gram64_run0 0 0 0 5 (140016987361936) true = box27768_9_gram64_right := by decide +kernel

private def box27768_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram64_left.bind (run row27768Orientation.signs 11 0x90539540915490539540634063204051435091505310))).map Grid.toRows)
private def box27768_9_gram65_run0 : Option (Grid 12) := box27768_9_gram65_run0Rows.map Grid.ofRows
private theorem box27768_9_gram65_run0_eq : (box27768_9_gram64_left.bind (run row27768Orientation.signs 11 0x90539540915490539540634063204051435091505310)) = box27768_9_gram65_run0 := by decide +kernel

private theorem box27768_9_gram65_run : box27768_9_gram64_left.bind (run row27768Orientation.signs 11 0x90539540915490539540634063204051435091505310) = box27768_9_gram65_run0 :=
  box27768_9_gram65_run0_eq

private def box27768_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram65_run0 0 0 1 2 (72079053406000) false).map Grid.toRows)
private def box27768_9_gram65_left : Option (Grid 12) := box27768_9_gram65_leftRows.map Grid.ofRows
private theorem box27768_9_gram65_left_eq : splitChild? row27768Orientation.signs box27768_9_gram65_run0 0 0 1 2 (72079053406000) false = box27768_9_gram65_left := by decide +kernel

private def box27768_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram65_run0 0 0 1 2 (72079053406000) true).map Grid.toRows)
private def box27768_9_gram65_right : Option (Grid 12) := box27768_9_gram65_rightRows.map Grid.ofRows
private theorem box27768_9_gram65_right_eq : splitChild? row27768Orientation.signs box27768_9_gram65_run0 0 0 1 2 (72079053406000) true = box27768_9_gram65_right := by decide +kernel

private def box27768_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram65_left.bind (run row27768Orientation.signs 9 0xb3a8a321b264615282a1a271521042103210))).map Grid.toRows)
private def box27768_9_gram66_run0 : Option (Grid 12) := box27768_9_gram66_run0Rows.map Grid.ofRows
private theorem box27768_9_gram66_run0_eq : (box27768_9_gram65_left.bind (run row27768Orientation.signs 9 0xb3a8a321b264615282a1a271521042103210)) = box27768_9_gram66_run0 := by decide +kernel

private theorem box27768_9_gram66_run : box27768_9_gram65_left.bind (run row27768Orientation.signs 9 0xb3a8a321b264615282a1a271521042103210) = box27768_9_gram66_run0 :=
  box27768_9_gram66_run0_eq

private def box27768_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram66_run0 0 0 0 5 (128772778220952) false).map Grid.toRows)
private def box27768_9_gram66_left : Option (Grid 12) := box27768_9_gram66_leftRows.map Grid.ofRows
private theorem box27768_9_gram66_left_eq : splitChild? row27768Orientation.signs box27768_9_gram66_run0 0 0 0 5 (128772778220952) false = box27768_9_gram66_left := by decide +kernel

private def box27768_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram66_run0 0 0 0 5 (128772778220952) true).map Grid.toRows)
private def box27768_9_gram66_right : Option (Grid 12) := box27768_9_gram66_rightRows.map Grid.ofRows
private theorem box27768_9_gram66_right_eq : splitChild? row27768Orientation.signs box27768_9_gram66_run0 0 0 0 5 (128772778220952) true = box27768_9_gram66_right := by decide +kernel

private def box27768_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram66_left.bind (run row27768Orientation.signs 32 0x52b6b286b265b593b283b362863282a1b281826186b963b996b8b39898b6b1938193862186b996b8b39898b682b69832923186219650964086b998b682b69154905398328671923176219650915096409540b264905363526152605242514051954053105210))).map Grid.toRows)
private def box27768_9_gram67_run0 : Option (Grid 12) := box27768_9_gram67_run0Rows.map Grid.ofRows
private theorem box27768_9_gram67_run0_eq : (box27768_9_gram66_left.bind (run row27768Orientation.signs 32 0x52b6b286b265b593b283b362863282a1b281826186b963b996b8b39898b6b1938193862186b996b8b39898b682b69832923186219650964086b998b682b69154905398328671923176219650915096409540b264905363526152605242514051954053105210)) = box27768_9_gram67_run0 := by decide +kernel

private def box27768_9_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram67_run0.bind (run row27768Orientation.signs 19 0x52b6b286b265b593b283b362863282a1b281826186b963b996b8b39898b6b1938193862186b9))).map Grid.toRows)
private def box27768_9_gram67_run32 : Option (Grid 12) := box27768_9_gram67_run32Rows.map Grid.ofRows
private theorem box27768_9_gram67_run32_eq : (box27768_9_gram67_run0.bind (run row27768Orientation.signs 19 0x52b6b286b265b593b283b362863282a1b281826186b963b996b8b39898b6b1938193862186b9)) = box27768_9_gram67_run32 := by decide +kernel

private theorem box27768_9_gram67_run : box27768_9_gram66_left.bind (run row27768Orientation.signs 51 0x52b6b286b265b593b283b362863282a1b281826186b963b996b8b39898b6b1938193862186b996b8b39898b682b69832923186219650964086b998b682b69154905398328671923176219650915096409540b264905363526152605242514051954053105210) = box27768_9_gram67_run32 :=
  run_from_eq row27768Orientation.signs 32 19 0x52b6b286b265b593b283b362863282a1b281826186b963b996b8b39898b6b1938193862186b996b8b39898b682b69832923186219650964086b998b682b69154905398328671923176219650915096409540b264905363526152605242514051954053105210 box27768_9_gram67_run0_eq (box27768_9_gram67_run32_eq)

def box27768_9_gram67 : Tree 12 := .close 51 0x52b6b286b265b593b283b362863282a1b281826186b963b996b8b39898b6b1938193862186b996b8b39898b682b69832923186219650964086b998b682b69154905398328671923176219650915096409540b264905363526152605242514051954053105210
private theorem box27768_9_gram67_checked : box27768_9_gram67.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram67_run (by decide +kernel)

private def box27768_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram66_right.bind (run row27768Orientation.signs 22 0x216561828132826186b996b898b682b698328671923176219650915096409053615260526021954053105210))).map Grid.toRows)
private def box27768_9_gram68_run0 : Option (Grid 12) := box27768_9_gram68_run0Rows.map Grid.ofRows
private theorem box27768_9_gram68_run0_eq : (box27768_9_gram66_right.bind (run row27768Orientation.signs 22 0x216561828132826186b996b898b682b698328671923176219650915096409053615260526021954053105210)) = box27768_9_gram68_run0 := by decide +kernel

private theorem box27768_9_gram68_run : box27768_9_gram66_right.bind (run row27768Orientation.signs 22 0x216561828132826186b996b898b682b698328671923176219650915096409053615260526021954053105210) = box27768_9_gram68_run0 :=
  box27768_9_gram68_run0_eq

def box27768_9_gram68 : Tree 12 := .close 22 0x216561828132826186b996b898b682b698328671923176219650915096409053615260526021954053105210
private theorem box27768_9_gram68_checked : box27768_9_gram68.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram68_run (by decide +kernel)

def box27768_9_gram66 : Tree 12 := .split 9 0xb3a8a321b264615282a1a271521042103210 0 5 (128772778220952) box27768_9_gram67 box27768_9_gram68
private theorem box27768_9_gram66_checked : box27768_9_gram66.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram65_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram66_run box27768_9_gram66_left_eq box27768_9_gram66_right_eq box27768_9_gram67_checked box27768_9_gram68_checked

private def box27768_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram65_right.bind (run row27768Orientation.signs 17 0x827387a175a173217154753275a17321602171546152753252a19231732152103210))).map Grid.toRows)
private def box27768_9_gram69_run0 : Option (Grid 12) := box27768_9_gram69_run0Rows.map Grid.ofRows
private theorem box27768_9_gram69_run0_eq : (box27768_9_gram65_right.bind (run row27768Orientation.signs 17 0x827387a175a173217154753275a17321602171546152753252a19231732152103210)) = box27768_9_gram69_run0 := by decide +kernel

private theorem box27768_9_gram69_run : box27768_9_gram65_right.bind (run row27768Orientation.signs 17 0x827387a175a173217154753275a17321602171546152753252a19231732152103210) = box27768_9_gram69_run0 :=
  box27768_9_gram69_run0_eq

private def box27768_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram69_run0 0 0 0 5 (128772778220952) false).map Grid.toRows)
private def box27768_9_gram69_left : Option (Grid 12) := box27768_9_gram69_leftRows.map Grid.ofRows
private theorem box27768_9_gram69_left_eq : splitChild? row27768Orientation.signs box27768_9_gram69_run0 0 0 0 5 (128772778220952) false = box27768_9_gram69_left := by decide +kernel

private def box27768_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram69_run0 0 0 0 5 (128772778220952) true).map Grid.toRows)
private def box27768_9_gram69_right : Option (Grid 12) := box27768_9_gram69_rightRows.map Grid.ofRows
private theorem box27768_9_gram69_right_eq : splitChild? row27768Orientation.signs box27768_9_gram69_run0 0 0 0 5 (128772778220952) true = box27768_9_gram69_right := by decide +kernel

private def box27768_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram69_left.bind (run row27768Orientation.signs 32 0x816281328261615086b996b898b66053983286717621965086b963b996b8b39898b6715482739053753287a175a18671827176217321602196509640954071549053635261526052983275324051954053105210))).map Grid.toRows)
private def box27768_9_gram70_run0 : Option (Grid 12) := box27768_9_gram70_run0Rows.map Grid.ofRows
private theorem box27768_9_gram70_run0_eq : (box27768_9_gram69_left.bind (run row27768Orientation.signs 32 0x816281328261615086b996b898b66053983286717621965086b963b996b8b39898b6715482739053753287a175a18671827176217321602196509640954071549053635261526052983275324051954053105210)) = box27768_9_gram70_run0 := by decide +kernel

private def box27768_9_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram70_run0.bind (run row27768Orientation.signs 10 0x816281328261615086b996b898b6605398328671))).map Grid.toRows)
private def box27768_9_gram70_run32 : Option (Grid 12) := box27768_9_gram70_run32Rows.map Grid.ofRows
private theorem box27768_9_gram70_run32_eq : (box27768_9_gram70_run0.bind (run row27768Orientation.signs 10 0x816281328261615086b996b898b6605398328671)) = box27768_9_gram70_run32 := by decide +kernel

private theorem box27768_9_gram70_run : box27768_9_gram69_left.bind (run row27768Orientation.signs 42 0x816281328261615086b996b898b66053983286717621965086b963b996b8b39898b6715482739053753287a175a18671827176217321602196509640954071549053635261526052983275324051954053105210) = box27768_9_gram70_run32 :=
  run_from_eq row27768Orientation.signs 32 10 0x816281328261615086b996b898b66053983286717621965086b963b996b8b39898b6715482739053753287a175a18671827176217321602196509640954071549053635261526052983275324051954053105210 box27768_9_gram70_run0_eq (box27768_9_gram70_run32_eq)

def box27768_9_gram70 : Tree 12 := .close 42 0x816281328261615086b996b898b66053983286717621965086b963b996b8b39898b6715482739053753287a175a18671827176217321602196509640954071549053635261526052983275324051954053105210
private theorem box27768_9_gram70_checked : box27768_9_gram70.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram69_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram70_run (by decide +kernel)

private def box27768_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram69_right.bind (run row27768Orientation.signs 19 0x63b996b8b39898b6867176219640715490536352615260529832753282a1a251405153105210))).map Grid.toRows)
private def box27768_9_gram71_run0 : Option (Grid 12) := box27768_9_gram71_run0Rows.map Grid.ofRows
private theorem box27768_9_gram71_run0_eq : (box27768_9_gram69_right.bind (run row27768Orientation.signs 19 0x63b996b8b39898b6867176219640715490536352615260529832753282a1a251405153105210)) = box27768_9_gram71_run0 := by decide +kernel

private theorem box27768_9_gram71_run : box27768_9_gram69_right.bind (run row27768Orientation.signs 19 0x63b996b8b39898b6867176219640715490536352615260529832753282a1a251405153105210) = box27768_9_gram71_run0 :=
  box27768_9_gram71_run0_eq

def box27768_9_gram71 : Tree 12 := .close 19 0x63b996b8b39898b6867176219640715490536352615260529832753282a1a251405153105210
private theorem box27768_9_gram71_checked : box27768_9_gram71.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram69_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram71_run (by decide +kernel)

def box27768_9_gram69 : Tree 12 := .split 17 0x827387a175a173217154753275a17321602171546152753252a19231732152103210 0 5 (128772778220952) box27768_9_gram70 box27768_9_gram71
private theorem box27768_9_gram69_checked : box27768_9_gram69.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram65_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram69_run box27768_9_gram69_left_eq box27768_9_gram69_right_eq box27768_9_gram70_checked box27768_9_gram71_checked

def box27768_9_gram65 : Tree 12 := .split 11 0x90539540915490539540634063204051435091505310 1 2 (72079053406000) box27768_9_gram66 box27768_9_gram69
private theorem box27768_9_gram65_checked : box27768_9_gram65.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram64_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram65_run box27768_9_gram65_left_eq box27768_9_gram65_right_eq box27768_9_gram66_checked box27768_9_gram69_checked

private def box27768_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram64_right.bind (run row27768Orientation.signs 32 0x86b996b898b698a0965096408640a09550946084a95490538043605253418431403184a0439095404310a095509490438043a952403184a043909540431084a5a095a475509480a39053a95275328571534192314031a02143909540a3547354a05491439043a042534143904310a475a95390537532a032a251425140514350954053105210))).map Grid.toRows)
private def box27768_9_gram72_run0 : Option (Grid 12) := box27768_9_gram72_run0Rows.map Grid.ofRows
private theorem box27768_9_gram72_run0_eq : (box27768_9_gram64_right.bind (run row27768Orientation.signs 32 0x86b996b898b698a0965096408640a09550946084a95490538043605253418431403184a0439095404310a095509490438043a952403184a043909540431084a5a095a475509480a39053a95275328571534192314031a02143909540a3547354a05491439043a042534143904310a475a95390537532a032a251425140514350954053105210)) = box27768_9_gram72_run0 := by decide +kernel

private def box27768_9_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram72_run0.bind (run row27768Orientation.signs 32 0x86b996b898b698a0965096408640a09550946084a95490538043605253418431403184a0439095404310a095509490438043a952403184a043909540431084a5a095a4755094))).map Grid.toRows)
private def box27768_9_gram72_run32 : Option (Grid 12) := box27768_9_gram72_run32Rows.map Grid.ofRows
private theorem box27768_9_gram72_run32_eq : (box27768_9_gram72_run0.bind (run row27768Orientation.signs 32 0x86b996b898b698a0965096408640a09550946084a95490538043605253418431403184a0439095404310a095509490438043a952403184a043909540431084a5a095a4755094)) = box27768_9_gram72_run32 := by decide +kernel

private def box27768_9_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram72_run32.bind (run row27768Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27768_9_gram72_run64 : Option (Grid 12) := box27768_9_gram72_run64Rows.map Grid.ofRows
private theorem box27768_9_gram72_run64_eq : (box27768_9_gram72_run32.bind (run row27768Orientation.signs 3 0x86b996b898b6)) = box27768_9_gram72_run64 := by decide +kernel

private theorem box27768_9_gram72_run : box27768_9_gram64_right.bind (run row27768Orientation.signs 67 0x86b996b898b698a0965096408640a09550946084a95490538043605253418431403184a0439095404310a095509490438043a952403184a043909540431084a5a095a475509480a39053a95275328571534192314031a02143909540a3547354a05491439043a042534143904310a475a95390537532a032a251425140514350954053105210) = box27768_9_gram72_run64 :=
  run_from_eq row27768Orientation.signs 32 35 0x86b996b898b698a0965096408640a09550946084a95490538043605253418431403184a0439095404310a095509490438043a952403184a043909540431084a5a095a475509480a39053a95275328571534192314031a02143909540a3547354a05491439043a042534143904310a475a95390537532a032a251425140514350954053105210 box27768_9_gram72_run0_eq (run_from_eq row27768Orientation.signs 32 3 0x86b996b898b698a0965096408640a09550946084a95490538043605253418431403184a0439095404310a095509490438043a952403184a043909540431084a5a095a4755094 box27768_9_gram72_run32_eq (box27768_9_gram72_run64_eq))

def box27768_9_gram72 : Tree 12 := .close 67 0x86b996b898b698a0965096408640a09550946084a95490538043605253418431403184a0439095404310a095509490438043a952403184a043909540431084a5a095a475509480a39053a95275328571534192314031a02143909540a3547354a05491439043a042534143904310a475a95390537532a032a251425140514350954053105210
private theorem box27768_9_gram72_checked : box27768_9_gram72.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram64_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram72_run (by decide +kernel)

def box27768_9_gram64 : Tree 12 := .split 8 0x73a1a32182a77642a271a25152103210 0 5 (140016987361936) box27768_9_gram65 box27768_9_gram72
private theorem box27768_9_gram64_checked : box27768_9_gram64.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram64_run box27768_9_gram64_left_eq box27768_9_gram64_right_eq box27768_9_gram65_checked box27768_9_gram72_checked

def box27768_9_gram50 : Tree 12 := .split 1 0x4051 1 2 (55825171224638) box27768_9_gram51 box27768_9_gram64
private theorem box27768_9_gram50_checked : box27768_9_gram50.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram50_run box27768_9_gram50_left_eq box27768_9_gram50_right_eq box27768_9_gram51_checked box27768_9_gram64_checked

private def box27768_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram49_right.bind (run row27768Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27768_9_gram73_run0 : Option (Grid 12) := box27768_9_gram73_run0Rows.map Grid.ofRows
private theorem box27768_9_gram73_run0_eq : (box27768_9_gram49_right.bind (run row27768Orientation.signs 2 0x43904051)) = box27768_9_gram73_run0 := by decide +kernel

private theorem box27768_9_gram73_run : box27768_9_gram49_right.bind (run row27768Orientation.signs 2 0x43904051) = box27768_9_gram73_run0 :=
  box27768_9_gram73_run0_eq

private def box27768_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram73_run0 0 0 1 2 (55825171224638) false).map Grid.toRows)
private def box27768_9_gram73_left : Option (Grid 12) := box27768_9_gram73_leftRows.map Grid.ofRows
private theorem box27768_9_gram73_left_eq : splitChild? row27768Orientation.signs box27768_9_gram73_run0 0 0 1 2 (55825171224638) false = box27768_9_gram73_left := by decide +kernel

private def box27768_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram73_run0 0 0 1 2 (55825171224638) true).map Grid.toRows)
private def box27768_9_gram73_right : Option (Grid 12) := box27768_9_gram73_rightRows.map Grid.ofRows
private theorem box27768_9_gram73_right_eq : splitChild? row27768Orientation.signs box27768_9_gram73_run0 0 0 1 2 (55825171224638) true = box27768_9_gram73_right := by decide +kernel

private theorem box27768_9_gram74_run : box27768_9_gram73_left.bind (run row27768Orientation.signs 0 0x0) = box27768_9_gram73_left :=
  run_from_zero row27768Orientation.signs 0 box27768_9_gram73_left

private def box27768_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram73_left 0 0 0 5 (184993823925872) false).map Grid.toRows)
private def box27768_9_gram74_left : Option (Grid 12) := box27768_9_gram74_leftRows.map Grid.ofRows
private theorem box27768_9_gram74_left_eq : splitChild? row27768Orientation.signs box27768_9_gram73_left 0 0 0 5 (184993823925872) false = box27768_9_gram74_left := by decide +kernel

private def box27768_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_9_gram73_left 0 0 0 5 (184993823925872) true).map Grid.toRows)
private def box27768_9_gram74_right : Option (Grid 12) := box27768_9_gram74_rightRows.map Grid.ofRows
private theorem box27768_9_gram74_right_eq : splitChild? row27768Orientation.signs box27768_9_gram73_left 0 0 0 5 (184993823925872) true = box27768_9_gram74_right := by decide +kernel

private def box27768_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram74_left.bind (run row27768Orientation.signs 3 0x304143505310))).map Grid.toRows)
private def box27768_9_gram75_run0 : Option (Grid 12) := box27768_9_gram75_run0Rows.map Grid.ofRows
private theorem box27768_9_gram75_run0_eq : (box27768_9_gram74_left.bind (run row27768Orientation.signs 3 0x304143505310)) = box27768_9_gram75_run0 := by decide +kernel

private theorem box27768_9_gram75_run : box27768_9_gram74_left.bind (run row27768Orientation.signs 3 0x304143505310) = box27768_9_gram75_run0 :=
  box27768_9_gram75_run0_eq

def box27768_9_gram75 : Tree 12 := .close 3 0x304143505310
private theorem box27768_9_gram75_checked : box27768_9_gram75.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram74_left = true :=
  Tree.checkToFrom_close_eq box27768_9_gram75_run (by decide +kernel)

private def box27768_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram74_right.bind (run row27768Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27768_9_gram76_run0 : Option (Grid 12) := box27768_9_gram76_run0Rows.map Grid.ofRows
private theorem box27768_9_gram76_run0_eq : (box27768_9_gram74_right.bind (run row27768Orientation.signs 3 0x543143505310)) = box27768_9_gram76_run0 := by decide +kernel

private theorem box27768_9_gram76_run : box27768_9_gram74_right.bind (run row27768Orientation.signs 3 0x543143505310) = box27768_9_gram76_run0 :=
  box27768_9_gram76_run0_eq

def box27768_9_gram76 : Tree 12 := .close 3 0x543143505310
private theorem box27768_9_gram76_checked : box27768_9_gram76.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram74_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram76_run (by decide +kernel)

def box27768_9_gram74 : Tree 12 := .split 0 0x0 0 5 (184993823925872) box27768_9_gram75 box27768_9_gram76
private theorem box27768_9_gram74_checked : box27768_9_gram74.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram73_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram74_run box27768_9_gram74_left_eq box27768_9_gram74_right_eq box27768_9_gram75_checked box27768_9_gram76_checked

private def box27768_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram73_right.bind (run row27768Orientation.signs 5 0x521021a552a150215210))).map Grid.toRows)
private def box27768_9_gram77_run0 : Option (Grid 12) := box27768_9_gram77_run0Rows.map Grid.ofRows
private theorem box27768_9_gram77_run0_eq : (box27768_9_gram73_right.bind (run row27768Orientation.signs 5 0x521021a552a150215210)) = box27768_9_gram77_run0 := by decide +kernel

private theorem box27768_9_gram77_run : box27768_9_gram73_right.bind (run row27768Orientation.signs 5 0x521021a552a150215210) = box27768_9_gram77_run0 :=
  box27768_9_gram77_run0_eq

def box27768_9_gram77 : Tree 12 := .close 5 0x521021a552a150215210
private theorem box27768_9_gram77_checked : box27768_9_gram77.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram73_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram77_run (by decide +kernel)

def box27768_9_gram73 : Tree 12 := .split 2 0x43904051 1 2 (55825171224638) box27768_9_gram74 box27768_9_gram77
private theorem box27768_9_gram73_checked : box27768_9_gram73.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram49_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram73_run box27768_9_gram73_left_eq box27768_9_gram73_right_eq box27768_9_gram74_checked box27768_9_gram77_checked

def box27768_9_gram49 : Tree 12 := .split 1 0x52a1 0 5 (162505405643904) box27768_9_gram50 box27768_9_gram73
private theorem box27768_9_gram49_checked : box27768_9_gram49.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram48_left = true :=
  Tree.checkToFrom_split_eq box27768_9_gram49_run box27768_9_gram49_left_eq box27768_9_gram49_right_eq box27768_9_gram50_checked box27768_9_gram73_checked

private def box27768_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram48_right.bind (run row27768Orientation.signs 32 0x816261528132613282a152a18261a251321086b996b863a898b66352a1526152983282a152a186718271a2519231a6217621a321964021305210321071a5a175914361526042753252a142514051732153214321502121305210321082a773a2764252a1a2514251502192302130632052103210))).map Grid.toRows)
private def box27768_9_gram78_run0 : Option (Grid 12) := box27768_9_gram78_run0Rows.map Grid.ofRows
private theorem box27768_9_gram78_run0_eq : (box27768_9_gram48_right.bind (run row27768Orientation.signs 32 0x816261528132613282a152a18261a251321086b996b863a898b66352a1526152983282a152a186718271a2519231a6217621a321964021305210321071a5a175914361526042753252a142514051732153214321502121305210321082a773a2764252a1a2514251502192302130632052103210)) = box27768_9_gram78_run0 := by decide +kernel

private def box27768_9_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_9_gram78_run0.bind (run row27768Orientation.signs 26 0x816261528132613282a152a18261a251321086b996b863a898b66352a1526152983282a152a186718271a2519231a6217621a321))).map Grid.toRows)
private def box27768_9_gram78_run32 : Option (Grid 12) := box27768_9_gram78_run32Rows.map Grid.ofRows
private theorem box27768_9_gram78_run32_eq : (box27768_9_gram78_run0.bind (run row27768Orientation.signs 26 0x816261528132613282a152a18261a251321086b996b863a898b66352a1526152983282a152a186718271a2519231a6217621a321)) = box27768_9_gram78_run32 := by decide +kernel

private theorem box27768_9_gram78_run : box27768_9_gram48_right.bind (run row27768Orientation.signs 58 0x816261528132613282a152a18261a251321086b996b863a898b66352a1526152983282a152a186718271a2519231a6217621a321964021305210321071a5a175914361526042753252a142514051732153214321502121305210321082a773a2764252a1a2514251502192302130632052103210) = box27768_9_gram78_run32 :=
  run_from_eq row27768Orientation.signs 32 26 0x816261528132613282a152a18261a251321086b996b863a898b66352a1526152983282a152a186718271a2519231a6217621a321964021305210321071a5a175914361526042753252a142514051732153214321502121305210321082a773a2764252a1a2514251502192302130632052103210 box27768_9_gram78_run0_eq (box27768_9_gram78_run32_eq)

def box27768_9_gram78 : Tree 12 := .close 58 0x816261528132613282a152a18261a251321086b996b863a898b66352a1526152983282a152a186718271a2519231a6217621a321964021305210321071a5a175914361526042753252a142514051732153214321502121305210321082a773a2764252a1a2514251502192302130632052103210
private theorem box27768_9_gram78_checked : box27768_9_gram78.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram48_right = true :=
  Tree.checkToFrom_close_eq box27768_9_gram78_run (by decide +kernel)

def box27768_9_gram48 : Tree 12 := .split 0 0x0 1 2 (88332935587362) box27768_9_gram49 box27768_9_gram78
theorem box27768_9_gram48_checked : box27768_9_gram48.checkToFrom row27768Orientation.signs (fun _ => false) box27768_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27768_9_gram48_run box27768_9_gram48_left_eq box27768_9_gram48_right_eq box27768_9_gram49_checked box27768_9_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
