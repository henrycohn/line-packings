module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

/-! # Gram checks for row 27679 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_4_gram132_run : box27679_4_gram70_right.bind (run row27679Orientation.signs 0 0x0) = box27679_4_gram70_right :=
  run_from_zero row27679Orientation.signs 0 box27679_4_gram70_right

private def box27679_4_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram70_right 0 0 3 4 (164722853329618) false).map Grid.toRows)
private def box27679_4_gram132_left : Option (Grid 12) := box27679_4_gram132_leftRows.map Grid.ofRows
private theorem box27679_4_gram132_left_eq : splitChild? row27679Orientation.signs box27679_4_gram70_right 0 0 3 4 (164722853329618) false = box27679_4_gram132_left := by decide +kernel

private def box27679_4_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram70_right 0 0 3 4 (164722853329618) true).map Grid.toRows)
private def box27679_4_gram132_right : Option (Grid 12) := box27679_4_gram132_rightRows.map Grid.ofRows
private theorem box27679_4_gram132_right_eq : splitChild? row27679Orientation.signs box27679_4_gram70_right 0 0 3 4 (164722853329618) true = box27679_4_gram132_right := by decide +kernel

private def box27679_4_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram132_left.bind (run row27679Orientation.signs 4 0xb184b19391434031))).map Grid.toRows)
private def box27679_4_gram133_run0 : Option (Grid 12) := box27679_4_gram133_run0Rows.map Grid.ofRows
private theorem box27679_4_gram133_run0_eq : (box27679_4_gram132_left.bind (run row27679Orientation.signs 4 0xb184b19391434031)) = box27679_4_gram133_run0 := by decide +kernel

private theorem box27679_4_gram133_run : box27679_4_gram132_left.bind (run row27679Orientation.signs 4 0xb184b19391434031) = box27679_4_gram133_run0 :=
  box27679_4_gram133_run0_eq

private def box27679_4_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram133_run0 0 0 1 7 (-38679895179290) false).map Grid.toRows)
private def box27679_4_gram133_left : Option (Grid 12) := box27679_4_gram133_leftRows.map Grid.ofRows
private theorem box27679_4_gram133_left_eq : splitChild? row27679Orientation.signs box27679_4_gram133_run0 0 0 1 7 (-38679895179290) false = box27679_4_gram133_left := by decide +kernel

private def box27679_4_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram133_run0 0 0 1 7 (-38679895179290) true).map Grid.toRows)
private def box27679_4_gram133_right : Option (Grid 12) := box27679_4_gram133_rightRows.map Grid.ofRows
private theorem box27679_4_gram133_right_eq : splitChild? row27679Orientation.signs box27679_4_gram133_run0 0 0 1 7 (-38679895179290) true = box27679_4_gram133_right := by decide +kernel

private theorem box27679_4_gram134_run : box27679_4_gram133_left.bind (run row27679Orientation.signs 0 0x0) = box27679_4_gram133_left :=
  run_from_zero row27679Orientation.signs 0 box27679_4_gram133_left

private def box27679_4_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram133_left 0 0 3 4 (144707677643145) false).map Grid.toRows)
private def box27679_4_gram134_left : Option (Grid 12) := box27679_4_gram134_leftRows.map Grid.ofRows
private theorem box27679_4_gram134_left_eq : splitChild? row27679Orientation.signs box27679_4_gram133_left 0 0 3 4 (144707677643145) false = box27679_4_gram134_left := by decide +kernel

private def box27679_4_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram133_left 0 0 3 4 (144707677643145) true).map Grid.toRows)
private def box27679_4_gram134_right : Option (Grid 12) := box27679_4_gram134_rightRows.map Grid.ofRows
private theorem box27679_4_gram134_right_eq : splitChild? row27679Orientation.signs box27679_4_gram133_left 0 0 3 4 (144707677643145) true = box27679_4_gram134_right := by decide +kernel

private def box27679_4_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram134_left.bind (run row27679Orientation.signs 5 0xa8b7b781b741b1939143))).map Grid.toRows)
private def box27679_4_gram135_run0 : Option (Grid 12) := box27679_4_gram135_run0Rows.map Grid.ofRows
private theorem box27679_4_gram135_run0_eq : (box27679_4_gram134_left.bind (run row27679Orientation.signs 5 0xa8b7b781b741b1939143)) = box27679_4_gram135_run0 := by decide +kernel

private theorem box27679_4_gram135_run : box27679_4_gram134_left.bind (run row27679Orientation.signs 5 0xa8b7b781b741b1939143) = box27679_4_gram135_run0 :=
  box27679_4_gram135_run0_eq

private def box27679_4_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram135_run0 0 0 1 7 (-49067372804980) false).map Grid.toRows)
private def box27679_4_gram135_left : Option (Grid 12) := box27679_4_gram135_leftRows.map Grid.ofRows
private theorem box27679_4_gram135_left_eq : splitChild? row27679Orientation.signs box27679_4_gram135_run0 0 0 1 7 (-49067372804980) false = box27679_4_gram135_left := by decide +kernel

private def box27679_4_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram135_run0 0 0 1 7 (-49067372804980) true).map Grid.toRows)
private def box27679_4_gram135_right : Option (Grid 12) := box27679_4_gram135_rightRows.map Grid.ofRows
private theorem box27679_4_gram135_right_eq : splitChild? row27679Orientation.signs box27679_4_gram135_run0 0 0 1 7 (-49067372804980) true = box27679_4_gram135_right := by decide +kernel

private def box27679_4_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram135_left.bind (run row27679Orientation.signs 3 0xa18754719741))).map Grid.toRows)
private def box27679_4_gram136_run0 : Option (Grid 12) := box27679_4_gram136_run0Rows.map Grid.ofRows
private theorem box27679_4_gram136_run0_eq : (box27679_4_gram135_left.bind (run row27679Orientation.signs 3 0xa18754719741)) = box27679_4_gram136_run0 := by decide +kernel

private theorem box27679_4_gram136_run : box27679_4_gram135_left.bind (run row27679Orientation.signs 3 0xa18754719741) = box27679_4_gram136_run0 :=
  box27679_4_gram136_run0_eq

private def box27679_4_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram136_run0 0 0 3 4 (134700089799908) false).map Grid.toRows)
private def box27679_4_gram136_left : Option (Grid 12) := box27679_4_gram136_leftRows.map Grid.ofRows
private theorem box27679_4_gram136_left_eq : splitChild? row27679Orientation.signs box27679_4_gram136_run0 0 0 3 4 (134700089799908) false = box27679_4_gram136_left := by decide +kernel

private def box27679_4_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram136_run0 0 0 3 4 (134700089799908) true).map Grid.toRows)
private def box27679_4_gram136_right : Option (Grid 12) := box27679_4_gram136_rightRows.map Grid.ofRows
private theorem box27679_4_gram136_right_eq : splitChild? row27679Orientation.signs box27679_4_gram136_run0 0 0 3 4 (134700089799908) true = box27679_4_gram136_right := by decide +kernel

private def box27679_4_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram136_left.bind (run row27679Orientation.signs 32 0x10636072768186b960a96197a087618576a381939853a65398438043a971a05185ba86b9a8b784a7a387a1878673a8635043b781b6718671b57195718571a471b1a5a175617575a386537632b5715471a371a4903270762086b9a397a097a187a087a17575a38193a6536072974170319840a397a387b19375639843b643914361439043804360437341704164314031))).map Grid.toRows)
private def box27679_4_gram137_run0 : Option (Grid 12) := box27679_4_gram137_run0Rows.map Grid.ofRows
private theorem box27679_4_gram137_run0_eq : (box27679_4_gram136_left.bind (run row27679Orientation.signs 32 0x10636072768186b960a96197a087618576a381939853a65398438043a971a05185ba86b9a8b784a7a387a1878673a8635043b781b6718671b57195718571a471b1a5a175617575a386537632b5715471a371a4903270762086b9a397a097a187a087a17575a38193a6536072974170319840a397a387b19375639843b643914361439043804360437341704164314031)) = box27679_4_gram137_run0 := by decide +kernel

private def box27679_4_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram137_run0.bind (run row27679Orientation.signs 32 0x10636072768186b960a96197a087618576a381939853a65398438043a971a05185ba86b9a8b784a7a387a1878673a8635043b781b6718671b57195718571a471b1a5a175617575a386537632b5715471))).map Grid.toRows)
private def box27679_4_gram137_run32 : Option (Grid 12) := box27679_4_gram137_run32Rows.map Grid.ofRows
private theorem box27679_4_gram137_run32_eq : (box27679_4_gram137_run0.bind (run row27679Orientation.signs 32 0x10636072768186b960a96197a087618576a381939853a65398438043a971a05185ba86b9a8b784a7a387a1878673a8635043b781b6718671b57195718571a471b1a5a175617575a386537632b5715471)) = box27679_4_gram137_run32 := by decide +kernel

private def box27679_4_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram137_run32.bind (run row27679Orientation.signs 8 0x10636072768186b960a96197a0876185))).map Grid.toRows)
private def box27679_4_gram137_run64 : Option (Grid 12) := box27679_4_gram137_run64Rows.map Grid.ofRows
private theorem box27679_4_gram137_run64_eq : (box27679_4_gram137_run32.bind (run row27679Orientation.signs 8 0x10636072768186b960a96197a0876185)) = box27679_4_gram137_run64 := by decide +kernel

private theorem box27679_4_gram137_run : box27679_4_gram136_left.bind (run row27679Orientation.signs 72 0x10636072768186b960a96197a087618576a381939853a65398438043a971a05185ba86b9a8b784a7a387a1878673a8635043b781b6718671b57195718571a471b1a5a175617575a386537632b5715471a371a4903270762086b9a397a097a187a087a17575a38193a6536072974170319840a397a387b19375639843b643914361439043804360437341704164314031) = box27679_4_gram137_run64 :=
  run_from_eq row27679Orientation.signs 32 40 0x10636072768186b960a96197a087618576a381939853a65398438043a971a05185ba86b9a8b784a7a387a1878673a8635043b781b6718671b57195718571a471b1a5a175617575a386537632b5715471a371a4903270762086b9a397a097a187a087a17575a38193a6536072974170319840a397a387b19375639843b643914361439043804360437341704164314031 box27679_4_gram137_run0_eq (run_from_eq row27679Orientation.signs 32 8 0x10636072768186b960a96197a087618576a381939853a65398438043a971a05185ba86b9a8b784a7a387a1878673a8635043b781b6718671b57195718571a471b1a5a175617575a386537632b5715471 box27679_4_gram137_run32_eq (box27679_4_gram137_run64_eq))

def box27679_4_gram137 : Tree 12 := .close 72 0x10636072768186b960a96197a087618576a381939853a65398438043a971a05185ba86b9a8b784a7a387a1878673a8635043b781b6718671b57195718571a471b1a5a175617575a386537632b5715471a371a4903270762086b9a397a097a187a087a17575a38193a6536072974170319840a397a387b19375639843b643914361439043804360437341704164314031
private theorem box27679_4_gram137_checked : box27679_4_gram137.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram136_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram137_run (by decide +kernel)

private def box27679_4_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram136_right.bind (run row27679Orientation.signs 31 0x10636043607276b1b7816471b1a5a175617576a375a3b571a371a17575a361737563a65376323270a397974170417031a387b19376539143734153414031))).map Grid.toRows)
private def box27679_4_gram138_run0 : Option (Grid 12) := box27679_4_gram138_run0Rows.map Grid.ofRows
private theorem box27679_4_gram138_run0_eq : (box27679_4_gram136_right.bind (run row27679Orientation.signs 31 0x10636043607276b1b7816471b1a5a175617576a375a3b571a371a17575a361737563a65376323270a397974170417031a387b19376539143734153414031)) = box27679_4_gram138_run0 := by decide +kernel

private theorem box27679_4_gram138_run : box27679_4_gram136_right.bind (run row27679Orientation.signs 31 0x10636043607276b1b7816471b1a5a175617576a375a3b571a371a17575a361737563a65376323270a397974170417031a387b19376539143734153414031) = box27679_4_gram138_run0 :=
  box27679_4_gram138_run0_eq

def box27679_4_gram138 : Tree 12 := .close 31 0x10636043607276b1b7816471b1a5a175617576a375a3b571a371a17575a361737563a65376323270a397974170417031a387b19376539143734153414031
private theorem box27679_4_gram138_checked : box27679_4_gram138.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram136_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram138_run (by decide +kernel)

def box27679_4_gram136 : Tree 12 := .split 3 0xa18754719741 3 4 (134700089799908) box27679_4_gram137 box27679_4_gram138
private theorem box27679_4_gram136_checked : box27679_4_gram136.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram135_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram136_run box27679_4_gram136_left_eq box27679_4_gram136_right_eq box27679_4_gram137_checked box27679_4_gram138_checked

private def box27679_4_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram135_right.bind (run row27679Orientation.signs 32 0xa096a0655063a653607270625371a0517031a38773857653504375815481857185ba604375a1a971a871b571a187a17575a3b193645375a1b7815341a8b7a397a387a187a175b384b174b7818471547197417341))).map Grid.toRows)
private def box27679_4_gram139_run0 : Option (Grid 12) := box27679_4_gram139_run0Rows.map Grid.ofRows
private theorem box27679_4_gram139_run0_eq : (box27679_4_gram135_right.bind (run row27679Orientation.signs 32 0xa096a0655063a653607270625371a0517031a38773857653504375815481857185ba604375a1a971a871b571a187a17575a3b193645375a1b7815341a8b7a397a387a187a175b384b174b7818471547197417341)) = box27679_4_gram139_run0 := by decide +kernel

private def box27679_4_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram139_run0.bind (run row27679Orientation.signs 10 0xa096a0655063a653607270625371a0517031a387))).map Grid.toRows)
private def box27679_4_gram139_run32 : Option (Grid 12) := box27679_4_gram139_run32Rows.map Grid.ofRows
private theorem box27679_4_gram139_run32_eq : (box27679_4_gram139_run0.bind (run row27679Orientation.signs 10 0xa096a0655063a653607270625371a0517031a387)) = box27679_4_gram139_run32 := by decide +kernel

private theorem box27679_4_gram139_run : box27679_4_gram135_right.bind (run row27679Orientation.signs 42 0xa096a0655063a653607270625371a0517031a38773857653504375815481857185ba604375a1a971a871b571a187a17575a3b193645375a1b7815341a8b7a397a387a187a175b384b174b7818471547197417341) = box27679_4_gram139_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0xa096a0655063a653607270625371a0517031a38773857653504375815481857185ba604375a1a971a871b571a187a17575a3b193645375a1b7815341a8b7a397a387a187a175b384b174b7818471547197417341 box27679_4_gram139_run0_eq (box27679_4_gram139_run32_eq)

def box27679_4_gram139 : Tree 12 := .close 42 0xa096a0655063a653607270625371a0517031a38773857653504375815481857185ba604375a1a971a871b571a187a17575a3b193645375a1b7815341a8b7a397a387a187a175b384b174b7818471547197417341
private theorem box27679_4_gram139_checked : box27679_4_gram139.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram135_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram139_run (by decide +kernel)

def box27679_4_gram135 : Tree 12 := .split 5 0xa8b7b781b741b1939143 1 7 (-49067372804980) box27679_4_gram136 box27679_4_gram139
private theorem box27679_4_gram135_checked : box27679_4_gram135.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram134_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram135_run box27679_4_gram135_left_eq box27679_4_gram135_right_eq box27679_4_gram136_checked box27679_4_gram139_checked

private def box27679_4_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram134_right.bind (run row27679Orientation.signs 9 0x3270a8b7b781b7417031b193914373414031))).map Grid.toRows)
private def box27679_4_gram140_run0 : Option (Grid 12) := box27679_4_gram140_run0Rows.map Grid.ofRows
private theorem box27679_4_gram140_run0_eq : (box27679_4_gram134_right.bind (run row27679Orientation.signs 9 0x3270a8b7b781b7417031b193914373414031)) = box27679_4_gram140_run0 := by decide +kernel

private theorem box27679_4_gram140_run : box27679_4_gram134_right.bind (run row27679Orientation.signs 9 0x3270a8b7b781b7417031b193914373414031) = box27679_4_gram140_run0 :=
  box27679_4_gram140_run0_eq

private def box27679_4_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram140_run0 0 0 1 7 (-49067372804980) false).map Grid.toRows)
private def box27679_4_gram140_left : Option (Grid 12) := box27679_4_gram140_leftRows.map Grid.ofRows
private theorem box27679_4_gram140_left_eq : splitChild? row27679Orientation.signs box27679_4_gram140_run0 0 0 1 7 (-49067372804980) false = box27679_4_gram140_left := by decide +kernel

private def box27679_4_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram140_run0 0 0 1 7 (-49067372804980) true).map Grid.toRows)
private def box27679_4_gram140_right : Option (Grid 12) := box27679_4_gram140_rightRows.map Grid.ofRows
private theorem box27679_4_gram140_right_eq : splitChild? row27679Orientation.signs box27679_4_gram140_run0 0 0 1 7 (-49067372804980) true = box27679_4_gram140_right := by decide +kernel

private def box27679_4_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram140_left.bind (run row27679Orientation.signs 6 0x21303270a187547173417041))).map Grid.toRows)
private def box27679_4_gram141_run0 : Option (Grid 12) := box27679_4_gram141_run0Rows.map Grid.ofRows
private theorem box27679_4_gram141_run0_eq : (box27679_4_gram140_left.bind (run row27679Orientation.signs 6 0x21303270a187547173417041)) = box27679_4_gram141_run0 := by decide +kernel

private theorem box27679_4_gram141_run : box27679_4_gram140_left.bind (run row27679Orientation.signs 6 0x21303270a187547173417041) = box27679_4_gram141_run0 :=
  box27679_4_gram141_run0_eq

private def box27679_4_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram141_run0 0 0 3 4 (154715265486381) false).map Grid.toRows)
private def box27679_4_gram141_left : Option (Grid 12) := box27679_4_gram141_leftRows.map Grid.ofRows
private theorem box27679_4_gram141_left_eq : splitChild? row27679Orientation.signs box27679_4_gram141_run0 0 0 3 4 (154715265486381) false = box27679_4_gram141_left := by decide +kernel

private def box27679_4_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram141_run0 0 0 3 4 (154715265486381) true).map Grid.toRows)
private def box27679_4_gram141_right : Option (Grid 12) := box27679_4_gram141_rightRows.map Grid.ofRows
private theorem box27679_4_gram141_right_eq : splitChild? row27679Orientation.signs box27679_4_gram141_run0 0 0 3 4 (154715265486381) true = box27679_4_gram141_right := by decide +kernel

private def box27679_4_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram141_left.bind (run row27679Orientation.signs 8 0x71a57563763232707341534170414031))).map Grid.toRows)
private def box27679_4_gram142_run0 : Option (Grid 12) := box27679_4_gram142_run0Rows.map Grid.ofRows
private theorem box27679_4_gram142_run0_eq : (box27679_4_gram141_left.bind (run row27679Orientation.signs 8 0x71a57563763232707341534170414031)) = box27679_4_gram142_run0 := by decide +kernel

private theorem box27679_4_gram142_run : box27679_4_gram141_left.bind (run row27679Orientation.signs 8 0x71a57563763232707341534170414031) = box27679_4_gram142_run0 :=
  box27679_4_gram142_run0_eq

def box27679_4_gram142 : Tree 12 := .close 8 0x71a57563763232707341534170414031
private theorem box27679_4_gram142_checked : box27679_4_gram142.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram141_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram142_run (by decide +kernel)

private def box27679_4_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram141_right.bind (run row27679Orientation.signs 7 0x71a5756376325341321021737341))).map Grid.toRows)
private def box27679_4_gram143_run0 : Option (Grid 12) := box27679_4_gram143_run0Rows.map Grid.ofRows
private theorem box27679_4_gram143_run0_eq : (box27679_4_gram141_right.bind (run row27679Orientation.signs 7 0x71a5756376325341321021737341)) = box27679_4_gram143_run0 := by decide +kernel

private theorem box27679_4_gram143_run : box27679_4_gram141_right.bind (run row27679Orientation.signs 7 0x71a5756376325341321021737341) = box27679_4_gram143_run0 :=
  box27679_4_gram143_run0_eq

def box27679_4_gram143 : Tree 12 := .close 7 0x71a5756376325341321021737341
private theorem box27679_4_gram143_checked : box27679_4_gram143.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram141_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram143_run (by decide +kernel)

def box27679_4_gram141 : Tree 12 := .split 6 0x21303270a187547173417041 3 4 (154715265486381) box27679_4_gram142 box27679_4_gram143
private theorem box27679_4_gram141_checked : box27679_4_gram141.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram140_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram141_run box27679_4_gram141_left_eq box27679_4_gram141_right_eq box27679_4_gram142_checked box27679_4_gram143_checked

private def box27679_4_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram140_right.bind (run row27679Orientation.signs 25 0xa17575a375637632a371a34153413210a187a175217375a1a471327021303210a8b7a187a1752173b7815471734170417031))).map Grid.toRows)
private def box27679_4_gram144_run0 : Option (Grid 12) := box27679_4_gram144_run0Rows.map Grid.ofRows
private theorem box27679_4_gram144_run0_eq : (box27679_4_gram140_right.bind (run row27679Orientation.signs 25 0xa17575a375637632a371a34153413210a187a175217375a1a471327021303210a8b7a187a1752173b7815471734170417031)) = box27679_4_gram144_run0 := by decide +kernel

private theorem box27679_4_gram144_run : box27679_4_gram140_right.bind (run row27679Orientation.signs 25 0xa17575a375637632a371a34153413210a187a175217375a1a471327021303210a8b7a187a1752173b7815471734170417031) = box27679_4_gram144_run0 :=
  box27679_4_gram144_run0_eq

def box27679_4_gram144 : Tree 12 := .close 25 0xa17575a375637632a371a34153413210a187a175217375a1a471327021303210a8b7a187a1752173b7815471734170417031
private theorem box27679_4_gram144_checked : box27679_4_gram144.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram140_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram144_run (by decide +kernel)

def box27679_4_gram140 : Tree 12 := .split 9 0x3270a8b7b781b7417031b193914373414031 1 7 (-49067372804980) box27679_4_gram141 box27679_4_gram144
private theorem box27679_4_gram140_checked : box27679_4_gram140.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram134_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram140_run box27679_4_gram140_left_eq box27679_4_gram140_right_eq box27679_4_gram141_checked box27679_4_gram144_checked

def box27679_4_gram134 : Tree 12 := .split 0 0x0 3 4 (144707677643145) box27679_4_gram135 box27679_4_gram140
private theorem box27679_4_gram134_checked : box27679_4_gram134.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram133_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram134_run box27679_4_gram134_left_eq box27679_4_gram134_right_eq box27679_4_gram135_checked box27679_4_gram140_checked

private def box27679_4_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram133_right.bind (run row27679Orientation.signs 32 0xa096a0655063607270625041703160a973857653758154818571a051a041504185baa974b573a65375a154a1a471a3b8a187b781a8715341a8b7b384b174a174b78184715471b74197417341))).map Grid.toRows)
private def box27679_4_gram145_run0 : Option (Grid 12) := box27679_4_gram145_run0Rows.map Grid.ofRows
private theorem box27679_4_gram145_run0_eq : (box27679_4_gram133_right.bind (run row27679Orientation.signs 32 0xa096a0655063607270625041703160a973857653758154818571a051a041504185baa974b573a65375a154a1a471a3b8a187b781a8715341a8b7b384b174a174b78184715471b74197417341)) = box27679_4_gram145_run0 := by decide +kernel

private def box27679_4_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram145_run0.bind (run row27679Orientation.signs 6 0xa096a0655063607270625041))).map Grid.toRows)
private def box27679_4_gram145_run32 : Option (Grid 12) := box27679_4_gram145_run32Rows.map Grid.ofRows
private theorem box27679_4_gram145_run32_eq : (box27679_4_gram145_run0.bind (run row27679Orientation.signs 6 0xa096a0655063607270625041)) = box27679_4_gram145_run32 := by decide +kernel

private theorem box27679_4_gram145_run : box27679_4_gram133_right.bind (run row27679Orientation.signs 38 0xa096a0655063607270625041703160a973857653758154818571a051a041504185baa974b573a65375a154a1a471a3b8a187b781a8715341a8b7b384b174a174b78184715471b74197417341) = box27679_4_gram145_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0xa096a0655063607270625041703160a973857653758154818571a051a041504185baa974b573a65375a154a1a471a3b8a187b781a8715341a8b7b384b174a174b78184715471b74197417341 box27679_4_gram145_run0_eq (box27679_4_gram145_run32_eq)

def box27679_4_gram145 : Tree 12 := .close 38 0xa096a0655063607270625041703160a973857653758154818571a051a041504185baa974b573a65375a154a1a471a3b8a187b781a8715341a8b7b384b174a174b78184715471b74197417341
private theorem box27679_4_gram145_checked : box27679_4_gram145.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram133_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram145_run (by decide +kernel)

def box27679_4_gram133 : Tree 12 := .split 4 0xb184b19391434031 1 7 (-38679895179290) box27679_4_gram134 box27679_4_gram145
private theorem box27679_4_gram133_checked : box27679_4_gram133.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram132_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram133_run box27679_4_gram133_left_eq box27679_4_gram133_right_eq box27679_4_gram134_checked box27679_4_gram145_checked

private def box27679_4_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram132_right.bind (run row27679Orientation.signs 11 0x7032327070323270709497417031b193914373414031))).map Grid.toRows)
private def box27679_4_gram146_run0 : Option (Grid 12) := box27679_4_gram146_run0Rows.map Grid.ofRows
private theorem box27679_4_gram146_run0_eq : (box27679_4_gram132_right.bind (run row27679Orientation.signs 11 0x7032327070323270709497417031b193914373414031)) = box27679_4_gram146_run0 := by decide +kernel

private theorem box27679_4_gram146_run : box27679_4_gram132_right.bind (run row27679Orientation.signs 11 0x7032327070323270709497417031b193914373414031) = box27679_4_gram146_run0 :=
  box27679_4_gram146_run0_eq

private def box27679_4_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram146_run0 0 0 1 7 (-38679895179290) false).map Grid.toRows)
private def box27679_4_gram146_left : Option (Grid 12) := box27679_4_gram146_leftRows.map Grid.ofRows
private theorem box27679_4_gram146_left_eq : splitChild? row27679Orientation.signs box27679_4_gram146_run0 0 0 1 7 (-38679895179290) false = box27679_4_gram146_left := by decide +kernel

private def box27679_4_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram146_run0 0 0 1 7 (-38679895179290) true).map Grid.toRows)
private def box27679_4_gram146_right : Option (Grid 12) := box27679_4_gram146_rightRows.map Grid.ofRows
private theorem box27679_4_gram146_right_eq : splitChild? row27679Orientation.signs box27679_4_gram146_run0 0 0 1 7 (-38679895179290) true = box27679_4_gram146_right := by decide +kernel

private def box27679_4_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram146_left.bind (run row27679Orientation.signs 32 0x71656173763275a13210a187a165a67361732173763221303210a3b8a8b7a3972173b7819741914021303210b793217397419731403121303210b1848173217391434371734132702130))).map Grid.toRows)
private def box27679_4_gram147_run0 : Option (Grid 12) := box27679_4_gram147_run0Rows.map Grid.ofRows
private theorem box27679_4_gram147_run0_eq : (box27679_4_gram146_left.bind (run row27679Orientation.signs 32 0x71656173763275a13210a187a165a67361732173763221303210a3b8a8b7a3972173b7819741914021303210b793217397419731403121303210b1848173217391434371734132702130)) = box27679_4_gram147_run0 := by decide +kernel

private def box27679_4_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram147_run0.bind (run row27679Orientation.signs 5 0x71656173763275a13210))).map Grid.toRows)
private def box27679_4_gram147_run32 : Option (Grid 12) := box27679_4_gram147_run32Rows.map Grid.ofRows
private theorem box27679_4_gram147_run32_eq : (box27679_4_gram147_run0.bind (run row27679Orientation.signs 5 0x71656173763275a13210)) = box27679_4_gram147_run32 := by decide +kernel

private theorem box27679_4_gram147_run : box27679_4_gram146_left.bind (run row27679Orientation.signs 37 0x71656173763275a13210a187a165a67361732173763221303210a3b8a8b7a3972173b7819741914021303210b793217397419731403121303210b1848173217391434371734132702130) = box27679_4_gram147_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x71656173763275a13210a187a165a67361732173763221303210a3b8a8b7a3972173b7819741914021303210b793217397419731403121303210b1848173217391434371734132702130 box27679_4_gram147_run0_eq (box27679_4_gram147_run32_eq)

def box27679_4_gram147 : Tree 12 := .close 37 0x71656173763275a13210a187a165a67361732173763221303210a3b8a8b7a3972173b7819741914021303210b793217397419731403121303210b1848173217391434371734132702130
private theorem box27679_4_gram147_checked : box27679_4_gram147.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram146_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram147_run (by decide +kernel)

private def box27679_4_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram146_right.bind (run row27679Orientation.signs 5 0x80438471718381737341))).map Grid.toRows)
private def box27679_4_gram148_run0 : Option (Grid 12) := box27679_4_gram148_run0Rows.map Grid.ofRows
private theorem box27679_4_gram148_run0_eq : (box27679_4_gram146_right.bind (run row27679Orientation.signs 5 0x80438471718381737341)) = box27679_4_gram148_run0 := by decide +kernel

private theorem box27679_4_gram148_run : box27679_4_gram146_right.bind (run row27679Orientation.signs 5 0x80438471718381737341) = box27679_4_gram148_run0 :=
  box27679_4_gram148_run0_eq

def box27679_4_gram148 : Tree 12 := .close 5 0x80438471718381737341
private theorem box27679_4_gram148_checked : box27679_4_gram148.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram146_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram148_run (by decide +kernel)

def box27679_4_gram146 : Tree 12 := .split 11 0x7032327070323270709497417031b193914373414031 1 7 (-38679895179290) box27679_4_gram147 box27679_4_gram148
private theorem box27679_4_gram146_checked : box27679_4_gram146.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram132_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram146_run box27679_4_gram146_left_eq box27679_4_gram146_right_eq box27679_4_gram147_checked box27679_4_gram148_checked

def box27679_4_gram132 : Tree 12 := .split 0 0x0 3 4 (164722853329618) box27679_4_gram133 box27679_4_gram146
theorem box27679_4_gram132_checked : box27679_4_gram132.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram70_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram132_run box27679_4_gram132_left_eq box27679_4_gram132_right_eq box27679_4_gram133_checked box27679_4_gram146_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
