module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram906_right.bind (run row27686Orientation.signs 4 0x2173321021732130))).map Grid.toRows)
private def box27686_22_gram922_run0 : Option (Grid 12) := box27686_22_gram922_run0Rows.map Grid.ofRows
private theorem box27686_22_gram922_run0_eq : (box27686_22_gram906_right.bind (run row27686Orientation.signs 4 0x2173321021732130)) = box27686_22_gram922_run0 := by decide +kernel

private theorem box27686_22_gram922_run : box27686_22_gram906_right.bind (run row27686Orientation.signs 4 0x2173321021732130) = box27686_22_gram922_run0 :=
  box27686_22_gram922_run0_eq

private def box27686_22_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram922_run0 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram922_left : Option (Grid 12) := box27686_22_gram922_leftRows.map Grid.ofRows
private theorem box27686_22_gram922_left_eq : splitChild? row27686Orientation.signs box27686_22_gram922_run0 0 0 1 10 (93948630028776) false = box27686_22_gram922_left := by decide +kernel

private def box27686_22_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram922_run0 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram922_right : Option (Grid 12) := box27686_22_gram922_rightRows.map Grid.ofRows
private theorem box27686_22_gram922_right_eq : splitChild? row27686Orientation.signs box27686_22_gram922_run0 0 0 1 10 (93948630028776) true = box27686_22_gram922_right := by decide +kernel

private def box27686_22_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram922_left.bind (run row27686Orientation.signs 5 0x3210637275a121303210))).map Grid.toRows)
private def box27686_22_gram923_run0 : Option (Grid 12) := box27686_22_gram923_run0Rows.map Grid.ofRows
private theorem box27686_22_gram923_run0_eq : (box27686_22_gram922_left.bind (run row27686Orientation.signs 5 0x3210637275a121303210)) = box27686_22_gram923_run0 := by decide +kernel

private theorem box27686_22_gram923_run : box27686_22_gram922_left.bind (run row27686Orientation.signs 5 0x3210637275a121303210) = box27686_22_gram923_run0 :=
  box27686_22_gram923_run0_eq

private def box27686_22_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram923_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
private def box27686_22_gram923_left : Option (Grid 12) := box27686_22_gram923_leftRows.map Grid.ofRows
private theorem box27686_22_gram923_left_eq : splitChild? row27686Orientation.signs box27686_22_gram923_run0 0 0 3 7 (30273693016142) false = box27686_22_gram923_left := by decide +kernel

private def box27686_22_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram923_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
private def box27686_22_gram923_right : Option (Grid 12) := box27686_22_gram923_rightRows.map Grid.ofRows
private theorem box27686_22_gram923_right_eq : splitChild? row27686Orientation.signs box27686_22_gram923_run0 0 0 3 7 (30273693016142) true = box27686_22_gram923_right := by decide +kernel

private def box27686_22_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram923_left.bind (run row27686Orientation.signs 32 0xa165a6736173a3827632637182616387618761a5a673a273765376326321321063876175763287a1638781737632713287a16387817387a1a3715371862176212130321063a861a5a685857381732173713287a185a175a1a62186212130321061a58573a273a6212130321061a5a273827381732173713287a1a371a6212130321061a5a27381732173713287a1a371a62121303210a273817321736152713287a121303210527381732173213032102173765387a1a3715371))).map Grid.toRows)
private def box27686_22_gram924_run0 : Option (Grid 12) := box27686_22_gram924_run0Rows.map Grid.ofRows
private theorem box27686_22_gram924_run0_eq : (box27686_22_gram923_left.bind (run row27686Orientation.signs 32 0xa165a6736173a3827632637182616387618761a5a673a273765376326321321063876175763287a1638781737632713287a16387817387a1a3715371862176212130321063a861a5a685857381732173713287a185a175a1a62186212130321061a58573a273a6212130321061a5a273827381732173713287a1a371a6212130321061a5a27381732173713287a1a371a62121303210a273817321736152713287a121303210527381732173213032102173765387a1a3715371)) = box27686_22_gram924_run0 := by decide +kernel

private def box27686_22_gram924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram924_run0.bind (run row27686Orientation.signs 32 0xa165a6736173a3827632637182616387618761a5a673a273765376326321321063876175763287a1638781737632713287a16387817387a1a3715371862176212130321063a861a5a685857381732173713287a185a175a1a62186212130321061a58573a273a6212130321061a5a273827381732173713287a1))).map Grid.toRows)
private def box27686_22_gram924_run32 : Option (Grid 12) := box27686_22_gram924_run32Rows.map Grid.ofRows
private theorem box27686_22_gram924_run32_eq : (box27686_22_gram924_run0.bind (run row27686Orientation.signs 32 0xa165a6736173a3827632637182616387618761a5a673a273765376326321321063876175763287a1638781737632713287a16387817387a1a3715371862176212130321063a861a5a685857381732173713287a185a175a1a62186212130321061a58573a273a6212130321061a5a273827381732173713287a1)) = box27686_22_gram924_run32 := by decide +kernel

private def box27686_22_gram924_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram924_run32.bind (run row27686Orientation.signs 29 0xa165a6736173a3827632637182616387618761a5a673a273765376326321321063876175763287a1638781737632713287a16387817387a1a371))).map Grid.toRows)
private def box27686_22_gram924_run64 : Option (Grid 12) := box27686_22_gram924_run64Rows.map Grid.ofRows
private theorem box27686_22_gram924_run64_eq : (box27686_22_gram924_run32.bind (run row27686Orientation.signs 29 0xa165a6736173a3827632637182616387618761a5a673a273765376326321321063876175763287a1638781737632713287a16387817387a1a371)) = box27686_22_gram924_run64 := by decide +kernel

private theorem box27686_22_gram924_run : box27686_22_gram923_left.bind (run row27686Orientation.signs 93 0xa165a6736173a3827632637182616387618761a5a673a273765376326321321063876175763287a1638781737632713287a16387817387a1a3715371862176212130321063a861a5a685857381732173713287a185a175a1a62186212130321061a58573a273a6212130321061a5a273827381732173713287a1a371a6212130321061a5a27381732173713287a1a371a62121303210a273817321736152713287a121303210527381732173213032102173765387a1a3715371) = box27686_22_gram924_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0xa165a6736173a3827632637182616387618761a5a673a273765376326321321063876175763287a1638781737632713287a16387817387a1a3715371862176212130321063a861a5a685857381732173713287a185a175a1a62186212130321061a58573a273a6212130321061a5a273827381732173713287a1a371a6212130321061a5a27381732173713287a1a371a62121303210a273817321736152713287a121303210527381732173213032102173765387a1a3715371 box27686_22_gram924_run0_eq (run_from_eq row27686Orientation.signs 32 29 0xa165a6736173a3827632637182616387618761a5a673a273765376326321321063876175763287a1638781737632713287a16387817387a1a3715371862176212130321063a861a5a685857381732173713287a185a175a1a62186212130321061a58573a273a6212130321061a5a273827381732173713287a1 box27686_22_gram924_run32_eq (box27686_22_gram924_run64_eq))

def box27686_22_gram924 : Tree 12 := .close 93 0xa165a6736173a3827632637182616387618761a5a673a273765376326321321063876175763287a1638781737632713287a16387817387a1a3715371862176212130321063a861a5a685857381732173713287a185a175a1a62186212130321061a58573a273a6212130321061a5a273827381732173713287a1a371a6212130321061a5a27381732173713287a1a371a62121303210a273817321736152713287a121303210527381732173213032102173765387a1a3715371
private theorem box27686_22_gram924_checked : box27686_22_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram923_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram924_run (by decide +kernel)

private def box27686_22_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram923_right.bind (run row27686Orientation.signs 14 0x213032108173217387a121303210817387a1213032108173217387a1))).map Grid.toRows)
private def box27686_22_gram925_run0 : Option (Grid 12) := box27686_22_gram925_run0Rows.map Grid.ofRows
private theorem box27686_22_gram925_run0_eq : (box27686_22_gram923_right.bind (run row27686Orientation.signs 14 0x213032108173217387a121303210817387a1213032108173217387a1)) = box27686_22_gram925_run0 := by decide +kernel

private theorem box27686_22_gram925_run : box27686_22_gram923_right.bind (run row27686Orientation.signs 14 0x213032108173217387a121303210817387a1213032108173217387a1) = box27686_22_gram925_run0 :=
  box27686_22_gram925_run0_eq

private def box27686_22_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram925_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram925_left : Option (Grid 12) := box27686_22_gram925_leftRows.map Grid.ofRows
private theorem box27686_22_gram925_left_eq : splitChild? row27686Orientation.signs box27686_22_gram925_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram925_left := by decide +kernel

private def box27686_22_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram925_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram925_right : Option (Grid 12) := box27686_22_gram925_rightRows.map Grid.ofRows
private theorem box27686_22_gram925_right_eq : splitChild? row27686Orientation.signs box27686_22_gram925_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram925_right := by decide +kernel

private def box27686_22_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram925_left.bind (run row27686Orientation.signs 32 0x528682658562857186b996b896718541973186217621984061a59174849397838273527381738073a6537653635287a184a15471537143714031984084a743a752738173807387a175a1a4718471a371537143717031))).map Grid.toRows)
private def box27686_22_gram926_run0 : Option (Grid 12) := box27686_22_gram926_run0Rows.map Grid.ofRows
private theorem box27686_22_gram926_run0_eq : (box27686_22_gram925_left.bind (run row27686Orientation.signs 32 0x528682658562857186b996b896718541973186217621984061a59174849397838273527381738073a6537653635287a184a15471537143714031984084a743a752738173807387a175a1a4718471a371537143717031)) = box27686_22_gram926_run0 := by decide +kernel

private def box27686_22_gram926_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram926_run0.bind (run row27686Orientation.signs 11 0x528682658562857186b996b896718541973186217621))).map Grid.toRows)
private def box27686_22_gram926_run32 : Option (Grid 12) := box27686_22_gram926_run32Rows.map Grid.ofRows
private theorem box27686_22_gram926_run32_eq : (box27686_22_gram926_run0.bind (run row27686Orientation.signs 11 0x528682658562857186b996b896718541973186217621)) = box27686_22_gram926_run32 := by decide +kernel

private theorem box27686_22_gram926_run : box27686_22_gram925_left.bind (run row27686Orientation.signs 43 0x528682658562857186b996b896718541973186217621984061a59174849397838273527381738073a6537653635287a184a15471537143714031984084a743a752738173807387a175a1a4718471a371537143717031) = box27686_22_gram926_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x528682658562857186b996b896718541973186217621984061a59174849397838273527381738073a6537653635287a184a15471537143714031984084a743a752738173807387a175a1a4718471a371537143717031 box27686_22_gram926_run0_eq (box27686_22_gram926_run32_eq)

def box27686_22_gram926 : Tree 12 := .close 43 0x528682658562857186b996b896718541973186217621984061a59174849397838273527381738073a6537653635287a184a15471537143714031984084a743a752738173807387a175a1a4718471a371537143717031
private theorem box27686_22_gram926_checked : box27686_22_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram925_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram926_run (by decide +kernel)

private def box27686_22_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram925_right.bind (run row27686Orientation.signs 32 0x31202186617582736182763287a18621632121303210638761a5827381732173a6218621762121303210a2738273615287a121303210527381732173765387a175a1a37163715371))).map Grid.toRows)
private def box27686_22_gram927_run0 : Option (Grid 12) := box27686_22_gram927_run0Rows.map Grid.ofRows
private theorem box27686_22_gram927_run0_eq : (box27686_22_gram925_right.bind (run row27686Orientation.signs 32 0x31202186617582736182763287a18621632121303210638761a5827381732173a6218621762121303210a2738273615287a121303210527381732173765387a175a1a37163715371)) = box27686_22_gram927_run0 := by decide +kernel

private def box27686_22_gram927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram927_run0.bind (run row27686Orientation.signs 4 0x3120218661758273))).map Grid.toRows)
private def box27686_22_gram927_run32 : Option (Grid 12) := box27686_22_gram927_run32Rows.map Grid.ofRows
private theorem box27686_22_gram927_run32_eq : (box27686_22_gram927_run0.bind (run row27686Orientation.signs 4 0x3120218661758273)) = box27686_22_gram927_run32 := by decide +kernel

private theorem box27686_22_gram927_run : box27686_22_gram925_right.bind (run row27686Orientation.signs 36 0x31202186617582736182763287a18621632121303210638761a5827381732173a6218621762121303210a2738273615287a121303210527381732173765387a175a1a37163715371) = box27686_22_gram927_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x31202186617582736182763287a18621632121303210638761a5827381732173a6218621762121303210a2738273615287a121303210527381732173765387a175a1a37163715371 box27686_22_gram927_run0_eq (box27686_22_gram927_run32_eq)

def box27686_22_gram927 : Tree 12 := .close 36 0x31202186617582736182763287a18621632121303210638761a5827381732173a6218621762121303210a2738273615287a121303210527381732173765387a175a1a37163715371
private theorem box27686_22_gram927_checked : box27686_22_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram925_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram927_run (by decide +kernel)

def box27686_22_gram925 : Tree 12 := .split 14 0x213032108173217387a121303210817387a1213032108173217387a1 1 7 (-36904747009045) box27686_22_gram926 box27686_22_gram927
private theorem box27686_22_gram925_checked : box27686_22_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram923_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram925_run box27686_22_gram925_left_eq box27686_22_gram925_right_eq box27686_22_gram926_checked box27686_22_gram927_checked

def box27686_22_gram923 : Tree 12 := .split 5 0x3210637275a121303210 3 7 (30273693016142) box27686_22_gram924 box27686_22_gram925
private theorem box27686_22_gram923_checked : box27686_22_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram922_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram923_run box27686_22_gram923_left_eq box27686_22_gram923_right_eq box27686_22_gram924_checked box27686_22_gram925_checked

private def box27686_22_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram922_right.bind (run row27686Orientation.signs 5 0x5371321087a375a1a371))).map Grid.toRows)
private def box27686_22_gram928_run0 : Option (Grid 12) := box27686_22_gram928_run0Rows.map Grid.ofRows
private theorem box27686_22_gram928_run0_eq : (box27686_22_gram922_right.bind (run row27686Orientation.signs 5 0x5371321087a375a1a371)) = box27686_22_gram928_run0 := by decide +kernel

private theorem box27686_22_gram928_run : box27686_22_gram922_right.bind (run row27686Orientation.signs 5 0x5371321087a375a1a371) = box27686_22_gram928_run0 :=
  box27686_22_gram928_run0_eq

private def box27686_22_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram928_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
private def box27686_22_gram928_left : Option (Grid 12) := box27686_22_gram928_leftRows.map Grid.ofRows
private theorem box27686_22_gram928_left_eq : splitChild? row27686Orientation.signs box27686_22_gram928_run0 0 0 3 7 (30273693016142) false = box27686_22_gram928_left := by decide +kernel

private def box27686_22_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram928_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
private def box27686_22_gram928_right : Option (Grid 12) := box27686_22_gram928_rightRows.map Grid.ofRows
private theorem box27686_22_gram928_right_eq : splitChild? row27686Orientation.signs box27686_22_gram928_run0 0 0 3 7 (30273693016142) true = box27686_22_gram928_right := by decide +kernel

private def box27686_22_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram928_left.bind (run row27686Orientation.signs 32 0x61a5817387a1817387a1321081732173713287a12130321081732173713287a1a62121303210a27381732173713287a1547140312130321043a781732173713287a1a471a3712130321021737132213032102130321021732130321021303210217361522130321052732173))).map Grid.toRows)
private def box27686_22_gram929_run0 : Option (Grid 12) := box27686_22_gram929_run0Rows.map Grid.ofRows
private theorem box27686_22_gram929_run0_eq : (box27686_22_gram928_left.bind (run row27686Orientation.signs 32 0x61a5817387a1817387a1321081732173713287a12130321081732173713287a1a62121303210a27381732173713287a1547140312130321043a781732173713287a1a471a3712130321021737132213032102130321021732130321021303210217361522130321052732173)) = box27686_22_gram929_run0 := by decide +kernel

private def box27686_22_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram929_run0.bind (run row27686Orientation.signs 22 0x61a5817387a1817387a1321081732173713287a12130321081732173713287a1a62121303210a27381732173))).map Grid.toRows)
private def box27686_22_gram929_run32 : Option (Grid 12) := box27686_22_gram929_run32Rows.map Grid.ofRows
private theorem box27686_22_gram929_run32_eq : (box27686_22_gram929_run0.bind (run row27686Orientation.signs 22 0x61a5817387a1817387a1321081732173713287a12130321081732173713287a1a62121303210a27381732173)) = box27686_22_gram929_run32 := by decide +kernel

private theorem box27686_22_gram929_run : box27686_22_gram928_left.bind (run row27686Orientation.signs 54 0x61a5817387a1817387a1321081732173713287a12130321081732173713287a1a62121303210a27381732173713287a1547140312130321043a781732173713287a1a471a3712130321021737132213032102130321021732130321021303210217361522130321052732173) = box27686_22_gram929_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x61a5817387a1817387a1321081732173713287a12130321081732173713287a1a62121303210a27381732173713287a1547140312130321043a781732173713287a1a471a3712130321021737132213032102130321021732130321021303210217361522130321052732173 box27686_22_gram929_run0_eq (box27686_22_gram929_run32_eq)

private def box27686_22_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram929_run32 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram929_left : Option (Grid 12) := box27686_22_gram929_leftRows.map Grid.ofRows
private theorem box27686_22_gram929_left_eq : splitChild? row27686Orientation.signs box27686_22_gram929_run32 0 0 1 10 (105357406632722) false = box27686_22_gram929_left := by decide +kernel

private def box27686_22_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram929_run32 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram929_right : Option (Grid 12) := box27686_22_gram929_rightRows.map Grid.ofRows
private theorem box27686_22_gram929_right_eq : splitChild? row27686Orientation.signs box27686_22_gram929_run32 0 0 1 10 (105357406632722) true = box27686_22_gram929_right := by decide +kernel

private def box27686_22_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram929_left.bind (run row27686Orientation.signs 32 0x536263b8b3a6ba86b375b783a681a62186216321b3a863a8ba86b58661a58273817387a185a1a681862161a5857382735273817387a15371a62161a5a273817387a175a1a371a621))).map Grid.toRows)
private def box27686_22_gram930_run0 : Option (Grid 12) := box27686_22_gram930_run0Rows.map Grid.ofRows
private theorem box27686_22_gram930_run0_eq : (box27686_22_gram929_left.bind (run row27686Orientation.signs 32 0x536263b8b3a6ba86b375b783a681a62186216321b3a863a8ba86b58661a58273817387a185a1a681862161a5857382735273817387a15371a62161a5a273817387a175a1a371a621)) = box27686_22_gram930_run0 := by decide +kernel

private def box27686_22_gram930_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram930_run0.bind (run row27686Orientation.signs 4 0x536263b8b3a6ba86))).map Grid.toRows)
private def box27686_22_gram930_run32 : Option (Grid 12) := box27686_22_gram930_run32Rows.map Grid.ofRows
private theorem box27686_22_gram930_run32_eq : (box27686_22_gram930_run0.bind (run row27686Orientation.signs 4 0x536263b8b3a6ba86)) = box27686_22_gram930_run32 := by decide +kernel

private theorem box27686_22_gram930_run : box27686_22_gram929_left.bind (run row27686Orientation.signs 36 0x536263b8b3a6ba86b375b783a681a62186216321b3a863a8ba86b58661a58273817387a185a1a681862161a5857382735273817387a15371a62161a5a273817387a175a1a371a621) = box27686_22_gram930_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x536263b8b3a6ba86b375b783a681a62186216321b3a863a8ba86b58661a58273817387a185a1a681862161a5857382735273817387a15371a62161a5a273817387a175a1a371a621 box27686_22_gram930_run0_eq (box27686_22_gram930_run32_eq)

def box27686_22_gram930 : Tree 12 := .close 36 0x536263b8b3a6ba86b375b783a681a62186216321b3a863a8ba86b58661a58273817387a185a1a681862161a5857382735273817387a15371a62161a5a273817387a175a1a371a621
private theorem box27686_22_gram930_checked : box27686_22_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram929_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram930_run (by decide +kernel)

private def box27686_22_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram929_right.bind (run row27686Orientation.signs 32 0xb5868573817387a185a186218273817387a18261817387a1817387a1817387a1817387a1817387a1817387a1817387a19540817387a1503161a5817387a153714031a621862143a761a5a2738273817387a175a154a1a471a3719541a6219140))).map Grid.toRows)
private def box27686_22_gram931_run0 : Option (Grid 12) := box27686_22_gram931_run0Rows.map Grid.ofRows
private theorem box27686_22_gram931_run0_eq : (box27686_22_gram929_right.bind (run row27686Orientation.signs 32 0xb5868573817387a185a186218273817387a18261817387a1817387a1817387a1817387a1817387a1817387a1817387a19540817387a1503161a5817387a153714031a621862143a761a5a2738273817387a175a154a1a471a3719541a6219140)) = box27686_22_gram931_run0 := by decide +kernel

private def box27686_22_gram931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram931_run0.bind (run row27686Orientation.signs 16 0xb5868573817387a185a186218273817387a18261817387a1817387a1817387a1))).map Grid.toRows)
private def box27686_22_gram931_run32 : Option (Grid 12) := box27686_22_gram931_run32Rows.map Grid.ofRows
private theorem box27686_22_gram931_run32_eq : (box27686_22_gram931_run0.bind (run row27686Orientation.signs 16 0xb5868573817387a185a186218273817387a18261817387a1817387a1817387a1)) = box27686_22_gram931_run32 := by decide +kernel

private theorem box27686_22_gram931_run : box27686_22_gram929_right.bind (run row27686Orientation.signs 48 0xb5868573817387a185a186218273817387a18261817387a1817387a1817387a1817387a1817387a1817387a1817387a19540817387a1503161a5817387a153714031a621862143a761a5a2738273817387a175a154a1a471a3719541a6219140) = box27686_22_gram931_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb5868573817387a185a186218273817387a18261817387a1817387a1817387a1817387a1817387a1817387a1817387a19540817387a1503161a5817387a153714031a621862143a761a5a2738273817387a175a154a1a471a3719541a6219140 box27686_22_gram931_run0_eq (box27686_22_gram931_run32_eq)

private def box27686_22_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram931_run32 0 0 1 7 (-37667416518007) false).map Grid.toRows)
private def box27686_22_gram931_left : Option (Grid 12) := box27686_22_gram931_leftRows.map Grid.ofRows
private theorem box27686_22_gram931_left_eq : splitChild? row27686Orientation.signs box27686_22_gram931_run32 0 0 1 7 (-37667416518007) false = box27686_22_gram931_left := by decide +kernel

private def box27686_22_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram931_run32 0 0 1 7 (-37667416518007) true).map Grid.toRows)
private def box27686_22_gram931_right : Option (Grid 12) := box27686_22_gram931_rightRows.map Grid.ofRows
private theorem box27686_22_gram931_right_eq : splitChild? row27686Orientation.signs box27686_22_gram931_run32 0 0 1 7 (-37667416518007) true = box27686_22_gram931_right := by decide +kernel

private def box27686_22_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram931_left.bind (run row27686Orientation.signs 25 0x409898b6807387a1967184719741973140318621984096b884a782738173807398539543914387a154a1a471437170317621))).map Grid.toRows)
private def box27686_22_gram932_run0 : Option (Grid 12) := box27686_22_gram932_run0Rows.map Grid.ofRows
private theorem box27686_22_gram932_run0_eq : (box27686_22_gram931_left.bind (run row27686Orientation.signs 25 0x409898b6807387a1967184719741973140318621984096b884a782738173807398539543914387a154a1a471437170317621)) = box27686_22_gram932_run0 := by decide +kernel

private theorem box27686_22_gram932_run : box27686_22_gram931_left.bind (run row27686Orientation.signs 25 0x409898b6807387a1967184719741973140318621984096b884a782738173807398539543914387a154a1a471437170317621) = box27686_22_gram932_run0 :=
  box27686_22_gram932_run0_eq

def box27686_22_gram932 : Tree 12 := .close 25 0x409898b6807387a1967184719741973140318621984096b884a782738173807398539543914387a154a1a471437170317621
private theorem box27686_22_gram932_checked : box27686_22_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram931_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram932_run (by decide +kernel)

private def box27686_22_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram931_right.bind (run row27686Orientation.signs 29 0x63a8a3b6b3a6ba866375a6737563a6537632a3715371a321732163212130321063b8b375617575a3b783a273217387a175a18671a37153717621))).map Grid.toRows)
private def box27686_22_gram933_run0 : Option (Grid 12) := box27686_22_gram933_run0Rows.map Grid.ofRows
private theorem box27686_22_gram933_run0_eq : (box27686_22_gram931_right.bind (run row27686Orientation.signs 29 0x63a8a3b6b3a6ba866375a6737563a6537632a3715371a321732163212130321063b8b375617575a3b783a273217387a175a18671a37153717621)) = box27686_22_gram933_run0 := by decide +kernel

private theorem box27686_22_gram933_run : box27686_22_gram931_right.bind (run row27686Orientation.signs 29 0x63a8a3b6b3a6ba866375a6737563a6537632a3715371a321732163212130321063b8b375617575a3b783a273217387a175a18671a37153717621) = box27686_22_gram933_run0 :=
  box27686_22_gram933_run0_eq

def box27686_22_gram933 : Tree 12 := .close 29 0x63a8a3b6b3a6ba866375a6737563a6537632a3715371a321732163212130321063b8b375617575a3b783a273217387a175a18671a37153717621
private theorem box27686_22_gram933_checked : box27686_22_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram931_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram933_run (by decide +kernel)

def box27686_22_gram931 : Tree 12 := .split 48 0xb5868573817387a185a186218273817387a18261817387a1817387a1817387a1817387a1817387a1817387a1817387a19540817387a1503161a5817387a153714031a621862143a761a5a2738273817387a175a154a1a471a3719541a6219140 1 7 (-37667416518007) box27686_22_gram932 box27686_22_gram933
private theorem box27686_22_gram931_checked : box27686_22_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram929_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram931_run box27686_22_gram931_left_eq box27686_22_gram931_right_eq box27686_22_gram932_checked box27686_22_gram933_checked

def box27686_22_gram929 : Tree 12 := .split 54 0x61a5817387a1817387a1321081732173713287a12130321081732173713287a1a62121303210a27381732173713287a1547140312130321043a781732173713287a1a471a3712130321021737132213032102130321021732130321021303210217361522130321052732173 1 10 (105357406632722) box27686_22_gram930 box27686_22_gram931
private theorem box27686_22_gram929_checked : box27686_22_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram928_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram929_run box27686_22_gram929_left_eq box27686_22_gram929_right_eq box27686_22_gram930_checked box27686_22_gram931_checked

private def box27686_22_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram928_right.bind (run row27686Orientation.signs 32 0x61a5817387a1a62161a5817387a1a62161a5817387a1a6212130321061a5817387a1a62161a5a2738173217387a1a6212130321061a58173217387a1a62121303210a2738173217387a1213032108173217387a121303210817387a18173217376a287a121303210a2738173615287a12130321052732173a371))).map Grid.toRows)
private def box27686_22_gram934_run0 : Option (Grid 12) := box27686_22_gram934_run0Rows.map Grid.ofRows
private theorem box27686_22_gram934_run0_eq : (box27686_22_gram928_right.bind (run row27686Orientation.signs 32 0x61a5817387a1a62161a5817387a1a62161a5817387a1a6212130321061a5817387a1a62161a5a2738173217387a1a6212130321061a58173217387a1a62121303210a2738173217387a1213032108173217387a121303210817387a18173217376a287a121303210a2738173615287a12130321052732173a371)) = box27686_22_gram934_run0 := by decide +kernel

private def box27686_22_gram934_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram934_run0.bind (run row27686Orientation.signs 29 0x61a5817387a1a62161a5817387a1a62161a5817387a1a6212130321061a5817387a1a62161a5a2738173217387a1a6212130321061a581732173))).map Grid.toRows)
private def box27686_22_gram934_run32 : Option (Grid 12) := box27686_22_gram934_run32Rows.map Grid.ofRows
private theorem box27686_22_gram934_run32_eq : (box27686_22_gram934_run0.bind (run row27686Orientation.signs 29 0x61a5817387a1a62161a5817387a1a62161a5817387a1a6212130321061a5817387a1a62161a5a2738173217387a1a6212130321061a581732173)) = box27686_22_gram934_run32 := by decide +kernel

private theorem box27686_22_gram934_run : box27686_22_gram928_right.bind (run row27686Orientation.signs 61 0x61a5817387a1a62161a5817387a1a62161a5817387a1a6212130321061a5817387a1a62161a5a2738173217387a1a6212130321061a58173217387a1a62121303210a2738173217387a1213032108173217387a121303210817387a18173217376a287a121303210a2738173615287a12130321052732173a371) = box27686_22_gram934_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x61a5817387a1a62161a5817387a1a62161a5817387a1a6212130321061a5817387a1a62161a5a2738173217387a1a6212130321061a58173217387a1a62121303210a2738173217387a1213032108173217387a121303210817387a18173217376a287a121303210a2738173615287a12130321052732173a371 box27686_22_gram934_run0_eq (box27686_22_gram934_run32_eq)

private def box27686_22_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram934_run32 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram934_left : Option (Grid 12) := box27686_22_gram934_leftRows.map Grid.ofRows
private theorem box27686_22_gram934_left_eq : splitChild? row27686Orientation.signs box27686_22_gram934_run32 0 0 1 7 (-36904747009045) false = box27686_22_gram934_left := by decide +kernel

private def box27686_22_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram934_run32 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram934_right : Option (Grid 12) := box27686_22_gram934_rightRows.map Grid.ofRows
private theorem box27686_22_gram934_right_eq : splitChild? row27686Orientation.signs box27686_22_gram934_run32 0 0 1 7 (-36904747009045) true = box27686_22_gram934_right := by decide +kernel

private def box27686_22_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram934_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a58273817387a196719731a621862176219840914096b861a58493827381738073843287a142314031a6218621984061a58473827381738073914387a1847143714031a62143a761a5a273817387a1a471a37143717031a621))).map Grid.toRows)
private def box27686_22_gram935_run0 : Option (Grid 12) := box27686_22_gram935_run0Rows.map Grid.ofRows
private theorem box27686_22_gram935_run0_eq : (box27686_22_gram934_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a58273817387a196719731a621862176219840914096b861a58493827381738073843287a142314031a6218621984061a58473827381738073914387a1847143714031a62143a761a5a273817387a1a471a37143717031a621)) = box27686_22_gram935_run0 := by decide +kernel

private def box27686_22_gram935_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram935_run0.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b661a58273817387a196719731a621862176219840914096b861a5))).map Grid.toRows)
private def box27686_22_gram935_run32 : Option (Grid 12) := box27686_22_gram935_run32Rows.map Grid.ofRows
private theorem box27686_22_gram935_run32_eq : (box27686_22_gram935_run0.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b661a58273817387a196719731a621862176219840914096b861a5)) = box27686_22_gram935_run32 := by decide +kernel

private theorem box27686_22_gram935_run : box27686_22_gram934_left.bind (run row27686Orientation.signs 51 0x81628132826186b996b898b661a58273817387a196719731a621862176219840914096b861a58493827381738073843287a142314031a6218621984061a58473827381738073914387a1847143714031a62143a761a5a273817387a1a471a37143717031a621) = box27686_22_gram935_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x81628132826186b996b898b661a58273817387a196719731a621862176219840914096b861a58493827381738073843287a142314031a6218621984061a58473827381738073914387a1847143714031a62143a761a5a273817387a1a471a37143717031a621 box27686_22_gram935_run0_eq (box27686_22_gram935_run32_eq)

def box27686_22_gram935 : Tree 12 := .close 51 0x81628132826186b996b898b661a58273817387a196719731a621862176219840914096b861a58493827381738073843287a142314031a6218621984061a58473827381738073914387a1847143714031a62143a761a5a273817387a1a471a37143717031a621
private theorem box27686_22_gram935_checked : box27686_22_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram934_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram935_run (by decide +kernel)

private def box27686_22_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram934_right.bind (run row27686Orientation.signs 32 0xb586817387a18671857161a5817387a13210817387a1a62176212130321061a5a2738173217387a1a621213032108173217387a1817387a1213032108173217387a1213032108173217387a175a1a3715371))).map Grid.toRows)
private def box27686_22_gram936_run0 : Option (Grid 12) := box27686_22_gram936_run0Rows.map Grid.ofRows
private theorem box27686_22_gram936_run0_eq : (box27686_22_gram934_right.bind (run row27686Orientation.signs 32 0xb586817387a18671857161a5817387a13210817387a1a62176212130321061a5a2738173217387a1a621213032108173217387a1817387a1213032108173217387a1213032108173217387a175a1a3715371)) = box27686_22_gram936_run0 := by decide +kernel

private def box27686_22_gram936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram936_run0.bind (run row27686Orientation.signs 9 0xb586817387a18671857161a5817387a13210))).map Grid.toRows)
private def box27686_22_gram936_run32 : Option (Grid 12) := box27686_22_gram936_run32Rows.map Grid.ofRows
private theorem box27686_22_gram936_run32_eq : (box27686_22_gram936_run0.bind (run row27686Orientation.signs 9 0xb586817387a18671857161a5817387a13210)) = box27686_22_gram936_run32 := by decide +kernel

private theorem box27686_22_gram936_run : box27686_22_gram934_right.bind (run row27686Orientation.signs 41 0xb586817387a18671857161a5817387a13210817387a1a62176212130321061a5a2738173217387a1a621213032108173217387a1817387a1213032108173217387a1213032108173217387a175a1a3715371) = box27686_22_gram936_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xb586817387a18671857161a5817387a13210817387a1a62176212130321061a5a2738173217387a1a621213032108173217387a1817387a1213032108173217387a1213032108173217387a175a1a3715371 box27686_22_gram936_run0_eq (box27686_22_gram936_run32_eq)

private def box27686_22_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram936_run32 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram936_left : Option (Grid 12) := box27686_22_gram936_leftRows.map Grid.ofRows
private theorem box27686_22_gram936_left_eq : splitChild? row27686Orientation.signs box27686_22_gram936_run32 0 0 1 10 (105357406632722) false = box27686_22_gram936_left := by decide +kernel

private def box27686_22_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram936_run32 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram936_right : Option (Grid 12) := box27686_22_gram936_rightRows.map Grid.ofRows
private theorem box27686_22_gram936_right_eq : splitChild? row27686Orientation.signs box27686_22_gram936_run32 0 0 1 10 (105357406632722) true = box27686_22_gram936_right := by decide +kernel

private def box27686_22_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram936_left.bind (run row27686Orientation.signs 20 0x52868576857382735273763287a1867163715371762163a861a56175817387a175a1a681a371a621))).map Grid.toRows)
private def box27686_22_gram937_run0 : Option (Grid 12) := box27686_22_gram937_run0Rows.map Grid.ofRows
private theorem box27686_22_gram937_run0_eq : (box27686_22_gram936_left.bind (run row27686Orientation.signs 20 0x52868576857382735273763287a1867163715371762163a861a56175817387a175a1a681a371a621)) = box27686_22_gram937_run0 := by decide +kernel

private theorem box27686_22_gram937_run : box27686_22_gram936_left.bind (run row27686Orientation.signs 20 0x52868576857382735273763287a1867163715371762163a861a56175817387a175a1a681a371a621) = box27686_22_gram937_run0 :=
  box27686_22_gram937_run0_eq

def box27686_22_gram937 : Tree 12 := .close 20 0x52868576857382735273763287a1867163715371762163a861a56175817387a175a1a681a371a621
private theorem box27686_22_gram937_checked : box27686_22_gram937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram936_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram937_run (by decide +kernel)

private def box27686_22_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram936_right.bind (run row27686Orientation.signs 14 0x63b8b3766375b783763286716371537163b8b3756175b78387a175a1))).map Grid.toRows)
private def box27686_22_gram938_run0 : Option (Grid 12) := box27686_22_gram938_run0Rows.map Grid.ofRows
private theorem box27686_22_gram938_run0_eq : (box27686_22_gram936_right.bind (run row27686Orientation.signs 14 0x63b8b3766375b783763286716371537163b8b3756175b78387a175a1)) = box27686_22_gram938_run0 := by decide +kernel

private theorem box27686_22_gram938_run : box27686_22_gram936_right.bind (run row27686Orientation.signs 14 0x63b8b3766375b783763286716371537163b8b3756175b78387a175a1) = box27686_22_gram938_run0 :=
  box27686_22_gram938_run0_eq

def box27686_22_gram938 : Tree 12 := .close 14 0x63b8b3766375b783763286716371537163b8b3756175b78387a175a1
private theorem box27686_22_gram938_checked : box27686_22_gram938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram936_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram938_run (by decide +kernel)

def box27686_22_gram936 : Tree 12 := .split 41 0xb586817387a18671857161a5817387a13210817387a1a62176212130321061a5a2738173217387a1a621213032108173217387a1817387a1213032108173217387a1213032108173217387a175a1a3715371 1 10 (105357406632722) box27686_22_gram937 box27686_22_gram938
private theorem box27686_22_gram936_checked : box27686_22_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram934_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram936_run box27686_22_gram936_left_eq box27686_22_gram936_right_eq box27686_22_gram937_checked box27686_22_gram938_checked

def box27686_22_gram934 : Tree 12 := .split 61 0x61a5817387a1a62161a5817387a1a62161a5817387a1a6212130321061a5817387a1a62161a5a2738173217387a1a6212130321061a58173217387a1a62121303210a2738173217387a1213032108173217387a121303210817387a18173217376a287a121303210a2738173615287a12130321052732173a371 1 7 (-36904747009045) box27686_22_gram935 box27686_22_gram936
private theorem box27686_22_gram934_checked : box27686_22_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram928_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram934_run box27686_22_gram934_left_eq box27686_22_gram934_right_eq box27686_22_gram935_checked box27686_22_gram936_checked

def box27686_22_gram928 : Tree 12 := .split 5 0x5371321087a375a1a371 3 7 (30273693016142) box27686_22_gram929 box27686_22_gram934
private theorem box27686_22_gram928_checked : box27686_22_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram922_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram928_run box27686_22_gram928_left_eq box27686_22_gram928_right_eq box27686_22_gram929_checked box27686_22_gram934_checked

def box27686_22_gram922 : Tree 12 := .split 4 0x2173321021732130 1 10 (93948630028776) box27686_22_gram923 box27686_22_gram928
theorem box27686_22_gram922_checked : box27686_22_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram906_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram922_run box27686_22_gram922_left_eq box27686_22_gram922_right_eq box27686_22_gram923_checked box27686_22_gram928_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
