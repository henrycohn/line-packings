module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1544_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_19_gram1556_run0 : Option (Grid 12) := box27686_19_gram1556_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1556_run0_eq : (box27686_19_gram1544_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_19_gram1556_run0 := by decide +kernel

private theorem box27686_19_gram1556_run : box27686_19_gram1544_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_19_gram1556_run0 :=
  box27686_19_gram1556_run0_eq

private def box27686_19_gram1556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1556_run0 0 0 1 7 (-35337628032461) false).map Grid.toRows)
private def box27686_19_gram1556_left : Option (Grid 12) := box27686_19_gram1556_leftRows.map Grid.ofRows
private theorem box27686_19_gram1556_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1556_run0 0 0 1 7 (-35337628032461) false = box27686_19_gram1556_left := by decide +kernel

private def box27686_19_gram1556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1556_run0 0 0 1 7 (-35337628032461) true).map Grid.toRows)
private def box27686_19_gram1556_right : Option (Grid 12) := box27686_19_gram1556_rightRows.map Grid.ofRows
private theorem box27686_19_gram1556_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1556_run0 0 0 1 7 (-35337628032461) true = box27686_19_gram1556_right := by decide +kernel

private def box27686_19_gram1557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1556_left.bind (run row27686Orientation.signs 9 0x5371403132709143a072607275a143717031))).map Grid.toRows)
private def box27686_19_gram1557_run0 : Option (Grid 12) := box27686_19_gram1557_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1557_run0_eq : (box27686_19_gram1556_left.bind (run row27686Orientation.signs 9 0x5371403132709143a072607275a143717031)) = box27686_19_gram1557_run0 := by decide +kernel

private theorem box27686_19_gram1557_run : box27686_19_gram1556_left.bind (run row27686Orientation.signs 9 0x5371403132709143a072607275a143717031) = box27686_19_gram1557_run0 :=
  box27686_19_gram1557_run0_eq

private def box27686_19_gram1557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1557_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1557_left : Option (Grid 12) := box27686_19_gram1557_leftRows.map Grid.ofRows
private theorem box27686_19_gram1557_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1557_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1557_left := by decide +kernel

private def box27686_19_gram1557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1557_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1557_right : Option (Grid 12) := box27686_19_gram1557_rightRows.map Grid.ofRows
private theorem box27686_19_gram1557_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1557_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1557_right := by decide +kernel

private def box27686_19_gram1558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1557_left.bind (run row27686Orientation.signs 5 0x547187a375a1a471a371))).map Grid.toRows)
private def box27686_19_gram1558_run0 : Option (Grid 12) := box27686_19_gram1558_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1558_run0_eq : (box27686_19_gram1557_left.bind (run row27686Orientation.signs 5 0x547187a375a1a471a371)) = box27686_19_gram1558_run0 := by decide +kernel

private theorem box27686_19_gram1558_run : box27686_19_gram1557_left.bind (run row27686Orientation.signs 5 0x547187a375a1a471a371) = box27686_19_gram1558_run0 :=
  box27686_19_gram1558_run0_eq

private def box27686_19_gram1558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1558_run0 0 0 3 7 (82590452853486) false).map Grid.toRows)
private def box27686_19_gram1558_left : Option (Grid 12) := box27686_19_gram1558_leftRows.map Grid.ofRows
private theorem box27686_19_gram1558_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1558_run0 0 0 3 7 (82590452853486) false = box27686_19_gram1558_left := by decide +kernel

private def box27686_19_gram1558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1558_run0 0 0 3 7 (82590452853486) true).map Grid.toRows)
private def box27686_19_gram1558_right : Option (Grid 12) := box27686_19_gram1558_rightRows.map Grid.ofRows
private theorem box27686_19_gram1558_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1558_run0 0 0 3 7 (82590452853486) true = box27686_19_gram1558_right := by decide +kernel

private def box27686_19_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1558_left.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175827387a1967195719541973186217621984061a584938193827321738073a65376539143635287a1403198a084a03270a940632043a787a384935273a0738073a072a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram1559_run0 : Option (Grid 12) := box27686_19_gram1559_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1559_run0_eq : (box27686_19_gram1558_left.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175827387a1967195719541973186217621984061a584938193827321738073a65376539143635287a1403198a084a03270a940632043a787a384935273a0738073a072a3715371437170313270)) = box27686_19_gram1559_run0 := by decide +kernel

private def box27686_19_gram1559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1559_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b696756175827387a19671957195419731))).map Grid.toRows)
private def box27686_19_gram1559_run32 : Option (Grid 12) := box27686_19_gram1559_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1559_run32_eq : (box27686_19_gram1559_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b696756175827387a19671957195419731)) = box27686_19_gram1559_run32 := by decide +kernel

private theorem box27686_19_gram1559_run : box27686_19_gram1558_left.bind (run row27686Orientation.signs 44 0x826186b996b898b696756175827387a1967195719541973186217621984061a584938193827321738073a65376539143635287a1403198a084a03270a940632043a787a384935273a0738073a072a3715371437170313270) = box27686_19_gram1559_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x826186b996b898b696756175827387a1967195719541973186217621984061a584938193827321738073a65376539143635287a1403198a084a03270a940632043a787a384935273a0738073a072a3715371437170313270 box27686_19_gram1559_run0_eq (box27686_19_gram1559_run32_eq)

def box27686_19_gram1559 : Tree 12 := .close 44 0x826186b996b898b696756175827387a1967195719541973186217621984061a584938193827321738073a65376539143635287a1403198a084a03270a940632043a787a384935273a0738073a072a3715371437170313270
private theorem box27686_19_gram1559_checked : box27686_19_gram1559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1558_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1559_run (by decide +kernel)

private def box27686_19_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1558_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b89675617598a3975396719571954186217621a940984061a58493819397838273217380739753a6537653914363529541403198a084a03270a940632043a787a384935273a0738073a0726072a371537170313270))).map Grid.toRows)
private def box27686_19_gram1560_run0 : Option (Grid 12) := box27686_19_gram1560_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1560_run0_eq : (box27686_19_gram1558_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b89675617598a3975396719571954186217621a940984061a58493819397838273217380739753a6537653914363529541403198a084a03270a940632043a787a384935273a0738073a0726072a371537170313270)) = box27686_19_gram1560_run0 := by decide +kernel

private def box27686_19_gram1560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1560_run0.bind (run row27686Orientation.signs 19 0x608280726072768160818261862186b996b89675617598a3975396719571954186217621a940))).map Grid.toRows)
private def box27686_19_gram1560_run32 : Option (Grid 12) := box27686_19_gram1560_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1560_run32_eq : (box27686_19_gram1560_run0.bind (run row27686Orientation.signs 19 0x608280726072768160818261862186b996b89675617598a3975396719571954186217621a940)) = box27686_19_gram1560_run32 := by decide +kernel

private theorem box27686_19_gram1560_run : box27686_19_gram1558_right.bind (run row27686Orientation.signs 51 0x608280726072768160818261862186b996b89675617598a3975396719571954186217621a940984061a58493819397838273217380739753a6537653914363529541403198a084a03270a940632043a787a384935273a0738073a0726072a371537170313270) = box27686_19_gram1560_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x608280726072768160818261862186b996b89675617598a3975396719571954186217621a940984061a58493819397838273217380739753a6537653914363529541403198a084a03270a940632043a787a384935273a0738073a0726072a371537170313270 box27686_19_gram1560_run0_eq (box27686_19_gram1560_run32_eq)

def box27686_19_gram1560 : Tree 12 := .close 51 0x608280726072768160818261862186b996b89675617598a3975396719571954186217621a940984061a58493819397838273217380739753a6537653914363529541403198a084a03270a940632043a787a384935273a0738073a0726072a371537170313270
private theorem box27686_19_gram1560_checked : box27686_19_gram1560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1558_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1560_run (by decide +kernel)

def box27686_19_gram1558 : Tree 12 := .split 5 0x547187a375a1a471a371 3 7 (82590452853486) box27686_19_gram1559 box27686_19_gram1560
private theorem box27686_19_gram1558_checked : box27686_19_gram1558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1557_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1558_run box27686_19_gram1558_left_eq box27686_19_gram1558_right_eq box27686_19_gram1559_checked box27686_19_gram1560_checked

private def box27686_19_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1557_right.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b898b696718621762186b996b898b6617582a381932173967182618621762198a032a082a721a7617582a3a2732173807387a1762132a021a761a58193a2732173a62198a032a0a940974021a761a5a273217380739753a65376536352a05170519541503132a06320a27382735273a07354715371705132a032a787a3a273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_19_gram1561_run0 : Option (Grid 12) := box27686_19_gram1561_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1561_run0_eq : (box27686_19_gram1557_right.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b898b696718621762186b996b898b6617582a381932173967182618621762198a032a082a721a7617582a3a2732173807387a1762132a021a761a58193a2732173a62198a032a0a940974021a761a5a273217380739753a65376536352a05170519541503132a06320a27382735273a07354715371705132a032a787a3a273a073507387a175a1a471a371)) = box27686_19_gram1561_run0 := by decide +kernel

private def box27686_19_gram1561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1561_run0.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b898b696718621762186b996b898b6617582a381932173967182618621762198a032a082a721a7617582a3a2732173807387a1762132a021a761a58193a2732173a62198a032a0a9409740))).map Grid.toRows)
private def box27686_19_gram1561_run32 : Option (Grid 12) := box27686_19_gram1561_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1561_run32_eq : (box27686_19_gram1561_run0.bind (run row27686Orientation.signs 32 0x71a3a382826186b996b898b696718621762186b996b898b6617582a381932173967182618621762198a032a082a721a7617582a3a2732173807387a1762132a021a761a58193a2732173a62198a032a0a9409740)) = box27686_19_gram1561_run32 := by decide +kernel

private def box27686_19_gram1561_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1561_run32.bind (run row27686Orientation.signs 10 0x71a3a382826186b996b898b696718621762186b9))).map Grid.toRows)
private def box27686_19_gram1561_run64 : Option (Grid 12) := box27686_19_gram1561_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1561_run64_eq : (box27686_19_gram1561_run32.bind (run row27686Orientation.signs 10 0x71a3a382826186b996b898b696718621762186b9)) = box27686_19_gram1561_run64 := by decide +kernel

private theorem box27686_19_gram1561_run : box27686_19_gram1557_right.bind (run row27686Orientation.signs 74 0x71a3a382826186b996b898b696718621762186b996b898b6617582a381932173967182618621762198a032a082a721a7617582a3a2732173807387a1762132a021a761a58193a2732173a62198a032a0a940974021a761a5a273217380739753a65376536352a05170519541503132a06320a27382735273a07354715371705132a032a787a3a273a073507387a175a1a471a371) = box27686_19_gram1561_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x71a3a382826186b996b898b696718621762186b996b898b6617582a381932173967182618621762198a032a082a721a7617582a3a2732173807387a1762132a021a761a58193a2732173a62198a032a0a940974021a761a5a273217380739753a65376536352a05170519541503132a06320a27382735273a07354715371705132a032a787a3a273a073507387a175a1a471a371 box27686_19_gram1561_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x71a3a382826186b996b898b696718621762186b996b898b6617582a381932173967182618621762198a032a082a721a7617582a3a2732173807387a1762132a021a761a58193a2732173a62198a032a0a9409740 box27686_19_gram1561_run32_eq (box27686_19_gram1561_run64_eq))

def box27686_19_gram1561 : Tree 12 := .close 74 0x71a3a382826186b996b898b696718621762186b996b898b6617582a381932173967182618621762198a032a082a721a7617582a3a2732173807387a1762132a021a761a58193a2732173a62198a032a0a940974021a761a5a273217380739753a65376536352a05170519541503132a06320a27382735273a07354715371705132a032a787a3a273a073507387a175a1a471a371
private theorem box27686_19_gram1561_checked : box27686_19_gram1561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1557_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1561_run (by decide +kernel)

def box27686_19_gram1557 : Tree 12 := .split 9 0x5371403132709143a072607275a143717031 1 10 (127148088925996) box27686_19_gram1558 box27686_19_gram1561
private theorem box27686_19_gram1557_checked : box27686_19_gram1557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1556_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1557_run box27686_19_gram1557_left_eq box27686_19_gram1557_right_eq box27686_19_gram1558_checked box27686_19_gram1561_checked

private def box27686_19_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1556_right.bind (run row27686Orientation.signs 24 0x7653635232a06320a2735273217332a0a273914353714031327043a7a974a073a072607275a15471a371437176517031))).map Grid.toRows)
private def box27686_19_gram1562_run0 : Option (Grid 12) := box27686_19_gram1562_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1562_run0_eq : (box27686_19_gram1556_right.bind (run row27686Orientation.signs 24 0x7653635232a06320a2735273217332a0a273914353714031327043a7a974a073a072607275a15471a371437176517031)) = box27686_19_gram1562_run0 := by decide +kernel

private theorem box27686_19_gram1562_run : box27686_19_gram1556_right.bind (run row27686Orientation.signs 24 0x7653635232a06320a2735273217332a0a273914353714031327043a7a974a073a072607275a15471a371437176517031) = box27686_19_gram1562_run0 :=
  box27686_19_gram1562_run0_eq

private def box27686_19_gram1562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1562_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1562_left : Option (Grid 12) := box27686_19_gram1562_leftRows.map Grid.ofRows
private theorem box27686_19_gram1562_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1562_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1562_left := by decide +kernel

private def box27686_19_gram1562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1562_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1562_right : Option (Grid 12) := box27686_19_gram1562_rightRows.map Grid.ofRows
private theorem box27686_19_gram1562_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1562_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1562_right := by decide +kernel

private def box27686_19_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1562_left.bind (run row27686Orientation.signs 32 0x8671762198a032a021a76175a2738173807387a19671762121a761758173217387a1762132a061a59753a6537653635253719541a94087a3a2735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_19_gram1563_run0 : Option (Grid 12) := box27686_19_gram1563_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1563_run0_eq : (box27686_19_gram1562_left.bind (run row27686Orientation.signs 32 0x8671762198a032a021a76175a2738173807387a19671762121a761758173217387a1762132a061a59753a6537653635253719541a94087a3a2735273a07375a154a1a471a371)) = box27686_19_gram1563_run0 := by decide +kernel

private def box27686_19_gram1563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1563_run0.bind (run row27686Orientation.signs 3 0x8671762198a0))).map Grid.toRows)
private def box27686_19_gram1563_run32 : Option (Grid 12) := box27686_19_gram1563_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1563_run32_eq : (box27686_19_gram1563_run0.bind (run row27686Orientation.signs 3 0x8671762198a0)) = box27686_19_gram1563_run32 := by decide +kernel

private theorem box27686_19_gram1563_run : box27686_19_gram1562_left.bind (run row27686Orientation.signs 35 0x8671762198a032a021a76175a2738173807387a19671762121a761758173217387a1762132a061a59753a6537653635253719541a94087a3a2735273a07375a154a1a471a371) = box27686_19_gram1563_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x8671762198a032a021a76175a2738173807387a19671762121a761758173217387a1762132a061a59753a6537653635253719541a94087a3a2735273a07375a154a1a471a371 box27686_19_gram1563_run0_eq (box27686_19_gram1563_run32_eq)

private def box27686_19_gram1563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1563_run32 0 0 3 7 (82590452853486) false).map Grid.toRows)
private def box27686_19_gram1563_left : Option (Grid 12) := box27686_19_gram1563_leftRows.map Grid.ofRows
private theorem box27686_19_gram1563_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1563_run32 0 0 3 7 (82590452853486) false = box27686_19_gram1563_left := by decide +kernel

private def box27686_19_gram1563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1563_run32 0 0 3 7 (82590452853486) true).map Grid.toRows)
private def box27686_19_gram1563_right : Option (Grid 12) := box27686_19_gram1563_rightRows.map Grid.ofRows
private theorem box27686_19_gram1563_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1563_run32 0 0 3 7 (82590452853486) true = box27686_19_gram1563_right := by decide +kernel

private def box27686_19_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1563_left.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b821a798b696756175a2738273817321738671762198a032a0a940974096b898b6967587a3a27381732173a07380739753a072a371537197317031))).map Grid.toRows)
private def box27686_19_gram1564_run0 : Option (Grid 12) := box27686_19_gram1564_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1564_run0_eq : (box27686_19_gram1563_left.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b821a798b696756175a2738273817321738671762198a032a0a940974096b898b6967587a3a27381732173a07380739753a072a371537197317031)) = box27686_19_gram1564_run0 := by decide +kernel

private def box27686_19_gram1564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1564_run0.bind (run row27686Orientation.signs 3 0x816281328261))).map Grid.toRows)
private def box27686_19_gram1564_run32 : Option (Grid 12) := box27686_19_gram1564_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1564_run32_eq : (box27686_19_gram1564_run0.bind (run row27686Orientation.signs 3 0x816281328261)) = box27686_19_gram1564_run32 := by decide +kernel

private theorem box27686_19_gram1564_run : box27686_19_gram1563_left.bind (run row27686Orientation.signs 35 0x81628132826132a086b996b821a798b696756175a2738273817321738671762198a032a0a940974096b898b6967587a3a27381732173a07380739753a072a371537197317031) = box27686_19_gram1564_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x81628132826132a086b996b821a798b696756175a2738273817321738671762198a032a0a940974096b898b6967587a3a27381732173a07380739753a072a371537197317031 box27686_19_gram1564_run0_eq (box27686_19_gram1564_run32_eq)

def box27686_19_gram1564 : Tree 12 := .close 35 0x81628132826132a086b996b821a798b696756175a2738273817321738671762198a032a0a940974096b898b6967587a3a27381732173a07380739753a072a371537197317031
private theorem box27686_19_gram1564_checked : box27686_19_gram1564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1563_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1564_run (by decide +kernel)

private def box27686_19_gram1565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1563_right.bind (run row27686Orientation.signs 22 0x63b996b8b39898b696756375975386719541762198a0a940213032a787a3a07380739143a072a37143717031))).map Grid.toRows)
private def box27686_19_gram1565_run0 : Option (Grid 12) := box27686_19_gram1565_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1565_run0_eq : (box27686_19_gram1563_right.bind (run row27686Orientation.signs 22 0x63b996b8b39898b696756375975386719541762198a0a940213032a787a3a07380739143a072a37143717031)) = box27686_19_gram1565_run0 := by decide +kernel

private theorem box27686_19_gram1565_run : box27686_19_gram1563_right.bind (run row27686Orientation.signs 22 0x63b996b8b39898b696756375975386719541762198a0a940213032a787a3a07380739143a072a37143717031) = box27686_19_gram1565_run0 :=
  box27686_19_gram1565_run0_eq

def box27686_19_gram1565 : Tree 12 := .close 22 0x63b996b8b39898b696756375975386719541762198a0a940213032a787a3a07380739143a072a37143717031
private theorem box27686_19_gram1565_checked : box27686_19_gram1565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1563_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1565_run (by decide +kernel)

def box27686_19_gram1563 : Tree 12 := .split 35 0x8671762198a032a021a76175a2738173807387a19671762121a761758173217387a1762132a061a59753a6537653635253719541a94087a3a2735273a07375a154a1a471a371 3 7 (82590452853486) box27686_19_gram1564 box27686_19_gram1565
private theorem box27686_19_gram1563_checked : box27686_19_gram1563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1562_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1563_run box27686_19_gram1563_left_eq box27686_19_gram1563_right_eq box27686_19_gram1564_checked box27686_19_gram1565_checked

private def box27686_19_gram1566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1562_right.bind (run row27686Orientation.signs 32 0x96b898b686a5967585a38573a372a6717621a321984097402130321084a721a7617587a380a3a27380739753a37285715371a27195414031762132a02130321043a732a721a761a5a273a073a65387a175a154a1a371))).map Grid.toRows)
private def box27686_19_gram1566_run0 : Option (Grid 12) := box27686_19_gram1566_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1566_run0_eq : (box27686_19_gram1562_right.bind (run row27686Orientation.signs 32 0x96b898b686a5967585a38573a372a6717621a321984097402130321084a721a7617587a380a3a27380739753a37285715371a27195414031762132a02130321043a732a721a761a5a273a073a65387a175a154a1a371)) = box27686_19_gram1566_run0 := by decide +kernel

private def box27686_19_gram1566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1566_run0.bind (run row27686Orientation.signs 11 0x96b898b686a5967585a38573a372a6717621a3219840))).map Grid.toRows)
private def box27686_19_gram1566_run32 : Option (Grid 12) := box27686_19_gram1566_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1566_run32_eq : (box27686_19_gram1566_run0.bind (run row27686Orientation.signs 11 0x96b898b686a5967585a38573a372a6717621a3219840)) = box27686_19_gram1566_run32 := by decide +kernel

private theorem box27686_19_gram1566_run : box27686_19_gram1562_right.bind (run row27686Orientation.signs 43 0x96b898b686a5967585a38573a372a6717621a321984097402130321084a721a7617587a380a3a27380739753a37285715371a27195414031762132a02130321043a732a721a761a5a273a073a65387a175a154a1a371) = box27686_19_gram1566_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b686a5967585a38573a372a6717621a321984097402130321084a721a7617587a380a3a27380739753a37285715371a27195414031762132a02130321043a732a721a761a5a273a073a65387a175a154a1a371 box27686_19_gram1566_run0_eq (box27686_19_gram1566_run32_eq)

def box27686_19_gram1566 : Tree 12 := .close 43 0x96b898b686a5967585a38573a372a6717621a321984097402130321084a721a7617587a380a3a27380739753a37285715371a27195414031762132a02130321043a732a721a761a5a273a073a65387a175a154a1a371
private theorem box27686_19_gram1566_checked : box27686_19_gram1566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1562_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1566_run (by decide +kernel)

def box27686_19_gram1562 : Tree 12 := .split 24 0x7653635232a06320a2735273217332a0a273914353714031327043a7a974a073a072607275a15471a371437176517031 1 10 (127148088925996) box27686_19_gram1563 box27686_19_gram1566
private theorem box27686_19_gram1562_checked : box27686_19_gram1562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1556_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1562_run box27686_19_gram1562_left_eq box27686_19_gram1562_right_eq box27686_19_gram1563_checked box27686_19_gram1566_checked

def box27686_19_gram1556 : Tree 12 := .split 2 0x43a7a371 1 7 (-35337628032461) box27686_19_gram1557 box27686_19_gram1562
theorem box27686_19_gram1556_checked : box27686_19_gram1556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1544_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1556_run box27686_19_gram1556_left_eq box27686_19_gram1556_right_eq box27686_19_gram1557_checked box27686_19_gram1562_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
