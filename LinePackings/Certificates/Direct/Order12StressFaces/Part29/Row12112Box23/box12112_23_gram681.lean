module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram680_left.bind (run row12112Orientation.signs 5 0x50635162653261326032))).map Grid.toRows)
private def box12112_23_gram681_run0 : Option (Grid 12) := box12112_23_gram681_run0Rows.map Grid.ofRows
private theorem box12112_23_gram681_run0_eq : (box12112_23_gram680_left.bind (run row12112Orientation.signs 5 0x50635162653261326032)) = box12112_23_gram681_run0 := by decide +kernel

private theorem box12112_23_gram681_run : box12112_23_gram680_left.bind (run row12112Orientation.signs 5 0x50635162653261326032) = box12112_23_gram681_run0 :=
  box12112_23_gram681_run0_eq

private def box12112_23_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram681_run0 0 0 2 8 (-139903880076991) false).map Grid.toRows)
private def box12112_23_gram681_left : Option (Grid 12) := box12112_23_gram681_leftRows.map Grid.ofRows
private theorem box12112_23_gram681_left_eq : splitChild? row12112Orientation.signs box12112_23_gram681_run0 0 0 2 8 (-139903880076991) false = box12112_23_gram681_left := by decide +kernel

private def box12112_23_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram681_run0 0 0 2 8 (-139903880076991) true).map Grid.toRows)
private def box12112_23_gram681_right : Option (Grid 12) := box12112_23_gram681_rightRows.map Grid.ofRows
private theorem box12112_23_gram681_right_eq : splitChild? row12112Orientation.signs box12112_23_gram681_run0 0 0 2 8 (-139903880076991) true = box12112_23_gram681_right := by decide +kernel

private def box12112_23_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram681_left.bind (run row12112Orientation.signs 2 0xb1627283))).map Grid.toRows)
private def box12112_23_gram682_run0 : Option (Grid 12) := box12112_23_gram682_run0Rows.map Grid.ofRows
private theorem box12112_23_gram682_run0_eq : (box12112_23_gram681_left.bind (run row12112Orientation.signs 2 0xb1627283)) = box12112_23_gram682_run0 := by decide +kernel

private theorem box12112_23_gram682_run : box12112_23_gram681_left.bind (run row12112Orientation.signs 2 0xb1627283) = box12112_23_gram682_run0 :=
  box12112_23_gram682_run0_eq

private def box12112_23_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram682_run0 0 0 2 3 (64852635595347) false).map Grid.toRows)
private def box12112_23_gram682_left : Option (Grid 12) := box12112_23_gram682_leftRows.map Grid.ofRows
private theorem box12112_23_gram682_left_eq : splitChild? row12112Orientation.signs box12112_23_gram682_run0 0 0 2 3 (64852635595347) false = box12112_23_gram682_left := by decide +kernel

private def box12112_23_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram682_run0 0 0 2 3 (64852635595347) true).map Grid.toRows)
private def box12112_23_gram682_right : Option (Grid 12) := box12112_23_gram682_rightRows.map Grid.ofRows
private theorem box12112_23_gram682_right_eq : splitChild? row12112Orientation.signs box12112_23_gram682_run0 0 0 2 3 (64852635595347) true = box12112_23_gram682_right := by decide +kernel

private def box12112_23_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram682_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919271907172859183b263b372936270329271752172857521a1947283918371838673b263936290628152805281325132503292712130))).map Grid.toRows)
private def box12112_23_gram683_run0 : Option (Grid 12) := box12112_23_gram683_run0Rows.map Grid.ofRows
private theorem box12112_23_gram683_run0_eq : (box12112_23_gram682_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919271907172859183b263b372936270329271752172857521a1947283918371838673b263936290628152805281325132503292712130)) = box12112_23_gram683_run0 := by decide +kernel

private def box12112_23_gram683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram683_run0.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263))).map Grid.toRows)
private def box12112_23_gram683_run32 : Option (Grid 12) := box12112_23_gram683_run32Rows.map Grid.ofRows
private theorem box12112_23_gram683_run32_eq : (box12112_23_gram683_run0.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263)) = box12112_23_gram683_run32 := by decide +kernel

private theorem box12112_23_gram683_run : box12112_23_gram682_left.bind (run row12112Orientation.signs 46 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919271907172859183b263b372936270329271752172857521a1947283918371838673b263936290628152805281325132503292712130) = box12112_23_gram683_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919271907172859183b263b372936270329271752172857521a1947283918371838673b263936290628152805281325132503292712130 box12112_23_gram683_run0_eq (box12112_23_gram683_run32_eq)

private def box12112_23_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram683_run32 0 0 3 6 (30678468893283) false).map Grid.toRows)
private def box12112_23_gram683_left : Option (Grid 12) := box12112_23_gram683_leftRows.map Grid.ofRows
private theorem box12112_23_gram683_left_eq : splitChild? row12112Orientation.signs box12112_23_gram683_run32 0 0 3 6 (30678468893283) false = box12112_23_gram683_left := by decide +kernel

private def box12112_23_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram683_run32 0 0 3 6 (30678468893283) true).map Grid.toRows)
private def box12112_23_gram683_right : Option (Grid 12) := box12112_23_gram683_rightRows.map Grid.ofRows
private theorem box12112_23_gram683_right_eq : splitChild? row12112Orientation.signs box12112_23_gram683_run32 0 0 3 6 (30678468893283) true = box12112_23_gram683_right := by decide +kernel

private def box12112_23_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram683_left.bind (run row12112Orientation.signs 32 0x9461645154ba61949183b563b3729362b43264819271432186908490648042104296928690869183b263b3729362906290714031869064809286b2637063b3728491439190719031869076839183b26370639362906286327632653261326032))).map Grid.toRows)
private def box12112_23_gram684_run0 : Option (Grid 12) := box12112_23_gram684_run0Rows.map Grid.ofRows
private theorem box12112_23_gram684_run0_eq : (box12112_23_gram683_left.bind (run row12112Orientation.signs 32 0x9461645154ba61949183b563b3729362b43264819271432186908490648042104296928690869183b263b3729362906290714031869064809286b2637063b3728491439190719031869076839183b26370639362906286327632653261326032)) = box12112_23_gram684_run0 := by decide +kernel

private def box12112_23_gram684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram684_run0.bind (run row12112Orientation.signs 16 0x9461645154ba61949183b563b3729362b4326481927143218690849064804210))).map Grid.toRows)
private def box12112_23_gram684_run32 : Option (Grid 12) := box12112_23_gram684_run32Rows.map Grid.ofRows
private theorem box12112_23_gram684_run32_eq : (box12112_23_gram684_run0.bind (run row12112Orientation.signs 16 0x9461645154ba61949183b563b3729362b4326481927143218690849064804210)) = box12112_23_gram684_run32 := by decide +kernel

private theorem box12112_23_gram684_run : box12112_23_gram683_left.bind (run row12112Orientation.signs 48 0x9461645154ba61949183b563b3729362b43264819271432186908490648042104296928690869183b263b3729362906290714031869064809286b2637063b3728491439190719031869076839183b26370639362906286327632653261326032) = box12112_23_gram684_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x9461645154ba61949183b563b3729362b43264819271432186908490648042104296928690869183b263b3729362906290714031869064809286b2637063b3728491439190719031869076839183b26370639362906286327632653261326032 box12112_23_gram684_run0_eq (box12112_23_gram684_run32_eq)

def box12112_23_gram684 : Tree 12 := .close 48 0x9461645154ba61949183b563b3729362b43264819271432186908490648042104296928690869183b263b3729362906290714031869064809286b2637063b3728491439190719031869076839183b26370639362906286327632653261326032
private theorem box12112_23_gram684_checked : box12112_23_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram683_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram684_run (by decide +kernel)

private def box12112_23_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram683_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132a2b143214296b1a5b563b263b372a152b132a2b16451b321643054bab1a5b563b263b372b432b13243914031b321b1a5b563b263b372b1729362439192719183b263b3729362653261326032))).map Grid.toRows)
private def box12112_23_gram685_run0 : Option (Grid 12) := box12112_23_gram685_run0Rows.map Grid.ofRows
private theorem box12112_23_gram685_run0_eq : (box12112_23_gram683_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132a2b143214296b1a5b563b263b372a152b132a2b16451b321643054bab1a5b563b263b372b432b13243914031b321b1a5b563b263b372b1729362439192719183b263b3729362653261326032)) = box12112_23_gram685_run0 := by decide +kernel

private def box12112_23_gram685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram685_run0.bind (run row12112Orientation.signs 10 0xb1a4a152b432b132a2b143214296b1a5b563b263))).map Grid.toRows)
private def box12112_23_gram685_run32 : Option (Grid 12) := box12112_23_gram685_run32Rows.map Grid.ofRows
private theorem box12112_23_gram685_run32_eq : (box12112_23_gram685_run0.bind (run row12112Orientation.signs 10 0xb1a4a152b432b132a2b143214296b1a5b563b263)) = box12112_23_gram685_run32 := by decide +kernel

private theorem box12112_23_gram685_run : box12112_23_gram683_right.bind (run row12112Orientation.signs 42 0xb1a4a152b432b132a2b143214296b1a5b563b263b372a152b132a2b16451b321643054bab1a5b563b263b372b432b13243914031b321b1a5b563b263b372b1729362439192719183b263b3729362653261326032) = box12112_23_gram685_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a4a152b432b132a2b143214296b1a5b563b263b372a152b132a2b16451b321643054bab1a5b563b263b372b432b13243914031b321b1a5b563b263b372b1729362439192719183b263b3729362653261326032 box12112_23_gram685_run0_eq (box12112_23_gram685_run32_eq)

def box12112_23_gram685 : Tree 12 := .close 42 0xb1a4a152b432b132a2b143214296b1a5b563b263b372a152b132a2b16451b321643054bab1a5b563b263b372b432b13243914031b321b1a5b563b263b372b1729362439192719183b263b3729362653261326032
private theorem box12112_23_gram685_checked : box12112_23_gram685.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram683_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram685_run (by decide +kernel)

def box12112_23_gram683 : Tree 12 := .split 46 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919271907172859183b263b372936270329271752172857521a1947283918371838673b263936290628152805281325132503292712130 3 6 (30678468893283) box12112_23_gram684 box12112_23_gram685
private theorem box12112_23_gram683_checked : box12112_23_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram682_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram683_run box12112_23_gram683_left_eq box12112_23_gram683_right_eq box12112_23_gram684_checked box12112_23_gram685_checked

private def box12112_23_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram682_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram686_run0 : Option (Grid 12) := box12112_23_gram686_run0Rows.map Grid.ofRows
private theorem box12112_23_gram686_run0_eq : (box12112_23_gram682_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram686_run0 := by decide +kernel

private theorem box12112_23_gram686_run : box12112_23_gram682_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram686_run0 :=
  box12112_23_gram686_run0_eq

def box12112_23_gram686 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram686_checked : box12112_23_gram686.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram682_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram686_run (by decide +kernel)

def box12112_23_gram682 : Tree 12 := .split 2 0xb1627283 2 3 (64852635595347) box12112_23_gram683 box12112_23_gram686
private theorem box12112_23_gram682_checked : box12112_23_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram681_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram682_run box12112_23_gram682_left_eq box12112_23_gram682_right_eq box12112_23_gram683_checked box12112_23_gram686_checked

private theorem box12112_23_gram687_run : box12112_23_gram681_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram681_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram681_right

private def box12112_23_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram681_right 0 0 2 3 (64852635595347) false).map Grid.toRows)
private def box12112_23_gram687_left : Option (Grid 12) := box12112_23_gram687_leftRows.map Grid.ofRows
private theorem box12112_23_gram687_left_eq : splitChild? row12112Orientation.signs box12112_23_gram681_right 0 0 2 3 (64852635595347) false = box12112_23_gram687_left := by decide +kernel

private def box12112_23_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram681_right 0 0 2 3 (64852635595347) true).map Grid.toRows)
private def box12112_23_gram687_right : Option (Grid 12) := box12112_23_gram687_rightRows.map Grid.ofRows
private theorem box12112_23_gram687_right_eq : splitChild? row12112Orientation.signs box12112_23_gram681_right 0 0 2 3 (64852635595347) true = box12112_23_gram687_right := by decide +kernel

private def box12112_23_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram687_left.bind (run row12112Orientation.signs 8 0x72857521728575217283b16251322130))).map Grid.toRows)
private def box12112_23_gram688_run0 : Option (Grid 12) := box12112_23_gram688_run0Rows.map Grid.ofRows
private theorem box12112_23_gram688_run0_eq : (box12112_23_gram687_left.bind (run row12112Orientation.signs 8 0x72857521728575217283b16251322130)) = box12112_23_gram688_run0 := by decide +kernel

private theorem box12112_23_gram688_run : box12112_23_gram687_left.bind (run row12112Orientation.signs 8 0x72857521728575217283b16251322130) = box12112_23_gram688_run0 :=
  box12112_23_gram688_run0_eq

private def box12112_23_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram688_run0 0 0 3 6 (30678468893283) false).map Grid.toRows)
private def box12112_23_gram688_left : Option (Grid 12) := box12112_23_gram688_leftRows.map Grid.ofRows
private theorem box12112_23_gram688_left_eq : splitChild? row12112Orientation.signs box12112_23_gram688_run0 0 0 3 6 (30678468893283) false = box12112_23_gram688_left := by decide +kernel

private def box12112_23_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram688_run0 0 0 3 6 (30678468893283) true).map Grid.toRows)
private def box12112_23_gram688_right : Option (Grid 12) := box12112_23_gram688_rightRows.map Grid.ofRows
private theorem box12112_23_gram688_right_eq : splitChild? row12112Orientation.signs box12112_23_gram688_run0 0 0 3 6 (30678468893283) true = box12112_23_gram688_right := by decide +kernel

private def box12112_23_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram688_left.bind (run row12112Orientation.signs 3 0xb26365326132))).map Grid.toRows)
private def box12112_23_gram689_run0 : Option (Grid 12) := box12112_23_gram689_run0Rows.map Grid.ofRows
private theorem box12112_23_gram689_run0_eq : (box12112_23_gram688_left.bind (run row12112Orientation.signs 3 0xb26365326132)) = box12112_23_gram689_run0 := by decide +kernel

private theorem box12112_23_gram689_run : box12112_23_gram688_left.bind (run row12112Orientation.signs 3 0xb26365326132) = box12112_23_gram689_run0 :=
  box12112_23_gram689_run0_eq

private def box12112_23_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram689_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram689_left : Option (Grid 12) := box12112_23_gram689_leftRows.map Grid.ofRows
private theorem box12112_23_gram689_left_eq : splitChild? row12112Orientation.signs box12112_23_gram689_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram689_left := by decide +kernel

private def box12112_23_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram689_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram689_right : Option (Grid 12) := box12112_23_gram689_rightRows.map Grid.ofRows
private theorem box12112_23_gram689_right_eq : splitChild? row12112Orientation.signs box12112_23_gram689_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram689_right := by decide +kernel

private def box12112_23_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram689_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b263b3729362a152a2b19271a152b1327132a2b1b321b1a57285a1949183b563b263b3729362a152b132a2b192717521b321b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b321b1a5a1949183b563b263b3729362b1327285b263b37271329271752172859183b263b37293627132927175219183b263b37293627285b263b3727132927175217285b263b37271327521728575217283718381528132))).map Grid.toRows)
private def box12112_23_gram690_run0 : Option (Grid 12) := box12112_23_gram690_run0Rows.map Grid.ofRows
private theorem box12112_23_gram690_run0_eq : (box12112_23_gram689_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b263b3729362a152a2b19271a152b1327132a2b1b321b1a57285a1949183b563b263b3729362a152b132a2b192717521b321b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b321b1a5a1949183b563b263b3729362b1327285b263b37271329271752172859183b263b37293627132927175219183b263b37293627285b263b3727132927175217285b263b37271327521728575217283718381528132)) = box12112_23_gram690_run0 := by decide +kernel

private def box12112_23_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram690_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b263b3729362a152a2b19271a152b1327132a2b1b321b1a57285a1949183b563b263b3729362a152b132a2b192717521b321b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b321b1a5a1949183b563b263b3729362b1327285b263b372))).map Grid.toRows)
private def box12112_23_gram690_run32 : Option (Grid 12) := box12112_23_gram690_run32Rows.map Grid.ofRows
private theorem box12112_23_gram690_run32_eq : (box12112_23_gram690_run0.bind (run row12112Orientation.signs 32 0x51bab1a5a1949183b563b263b3729362a152a2b19271a152b1327132a2b1b321b1a57285a1949183b563b263b3729362a152b132a2b192717521b321b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b321b1a5a1949183b563b263b3729362b1327285b263b372)) = box12112_23_gram690_run32 := by decide +kernel

private def box12112_23_gram690_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram690_run32.bind (run row12112Orientation.signs 24 0x51bab1a5a1949183b563b263b3729362a152a2b19271a152b1327132a2b1b321b1a57285a1949183b563b263b3729362))).map Grid.toRows)
private def box12112_23_gram690_run64 : Option (Grid 12) := box12112_23_gram690_run64Rows.map Grid.ofRows
private theorem box12112_23_gram690_run64_eq : (box12112_23_gram690_run32.bind (run row12112Orientation.signs 24 0x51bab1a5a1949183b563b263b3729362a152a2b19271a152b1327132a2b1b321b1a57285a1949183b563b263b3729362)) = box12112_23_gram690_run64 := by decide +kernel

private theorem box12112_23_gram690_run : box12112_23_gram689_left.bind (run row12112Orientation.signs 88 0x51bab1a5a1949183b563b263b3729362a152a2b19271a152b1327132a2b1b321b1a57285a1949183b563b263b3729362a152b132a2b192717521b321b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b321b1a5a1949183b563b263b3729362b1327285b263b37271329271752172859183b263b37293627132927175219183b263b37293627285b263b3727132927175217285b263b37271327521728575217283718381528132) = box12112_23_gram690_run64 :=
  run_from_eq row12112Orientation.signs 32 56 0x51bab1a5a1949183b563b263b3729362a152a2b19271a152b1327132a2b1b321b1a57285a1949183b563b263b3729362a152b132a2b192717521b321b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b321b1a5a1949183b563b263b3729362b1327285b263b37271329271752172859183b263b37293627132927175219183b263b37293627285b263b3727132927175217285b263b37271327521728575217283718381528132 box12112_23_gram690_run0_eq (run_from_eq row12112Orientation.signs 32 24 0x51bab1a5a1949183b563b263b3729362a152a2b19271a152b1327132a2b1b321b1a57285a1949183b563b263b3729362a152b132a2b192717521b321b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b321b1a5a1949183b563b263b3729362b1327285b263b372 box12112_23_gram690_run32_eq (box12112_23_gram690_run64_eq))

private def box12112_23_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram690_run64 0 0 2 3 (58384166913199) false).map Grid.toRows)
private def box12112_23_gram690_left : Option (Grid 12) := box12112_23_gram690_leftRows.map Grid.ofRows
private theorem box12112_23_gram690_left_eq : splitChild? row12112Orientation.signs box12112_23_gram690_run64 0 0 2 3 (58384166913199) false = box12112_23_gram690_left := by decide +kernel

private def box12112_23_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram690_run64 0 0 2 3 (58384166913199) true).map Grid.toRows)
private def box12112_23_gram690_right : Option (Grid 12) := box12112_23_gram690_rightRows.map Grid.ofRows
private theorem box12112_23_gram690_right_eq : splitChild? row12112Orientation.signs box12112_23_gram690_run64 0 0 2 3 (58384166913199) true = box12112_23_gram690_right := by decide +kernel

private def box12112_23_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram690_left.bind (run row12112Orientation.signs 12 0xa1949183a1b2b1a2a1528152b1325132a2b1a251a9412130))).map Grid.toRows)
private def box12112_23_gram691_run0 : Option (Grid 12) := box12112_23_gram691_run0Rows.map Grid.ofRows
private theorem box12112_23_gram691_run0_eq : (box12112_23_gram690_left.bind (run row12112Orientation.signs 12 0xa1949183a1b2b1a2a1528152b1325132a2b1a251a9412130)) = box12112_23_gram691_run0 := by decide +kernel

private theorem box12112_23_gram691_run : box12112_23_gram690_left.bind (run row12112Orientation.signs 12 0xa1949183a1b2b1a2a1528152b1325132a2b1a251a9412130) = box12112_23_gram691_run0 :=
  box12112_23_gram691_run0_eq

def box12112_23_gram691 : Tree 12 := .close 12 0xa1949183a1b2b1a2a1528152b1325132a2b1a251a9412130
private theorem box12112_23_gram691_checked : box12112_23_gram691.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram690_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram691_run (by decide +kernel)

private def box12112_23_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram690_right.bind (run row12112Orientation.signs 10 0xa1949183a1b2b1a2a1528152a2b1a251a9412130))).map Grid.toRows)
private def box12112_23_gram692_run0 : Option (Grid 12) := box12112_23_gram692_run0Rows.map Grid.ofRows
private theorem box12112_23_gram692_run0_eq : (box12112_23_gram690_right.bind (run row12112Orientation.signs 10 0xa1949183a1b2b1a2a1528152a2b1a251a9412130)) = box12112_23_gram692_run0 := by decide +kernel

private theorem box12112_23_gram692_run : box12112_23_gram690_right.bind (run row12112Orientation.signs 10 0xa1949183a1b2b1a2a1528152a2b1a251a9412130) = box12112_23_gram692_run0 :=
  box12112_23_gram692_run0_eq

def box12112_23_gram692 : Tree 12 := .close 10 0xa1949183a1b2b1a2a1528152a2b1a251a9412130
private theorem box12112_23_gram692_checked : box12112_23_gram692.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram690_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram692_run (by decide +kernel)

def box12112_23_gram690 : Tree 12 := .split 88 0x51bab1a5a1949183b563b263b3729362a152a2b19271a152b1327132a2b1b321b1a57285a1949183b563b263b3729362a152b132a2b192717521b321b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b321b1a5a1949183b563b263b3729362b1327285b263b37271329271752172859183b263b37293627132927175219183b263b37293627285b263b3727132927175217285b263b37271327521728575217283718381528132 2 3 (58384166913199) box12112_23_gram691 box12112_23_gram692
private theorem box12112_23_gram690_checked : box12112_23_gram690.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram689_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram690_run box12112_23_gram690_left_eq box12112_23_gram690_right_eq box12112_23_gram691_checked box12112_23_gram692_checked

private def box12112_23_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram689_right.bind (run row12112Orientation.signs 32 0x51a4a154a152a2b1546151bab1a5a1949183b563b3729362a152b1329271a2b8a8b5b873b563b263b372b863b263b372b263b37286326532713251327283538286528132))).map Grid.toRows)
private def box12112_23_gram693_run0 : Option (Grid 12) := box12112_23_gram693_run0Rows.map Grid.ofRows
private theorem box12112_23_gram693_run0_eq : (box12112_23_gram689_right.bind (run row12112Orientation.signs 32 0x51a4a154a152a2b1546151bab1a5a1949183b563b3729362a152b1329271a2b8a8b5b873b563b263b372b863b263b372b263b37286326532713251327283538286528132)) = box12112_23_gram693_run0 := by decide +kernel

private def box12112_23_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram693_run0.bind (run row12112Orientation.signs 2 0x51a4a154))).map Grid.toRows)
private def box12112_23_gram693_run32 : Option (Grid 12) := box12112_23_gram693_run32Rows.map Grid.ofRows
private theorem box12112_23_gram693_run32_eq : (box12112_23_gram693_run0.bind (run row12112Orientation.signs 2 0x51a4a154)) = box12112_23_gram693_run32 := by decide +kernel

private theorem box12112_23_gram693_run : box12112_23_gram689_right.bind (run row12112Orientation.signs 34 0x51a4a154a152a2b1546151bab1a5a1949183b563b3729362a152b1329271a2b8a8b5b873b563b263b372b863b263b372b263b37286326532713251327283538286528132) = box12112_23_gram693_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x51a4a154a152a2b1546151bab1a5a1949183b563b3729362a152b1329271a2b8a8b5b873b563b263b372b863b263b372b263b37286326532713251327283538286528132 box12112_23_gram693_run0_eq (box12112_23_gram693_run32_eq)

def box12112_23_gram693 : Tree 12 := .close 34 0x51a4a154a152a2b1546151bab1a5a1949183b563b3729362a152b1329271a2b8a8b5b873b563b263b372b863b263b372b263b37286326532713251327283538286528132
private theorem box12112_23_gram693_checked : box12112_23_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram689_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram693_run (by decide +kernel)

def box12112_23_gram689 : Tree 12 := .split 3 0xb26365326132 2 8 (-128517674419538) box12112_23_gram690 box12112_23_gram693
private theorem box12112_23_gram689_checked : box12112_23_gram689.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram688_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram689_run box12112_23_gram689_left_eq box12112_23_gram689_right_eq box12112_23_gram690_checked box12112_23_gram693_checked

private def box12112_23_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram688_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_23_gram694_run0 : Option (Grid 12) := box12112_23_gram694_run0Rows.map Grid.ofRows
private theorem box12112_23_gram694_run0_eq : (box12112_23_gram688_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_23_gram694_run0 := by decide +kernel

private theorem box12112_23_gram694_run : box12112_23_gram688_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_23_gram694_run0 :=
  box12112_23_gram694_run0_eq

private def box12112_23_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram694_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram694_left : Option (Grid 12) := box12112_23_gram694_leftRows.map Grid.ofRows
private theorem box12112_23_gram694_left_eq : splitChild? row12112Orientation.signs box12112_23_gram694_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram694_left := by decide +kernel

private def box12112_23_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram694_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram694_right : Option (Grid 12) := box12112_23_gram694_rightRows.map Grid.ofRows
private theorem box12112_23_gram694_right_eq : splitChild? row12112Orientation.signs box12112_23_gram694_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram694_right := by decide +kernel

private def box12112_23_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram694_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b263b3729362b1327285b263b3729271752172859183b263b372713275217285b263b372713275217285b263b372713275217285b263b3729362713275217285b263b372b263b3727132752172859271752172837183b26381528132))).map Grid.toRows)
private def box12112_23_gram695_run0 : Option (Grid 12) := box12112_23_gram695_run0Rows.map Grid.ofRows
private theorem box12112_23_gram695_run0_eq : (box12112_23_gram694_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b263b3729362b1327285b263b3729271752172859183b263b372713275217285b263b372713275217285b263b372713275217285b263b3729362713275217285b263b372b263b3727132752172859271752172837183b26381528132)) = box12112_23_gram695_run0 := by decide +kernel

private def box12112_23_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram695_run0.bind (run row12112Orientation.signs 18 0xb1a5a1949183b563b263b3729362b1327285b263b3729271752172859183b263b3727132))).map Grid.toRows)
private def box12112_23_gram695_run32 : Option (Grid 12) := box12112_23_gram695_run32Rows.map Grid.ofRows
private theorem box12112_23_gram695_run32_eq : (box12112_23_gram695_run0.bind (run row12112Orientation.signs 18 0xb1a5a1949183b563b263b3729362b1327285b263b3729271752172859183b263b3727132)) = box12112_23_gram695_run32 := by decide +kernel

private theorem box12112_23_gram695_run : box12112_23_gram694_left.bind (run row12112Orientation.signs 50 0xb1a5a1949183b563b263b3729362b1327285b263b3729271752172859183b263b372713275217285b263b372713275217285b263b372713275217285b263b3729362713275217285b263b372b263b3727132752172859271752172837183b26381528132) = box12112_23_gram695_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb1a5a1949183b563b263b3729362b1327285b263b3729271752172859183b263b372713275217285b263b372713275217285b263b372713275217285b263b3729362713275217285b263b372b263b3727132752172859271752172837183b26381528132 box12112_23_gram695_run0_eq (box12112_23_gram695_run32_eq)

private def box12112_23_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram695_run32 0 0 2 3 (58384166913199) false).map Grid.toRows)
private def box12112_23_gram695_left : Option (Grid 12) := box12112_23_gram695_leftRows.map Grid.ofRows
private theorem box12112_23_gram695_left_eq : splitChild? row12112Orientation.signs box12112_23_gram695_run32 0 0 2 3 (58384166913199) false = box12112_23_gram695_left := by decide +kernel

private def box12112_23_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram695_run32 0 0 2 3 (58384166913199) true).map Grid.toRows)
private def box12112_23_gram695_right : Option (Grid 12) := box12112_23_gram695_rightRows.map Grid.ofRows
private theorem box12112_23_gram695_right_eq : splitChild? row12112Orientation.signs box12112_23_gram695_run32 0 0 2 3 (58384166913199) true = box12112_23_gram695_right := by decide +kernel

private def box12112_23_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram695_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472839183b563b263b37293626532813271325132))).map Grid.toRows)
private def box12112_23_gram696_run0 : Option (Grid 12) := box12112_23_gram696_run0Rows.map Grid.ofRows
private theorem box12112_23_gram696_run0_eq : (box12112_23_gram695_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472839183b563b263b37293626532813271325132)) = box12112_23_gram696_run0 := by decide +kernel

private theorem box12112_23_gram696_run : box12112_23_gram695_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472839183b563b263b37293626532813271325132) = box12112_23_gram696_run0 :=
  box12112_23_gram696_run0_eq

def box12112_23_gram696 : Tree 12 := .close 13 0x21b7b1a5a19472839183b563b263b37293626532813271325132
private theorem box12112_23_gram696_checked : box12112_23_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram695_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram696_run (by decide +kernel)

private def box12112_23_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram695_right.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563b372a1526532b13281325132a2b12130))).map Grid.toRows)
private def box12112_23_gram697_run0 : Option (Grid 12) := box12112_23_gram697_run0Rows.map Grid.ofRows
private theorem box12112_23_gram697_run0_eq : (box12112_23_gram695_right.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563b372a1526532b13281325132a2b12130)) = box12112_23_gram697_run0 := by decide +kernel

private theorem box12112_23_gram697_run : box12112_23_gram695_right.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563b372a1526532b13281325132a2b12130) = box12112_23_gram697_run0 :=
  box12112_23_gram697_run0_eq

def box12112_23_gram697 : Tree 12 := .close 13 0x51bab1a5a1949183b563b372a1526532b13281325132a2b12130
private theorem box12112_23_gram697_checked : box12112_23_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram695_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram697_run (by decide +kernel)

def box12112_23_gram695 : Tree 12 := .split 50 0xb1a5a1949183b563b263b3729362b1327285b263b3729271752172859183b263b372713275217285b263b372713275217285b263b372713275217285b263b3729362713275217285b263b372b263b3727132752172859271752172837183b26381528132 2 3 (58384166913199) box12112_23_gram696 box12112_23_gram697
private theorem box12112_23_gram695_checked : box12112_23_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram694_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram695_run box12112_23_gram695_left_eq box12112_23_gram695_right_eq box12112_23_gram696_checked box12112_23_gram697_checked

private def box12112_23_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram694_right.bind (run row12112Orientation.signs 31 0xb1a5a1949183815251bab563b372a152b132a2b8a8b5a194b873b863b563b2639182b3728132b263b3729362815286326532513292717283b26353828652))).map Grid.toRows)
private def box12112_23_gram698_run0 : Option (Grid 12) := box12112_23_gram698_run0Rows.map Grid.ofRows
private theorem box12112_23_gram698_run0_eq : (box12112_23_gram694_right.bind (run row12112Orientation.signs 31 0xb1a5a1949183815251bab563b372a152b132a2b8a8b5a194b873b863b563b2639182b3728132b263b3729362815286326532513292717283b26353828652)) = box12112_23_gram698_run0 := by decide +kernel

private theorem box12112_23_gram698_run : box12112_23_gram694_right.bind (run row12112Orientation.signs 31 0xb1a5a1949183815251bab563b372a152b132a2b8a8b5a194b873b863b563b2639182b3728132b263b3729362815286326532513292717283b26353828652) = box12112_23_gram698_run0 :=
  box12112_23_gram698_run0_eq

def box12112_23_gram698 : Tree 12 := .close 31 0xb1a5a1949183815251bab563b372a152b132a2b8a8b5a194b873b863b563b2639182b3728132b263b3729362815286326532513292717283b26353828652
private theorem box12112_23_gram698_checked : box12112_23_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram694_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram698_run (by decide +kernel)

def box12112_23_gram694 : Tree 12 := .split 1 0x6532 2 8 (-128517674419538) box12112_23_gram695 box12112_23_gram698
private theorem box12112_23_gram694_checked : box12112_23_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram688_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram694_run box12112_23_gram694_left_eq box12112_23_gram694_right_eq box12112_23_gram695_checked box12112_23_gram698_checked

def box12112_23_gram688 : Tree 12 := .split 8 0x72857521728575217283b16251322130 3 6 (30678468893283) box12112_23_gram689 box12112_23_gram694
private theorem box12112_23_gram688_checked : box12112_23_gram688.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram687_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram688_run box12112_23_gram688_left_eq box12112_23_gram688_right_eq box12112_23_gram689_checked box12112_23_gram694_checked

private def box12112_23_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram687_right.bind (run row12112Orientation.signs 12 0x7285927175217285752172834253b1628132513250322130))).map Grid.toRows)
private def box12112_23_gram699_run0 : Option (Grid 12) := box12112_23_gram699_run0Rows.map Grid.ofRows
private theorem box12112_23_gram699_run0_eq : (box12112_23_gram687_right.bind (run row12112Orientation.signs 12 0x7285927175217285752172834253b1628132513250322130)) = box12112_23_gram699_run0 := by decide +kernel

private theorem box12112_23_gram699_run : box12112_23_gram687_right.bind (run row12112Orientation.signs 12 0x7285927175217285752172834253b1628132513250322130) = box12112_23_gram699_run0 :=
  box12112_23_gram699_run0_eq

private def box12112_23_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram699_run0 0 0 3 6 (30678468893283) false).map Grid.toRows)
private def box12112_23_gram699_left : Option (Grid 12) := box12112_23_gram699_leftRows.map Grid.ofRows
private theorem box12112_23_gram699_left_eq : splitChild? row12112Orientation.signs box12112_23_gram699_run0 0 0 3 6 (30678468893283) false = box12112_23_gram699_left := by decide +kernel

private def box12112_23_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram699_run0 0 0 3 6 (30678468893283) true).map Grid.toRows)
private def box12112_23_gram699_right : Option (Grid 12) := box12112_23_gram699_rightRows.map Grid.ofRows
private theorem box12112_23_gram699_right_eq : splitChild? row12112Orientation.signs box12112_23_gram699_run0 0 0 3 6 (30678468893283) true = box12112_23_gram699_right := by decide +kernel

private def box12112_23_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram699_left.bind (run row12112Orientation.signs 15 0xb3878690b860b06390717063a19476839183867393629062863261326032))).map Grid.toRows)
private def box12112_23_gram700_run0 : Option (Grid 12) := box12112_23_gram700_run0Rows.map Grid.ofRows
private theorem box12112_23_gram700_run0_eq : (box12112_23_gram699_left.bind (run row12112Orientation.signs 15 0xb3878690b860b06390717063a19476839183867393629062863261326032)) = box12112_23_gram700_run0 := by decide +kernel

private theorem box12112_23_gram700_run : box12112_23_gram699_left.bind (run row12112Orientation.signs 15 0xb3878690b860b06390717063a19476839183867393629062863261326032) = box12112_23_gram700_run0 :=
  box12112_23_gram700_run0_eq

private def box12112_23_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram700_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram700_left : Option (Grid 12) := box12112_23_gram700_leftRows.map Grid.ofRows
private theorem box12112_23_gram700_left_eq : splitChild? row12112Orientation.signs box12112_23_gram700_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram700_left := by decide +kernel

private def box12112_23_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram700_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram700_right : Option (Grid 12) := box12112_23_gram700_rightRows.map Grid.ofRows
private theorem box12112_23_gram700_right_eq : splitChild? row12112Orientation.signs box12112_23_gram700_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram700_right := by decide +kernel

private def box12112_23_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram700_left.bind (run row12112Orientation.signs 16 0x6031632161988196819391838692936292719286728391837183815286328132))).map Grid.toRows)
private def box12112_23_gram701_run0 : Option (Grid 12) := box12112_23_gram701_run0Rows.map Grid.ofRows
private theorem box12112_23_gram701_run0_eq : (box12112_23_gram700_left.bind (run row12112Orientation.signs 16 0x6031632161988196819391838692936292719286728391837183815286328132)) = box12112_23_gram701_run0 := by decide +kernel

private theorem box12112_23_gram701_run : box12112_23_gram700_left.bind (run row12112Orientation.signs 16 0x6031632161988196819391838692936292719286728391837183815286328132) = box12112_23_gram701_run0 :=
  box12112_23_gram701_run0_eq

def box12112_23_gram701 : Tree 12 := .close 16 0x6031632161988196819391838692936292719286728391837183815286328132
private theorem box12112_23_gram701_checked : box12112_23_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram700_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram701_run (by decide +kernel)

private def box12112_23_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram700_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372403143917285936292719071752191837183b26381528132))).map Grid.toRows)
private def box12112_23_gram702_run0 : Option (Grid 12) := box12112_23_gram702_run0Rows.map Grid.ofRows
private theorem box12112_23_gram702_run0_eq : (box12112_23_gram700_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372403143917285936292719071752191837183b26381528132)) = box12112_23_gram702_run0 := by decide +kernel

private theorem box12112_23_gram702_run : box12112_23_gram700_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372403143917285936292719071752191837183b26381528132) = box12112_23_gram702_run0 :=
  box12112_23_gram702_run0_eq

private def box12112_23_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram702_run0 0 0 2 3 (71321104277495) false).map Grid.toRows)
private def box12112_23_gram702_left : Option (Grid 12) := box12112_23_gram702_leftRows.map Grid.ofRows
private theorem box12112_23_gram702_left_eq : splitChild? row12112Orientation.signs box12112_23_gram702_run0 0 0 2 3 (71321104277495) false = box12112_23_gram702_left := by decide +kernel

private def box12112_23_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram702_run0 0 0 2 3 (71321104277495) true).map Grid.toRows)
private def box12112_23_gram702_right : Option (Grid 12) := box12112_23_gram702_rightRows.map Grid.ofRows
private theorem box12112_23_gram702_right_eq : splitChild? row12112Orientation.signs box12112_23_gram702_run0 0 0 2 3 (71321104277495) true = box12112_23_gram702_right := by decide +kernel

private def box12112_23_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram702_left.bind (run row12112Orientation.signs 31 0xb172b142b432713272b1b2714251432151bab1a5b563b2634253b372b17265327132513243915461421072839183b2635382b37293626532613251322130))).map Grid.toRows)
private def box12112_23_gram703_run0 : Option (Grid 12) := box12112_23_gram703_run0Rows.map Grid.ofRows
private theorem box12112_23_gram703_run0_eq : (box12112_23_gram702_left.bind (run row12112Orientation.signs 31 0xb172b142b432713272b1b2714251432151bab1a5b563b2634253b372b17265327132513243915461421072839183b2635382b37293626532613251322130)) = box12112_23_gram703_run0 := by decide +kernel

private theorem box12112_23_gram703_run : box12112_23_gram702_left.bind (run row12112Orientation.signs 31 0xb172b142b432713272b1b2714251432151bab1a5b563b2634253b372b17265327132513243915461421072839183b2635382b37293626532613251322130) = box12112_23_gram703_run0 :=
  box12112_23_gram703_run0_eq

def box12112_23_gram703 : Tree 12 := .close 31 0xb172b142b432713272b1b2714251432151bab1a5b563b2634253b372b17265327132513243915461421072839183b2635382b37293626532613251322130
private theorem box12112_23_gram703_checked : box12112_23_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram702_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram703_run (by decide +kernel)

private def box12112_23_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram702_right.bind (run row12112Orientation.signs 32 0x8641869061988196819391838063936290629071869092867063849192719071903186907683728391837183706393629062815280528632763281326132603250322130))).map Grid.toRows)
private def box12112_23_gram704_run0 : Option (Grid 12) := box12112_23_gram704_run0Rows.map Grid.ofRows
private theorem box12112_23_gram704_run0_eq : (box12112_23_gram702_right.bind (run row12112Orientation.signs 32 0x8641869061988196819391838063936290629071869092867063849192719071903186907683728391837183706393629062815280528632763281326132603250322130)) = box12112_23_gram704_run0 := by decide +kernel

private def box12112_23_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram704_run0.bind (run row12112Orientation.signs 2 0x86418690))).map Grid.toRows)
private def box12112_23_gram704_run32 : Option (Grid 12) := box12112_23_gram704_run32Rows.map Grid.ofRows
private theorem box12112_23_gram704_run32_eq : (box12112_23_gram704_run0.bind (run row12112Orientation.signs 2 0x86418690)) = box12112_23_gram704_run32 := by decide +kernel

private theorem box12112_23_gram704_run : box12112_23_gram702_right.bind (run row12112Orientation.signs 34 0x8641869061988196819391838063936290629071869092867063849192719071903186907683728391837183706393629062815280528632763281326132603250322130) = box12112_23_gram704_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x8641869061988196819391838063936290629071869092867063849192719071903186907683728391837183706393629062815280528632763281326132603250322130 box12112_23_gram704_run0_eq (box12112_23_gram704_run32_eq)

def box12112_23_gram704 : Tree 12 := .close 34 0x8641869061988196819391838063936290629071869092867063849192719071903186907683728391837183706393629062815280528632763281326132603250322130
private theorem box12112_23_gram704_checked : box12112_23_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram702_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram704_run (by decide +kernel)

def box12112_23_gram702 : Tree 12 := .split 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372403143917285936292719071752191837183b26381528132 2 3 (71321104277495) box12112_23_gram703 box12112_23_gram704
private theorem box12112_23_gram702_checked : box12112_23_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram700_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram702_run box12112_23_gram702_left_eq box12112_23_gram702_right_eq box12112_23_gram703_checked box12112_23_gram704_checked

def box12112_23_gram700 : Tree 12 := .split 15 0xb3878690b860b06390717063a19476839183867393629062863261326032 2 8 (-128517674419538) box12112_23_gram701 box12112_23_gram702
private theorem box12112_23_gram700_checked : box12112_23_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram699_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram700_run box12112_23_gram700_left_eq box12112_23_gram700_right_eq box12112_23_gram701_checked box12112_23_gram702_checked

private def box12112_23_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram699_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b26393626032))).map Grid.toRows)
private def box12112_23_gram705_run0 : Option (Grid 12) := box12112_23_gram705_run0Rows.map Grid.ofRows
private theorem box12112_23_gram705_run0_eq : (box12112_23_gram699_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b26393626032)) = box12112_23_gram705_run0 := by decide +kernel

private theorem box12112_23_gram705_run : box12112_23_gram699_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b26393626032) = box12112_23_gram705_run0 :=
  box12112_23_gram705_run0_eq

private def box12112_23_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram705_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram705_left : Option (Grid 12) := box12112_23_gram705_leftRows.map Grid.ofRows
private theorem box12112_23_gram705_left_eq : splitChild? row12112Orientation.signs box12112_23_gram705_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram705_left := by decide +kernel

private def box12112_23_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram705_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram705_right : Option (Grid 12) := box12112_23_gram705_rightRows.map Grid.ofRows
private theorem box12112_23_gram705_right_eq : splitChild? row12112Orientation.signs box12112_23_gram705_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram705_right := by decide +kernel

private def box12112_23_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram705_left.bind (run row12112Orientation.signs 32 0x2173214343b271b2b372b142b4324251432154ba42969286b563b2636582b372b172b4324321869064304210b263b37290624391907140314321928672858673b2637063b3729362763243919271752172857683728391837183b263b3728152805286328132))).map Grid.toRows)
private def box12112_23_gram706_run0 : Option (Grid 12) := box12112_23_gram706_run0Rows.map Grid.ofRows
private theorem box12112_23_gram706_run0_eq : (box12112_23_gram705_left.bind (run row12112Orientation.signs 32 0x2173214343b271b2b372b142b4324251432154ba42969286b563b2636582b372b172b4324321869064304210b263b37290624391907140314321928672858673b2637063b3729362763243919271752172857683728391837183b263b3728152805286328132)) = box12112_23_gram706_run0 := by decide +kernel

private def box12112_23_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram706_run0.bind (run row12112Orientation.signs 19 0x2173214343b271b2b372b142b4324251432154ba42969286b563b2636582b372b172b4324321))).map Grid.toRows)
private def box12112_23_gram706_run32 : Option (Grid 12) := box12112_23_gram706_run32Rows.map Grid.ofRows
private theorem box12112_23_gram706_run32_eq : (box12112_23_gram706_run0.bind (run row12112Orientation.signs 19 0x2173214343b271b2b372b142b4324251432154ba42969286b563b2636582b372b172b4324321)) = box12112_23_gram706_run32 := by decide +kernel

private theorem box12112_23_gram706_run : box12112_23_gram705_left.bind (run row12112Orientation.signs 51 0x2173214343b271b2b372b142b4324251432154ba42969286b563b2636582b372b172b4324321869064304210b263b37290624391907140314321928672858673b2637063b3729362763243919271752172857683728391837183b263b3728152805286328132) = box12112_23_gram706_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x2173214343b271b2b372b142b4324251432154ba42969286b563b2636582b372b172b4324321869064304210b263b37290624391907140314321928672858673b2637063b3729362763243919271752172857683728391837183b263b3728152805286328132 box12112_23_gram706_run0_eq (box12112_23_gram706_run32_eq)

def box12112_23_gram706 : Tree 12 := .close 51 0x2173214343b271b2b372b142b4324251432154ba42969286b563b2636582b372b172b4324321869064304210b263b37290624391907140314321928672858673b2637063b3729362763243919271752172857683728391837183b263b3728152805286328132
private theorem box12112_23_gram706_checked : box12112_23_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram705_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram706_run (by decide +kernel)

private def box12112_23_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram705_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372403172854391752191837183b263b37281528132))).map Grid.toRows)
private def box12112_23_gram707_run0 : Option (Grid 12) := box12112_23_gram707_run0Rows.map Grid.ofRows
private theorem box12112_23_gram707_run0_eq : (box12112_23_gram705_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372403172854391752191837183b263b37281528132)) = box12112_23_gram707_run0 := by decide +kernel

private theorem box12112_23_gram707_run : box12112_23_gram705_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372403172854391752191837183b263b37281528132) = box12112_23_gram707_run0 :=
  box12112_23_gram707_run0_eq

private def box12112_23_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram707_run0 0 0 2 3 (71321104277495) false).map Grid.toRows)
private def box12112_23_gram707_left : Option (Grid 12) := box12112_23_gram707_leftRows.map Grid.ofRows
private theorem box12112_23_gram707_left_eq : splitChild? row12112Orientation.signs box12112_23_gram707_run0 0 0 2 3 (71321104277495) false = box12112_23_gram707_left := by decide +kernel

private def box12112_23_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram707_run0 0 0 2 3 (71321104277495) true).map Grid.toRows)
private def box12112_23_gram707_right : Option (Grid 12) := box12112_23_gram707_rightRows.map Grid.ofRows
private theorem box12112_23_gram707_right_eq : splitChild? row12112Orientation.signs box12112_23_gram707_run0 0 0 2 3 (71321104277495) true = box12112_23_gram707_right := by decide +kernel

private def box12112_23_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram707_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372653271325132a19472839183b2635382b3729362))).map Grid.toRows)
private def box12112_23_gram708_run0 : Option (Grid 12) := box12112_23_gram708_run0Rows.map Grid.ofRows
private theorem box12112_23_gram708_run0_eq : (box12112_23_gram707_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372653271325132a19472839183b2635382b3729362)) = box12112_23_gram708_run0 := by decide +kernel

private theorem box12112_23_gram708_run : box12112_23_gram707_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372653271325132a19472839183b2635382b3729362) = box12112_23_gram708_run0 :=
  box12112_23_gram708_run0_eq

def box12112_23_gram708 : Tree 12 := .close 15 0x21b7b1a5b563b263b372653271325132a19472839183b2635382b3729362
private theorem box12112_23_gram708_checked : box12112_23_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram707_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram708_run (by decide +kernel)

private def box12112_23_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram707_right.bind (run row12112Orientation.signs 23 0x632161946451643054bab563b372b4324391421072839183b2634253b37293628152653281326132513292712130))).map Grid.toRows)
private def box12112_23_gram709_run0 : Option (Grid 12) := box12112_23_gram709_run0Rows.map Grid.ofRows
private theorem box12112_23_gram709_run0_eq : (box12112_23_gram707_right.bind (run row12112Orientation.signs 23 0x632161946451643054bab563b372b4324391421072839183b2634253b37293628152653281326132513292712130)) = box12112_23_gram709_run0 := by decide +kernel

private theorem box12112_23_gram709_run : box12112_23_gram707_right.bind (run row12112Orientation.signs 23 0x632161946451643054bab563b372b4324391421072839183b2634253b37293628152653281326132513292712130) = box12112_23_gram709_run0 :=
  box12112_23_gram709_run0_eq

def box12112_23_gram709 : Tree 12 := .close 23 0x632161946451643054bab563b372b4324391421072839183b2634253b37293628152653281326132513292712130
private theorem box12112_23_gram709_checked : box12112_23_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram707_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram709_run (by decide +kernel)

def box12112_23_gram707 : Tree 12 := .split 14 0xb263b372b263b372403172854391752191837183b263b37281528132 2 3 (71321104277495) box12112_23_gram708 box12112_23_gram709
private theorem box12112_23_gram707_checked : box12112_23_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram705_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram707_run box12112_23_gram707_left_eq box12112_23_gram707_right_eq box12112_23_gram708_checked box12112_23_gram709_checked

def box12112_23_gram705 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b37243919183b26393626032 2 8 (-128517674419538) box12112_23_gram706 box12112_23_gram707
private theorem box12112_23_gram705_checked : box12112_23_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram699_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram705_run box12112_23_gram705_left_eq box12112_23_gram705_right_eq box12112_23_gram706_checked box12112_23_gram707_checked

def box12112_23_gram699 : Tree 12 := .split 12 0x7285927175217285752172834253b1628132513250322130 3 6 (30678468893283) box12112_23_gram700 box12112_23_gram705
private theorem box12112_23_gram699_checked : box12112_23_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram687_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram699_run box12112_23_gram699_left_eq box12112_23_gram699_right_eq box12112_23_gram700_checked box12112_23_gram705_checked

def box12112_23_gram687 : Tree 12 := .split 0 0x0 2 3 (64852635595347) box12112_23_gram688 box12112_23_gram699
private theorem box12112_23_gram687_checked : box12112_23_gram687.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram681_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram687_run box12112_23_gram687_left_eq box12112_23_gram687_right_eq box12112_23_gram688_checked box12112_23_gram699_checked

def box12112_23_gram681 : Tree 12 := .split 5 0x50635162653261326032 2 8 (-139903880076991) box12112_23_gram682 box12112_23_gram687
theorem box12112_23_gram681_checked : box12112_23_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram680_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram681_run box12112_23_gram681_left_eq box12112_23_gram681_right_eq box12112_23_gram682_checked box12112_23_gram687_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
