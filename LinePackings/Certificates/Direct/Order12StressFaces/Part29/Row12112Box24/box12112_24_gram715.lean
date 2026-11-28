module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram714_left.bind (run row12112Orientation.signs 5 0x50635162653261326032))).map Grid.toRows)
private def box12112_24_gram715_run0 : Option (Grid 12) := box12112_24_gram715_run0Rows.map Grid.ofRows
private theorem box12112_24_gram715_run0_eq : (box12112_24_gram714_left.bind (run row12112Orientation.signs 5 0x50635162653261326032)) = box12112_24_gram715_run0 := by decide +kernel

private theorem box12112_24_gram715_run : box12112_24_gram714_left.bind (run row12112Orientation.signs 5 0x50635162653261326032) = box12112_24_gram715_run0 :=
  box12112_24_gram715_run0_eq

private def box12112_24_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram715_run0 0 0 2 8 (-140224205541156) false).map Grid.toRows)
private def box12112_24_gram715_left : Option (Grid 12) := box12112_24_gram715_leftRows.map Grid.ofRows
private theorem box12112_24_gram715_left_eq : splitChild? row12112Orientation.signs box12112_24_gram715_run0 0 0 2 8 (-140224205541156) false = box12112_24_gram715_left := by decide +kernel

private def box12112_24_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram715_run0 0 0 2 8 (-140224205541156) true).map Grid.toRows)
private def box12112_24_gram715_right : Option (Grid 12) := box12112_24_gram715_rightRows.map Grid.ofRows
private theorem box12112_24_gram715_right_eq : splitChild? row12112Orientation.signs box12112_24_gram715_run0 0 0 2 8 (-140224205541156) true = box12112_24_gram715_right := by decide +kernel

private def box12112_24_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram715_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_24_gram716_run0 : Option (Grid 12) := box12112_24_gram716_run0Rows.map Grid.ofRows
private theorem box12112_24_gram716_run0_eq : (box12112_24_gram715_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_24_gram716_run0 := by decide +kernel

private theorem box12112_24_gram716_run : box12112_24_gram715_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_24_gram716_run0 :=
  box12112_24_gram716_run0_eq

private def box12112_24_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram716_run0 0 0 2 3 (64986229860836) false).map Grid.toRows)
private def box12112_24_gram716_left : Option (Grid 12) := box12112_24_gram716_leftRows.map Grid.ofRows
private theorem box12112_24_gram716_left_eq : splitChild? row12112Orientation.signs box12112_24_gram716_run0 0 0 2 3 (64986229860836) false = box12112_24_gram716_left := by decide +kernel

private def box12112_24_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram716_run0 0 0 2 3 (64986229860836) true).map Grid.toRows)
private def box12112_24_gram716_right : Option (Grid 12) := box12112_24_gram716_rightRows.map Grid.ofRows
private theorem box12112_24_gram716_right_eq : splitChild? row12112Orientation.signs box12112_24_gram716_run0 0 0 2 3 (64986229860836) true = box12112_24_gram716_right := by decide +kernel

private def box12112_24_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram716_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b37290714031b263b3727032439172859183b263b37293629271a7217521b263b3727285b263a2517521b387a19472839183718386739362906281528052b83281325132503292712130))).map Grid.toRows)
private def box12112_24_gram717_run0 : Option (Grid 12) := box12112_24_gram717_run0Rows.map Grid.ofRows
private theorem box12112_24_gram717_run0_eq : (box12112_24_gram716_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b37290714031b263b3727032439172859183b263b37293629271a7217521b263b3727285b263a2517521b387a19472839183718386739362906281528052b83281325132503292712130)) = box12112_24_gram717_run0 := by decide +kernel

private def box12112_24_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram717_run0.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b37290714031b263b372))).map Grid.toRows)
private def box12112_24_gram717_run32 : Option (Grid 12) := box12112_24_gram717_run32Rows.map Grid.ofRows
private theorem box12112_24_gram717_run32_eq : (box12112_24_gram717_run0.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b37290714031b263b372)) = box12112_24_gram717_run32 := by decide +kernel

private theorem box12112_24_gram717_run : box12112_24_gram716_left.bind (run row12112Orientation.signs 51 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b37290714031b263b3727032439172859183b263b37293629271a7217521b263b3727285b263a2517521b387a19472839183718386739362906281528052b83281325132503292712130) = box12112_24_gram717_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b37290714031b263b3727032439172859183b263b37293629271a7217521b263b3727285b263a2517521b387a19472839183718386739362906281528052b83281325132503292712130 box12112_24_gram717_run0_eq (box12112_24_gram717_run32_eq)

private def box12112_24_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram717_run32 0 0 3 6 (31084252076401) false).map Grid.toRows)
private def box12112_24_gram717_left : Option (Grid 12) := box12112_24_gram717_leftRows.map Grid.ofRows
private theorem box12112_24_gram717_left_eq : splitChild? row12112Orientation.signs box12112_24_gram717_run32 0 0 3 6 (31084252076401) false = box12112_24_gram717_left := by decide +kernel

private def box12112_24_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram717_run32 0 0 3 6 (31084252076401) true).map Grid.toRows)
private def box12112_24_gram717_right : Option (Grid 12) := box12112_24_gram717_rightRows.map Grid.ofRows
private theorem box12112_24_gram717_right_eq : splitChild? row12112Orientation.signs box12112_24_gram717_run32 0 0 3 6 (31084252076401) true = box12112_24_gram717_right := by decide +kernel

private def box12112_24_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram717_left.bind (run row12112Orientation.signs 32 0x9461645154ba61949183b563b3729362b43264814321869084904210429692869086b263b372403186906480849143919071903186909183b26370639362906286327632653261326032))).map Grid.toRows)
private def box12112_24_gram718_run0 : Option (Grid 12) := box12112_24_gram718_run0Rows.map Grid.ofRows
private theorem box12112_24_gram718_run0_eq : (box12112_24_gram717_left.bind (run row12112Orientation.signs 32 0x9461645154ba61949183b563b3729362b43264814321869084904210429692869086b263b372403186906480849143919071903186909183b26370639362906286327632653261326032)) = box12112_24_gram718_run0 := by decide +kernel

private def box12112_24_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram718_run0.bind (run row12112Orientation.signs 5 0x9461645154ba61949183))).map Grid.toRows)
private def box12112_24_gram718_run32 : Option (Grid 12) := box12112_24_gram718_run32Rows.map Grid.ofRows
private theorem box12112_24_gram718_run32_eq : (box12112_24_gram718_run0.bind (run row12112Orientation.signs 5 0x9461645154ba61949183)) = box12112_24_gram718_run32 := by decide +kernel

private theorem box12112_24_gram718_run : box12112_24_gram717_left.bind (run row12112Orientation.signs 37 0x9461645154ba61949183b563b3729362b43264814321869084904210429692869086b263b372403186906480849143919071903186909183b26370639362906286327632653261326032) = box12112_24_gram718_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x9461645154ba61949183b563b3729362b43264814321869084904210429692869086b263b372403186906480849143919071903186909183b26370639362906286327632653261326032 box12112_24_gram718_run0_eq (box12112_24_gram718_run32_eq)

def box12112_24_gram718 : Tree 12 := .close 37 0x9461645154ba61949183b563b3729362b43264814321869084904210429692869086b263b372403186906480849143919071903186909183b26370639362906286327632653261326032
private theorem box12112_24_gram718_checked : box12112_24_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram717_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram718_run (by decide +kernel)

private def box12112_24_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram717_right.bind (run row12112Orientation.signs 32 0x326442b342734263645374b243b2b372b342b4324251432174ba54ba4296b263b372b4326451425154bab563b263b372b432425154bab563b263b372b4324391b263b372936292719183b263b372936265326132))).map Grid.toRows)
private def box12112_24_gram719_run0 : Option (Grid 12) := box12112_24_gram719_run0Rows.map Grid.ofRows
private theorem box12112_24_gram719_run0_eq : (box12112_24_gram717_right.bind (run row12112Orientation.signs 32 0x326442b342734263645374b243b2b372b342b4324251432174ba54ba4296b263b372b4326451425154bab563b263b372b432425154bab563b263b372b4324391b263b372936292719183b263b372936265326132)) = box12112_24_gram719_run0 := by decide +kernel

private def box12112_24_gram719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram719_run0.bind (run row12112Orientation.signs 10 0x326442b342734263645374b243b2b372b342b432))).map Grid.toRows)
private def box12112_24_gram719_run32 : Option (Grid 12) := box12112_24_gram719_run32Rows.map Grid.ofRows
private theorem box12112_24_gram719_run32_eq : (box12112_24_gram719_run0.bind (run row12112Orientation.signs 10 0x326442b342734263645374b243b2b372b342b432)) = box12112_24_gram719_run32 := by decide +kernel

private theorem box12112_24_gram719_run : box12112_24_gram717_right.bind (run row12112Orientation.signs 42 0x326442b342734263645374b243b2b372b342b4324251432174ba54ba4296b263b372b4326451425154bab563b263b372b432425154bab563b263b372b4324391b263b372936292719183b263b372936265326132) = box12112_24_gram719_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x326442b342734263645374b243b2b372b342b4324251432174ba54ba4296b263b372b4326451425154bab563b263b372b432425154bab563b263b372b4324391b263b372936292719183b263b372936265326132 box12112_24_gram719_run0_eq (box12112_24_gram719_run32_eq)

def box12112_24_gram719 : Tree 12 := .close 42 0x326442b342734263645374b243b2b372b342b4324251432174ba54ba4296b263b372b4326451425154bab563b263b372b432425154bab563b263b372b4324391b263b372936292719183b263b372936265326132
private theorem box12112_24_gram719_checked : box12112_24_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram717_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram719_run (by decide +kernel)

def box12112_24_gram717 : Tree 12 := .split 51 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b37290714031b263b3727032439172859183b263b37293629271a7217521b263b3727285b263a2517521b387a19472839183718386739362906281528052b83281325132503292712130 3 6 (31084252076401) box12112_24_gram718 box12112_24_gram719
private theorem box12112_24_gram717_checked : box12112_24_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram716_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram717_run box12112_24_gram717_left_eq box12112_24_gram717_right_eq box12112_24_gram718_checked box12112_24_gram719_checked

private def box12112_24_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram716_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_24_gram720_run0 : Option (Grid 12) := box12112_24_gram720_run0Rows.map Grid.ofRows
private theorem box12112_24_gram720_run0_eq : (box12112_24_gram716_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_24_gram720_run0 := by decide +kernel

private theorem box12112_24_gram720_run : box12112_24_gram716_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_24_gram720_run0 :=
  box12112_24_gram720_run0_eq

def box12112_24_gram720 : Tree 12 := .close 1 0x8032
private theorem box12112_24_gram720_checked : box12112_24_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram716_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram720_run (by decide +kernel)

def box12112_24_gram716 : Tree 12 := .split 1 0x7283 2 3 (64986229860836) box12112_24_gram717 box12112_24_gram720
private theorem box12112_24_gram716_checked : box12112_24_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram715_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram716_run box12112_24_gram716_left_eq box12112_24_gram716_right_eq box12112_24_gram717_checked box12112_24_gram720_checked

private theorem box12112_24_gram721_run : box12112_24_gram715_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram715_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram715_right

private def box12112_24_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram715_right 0 0 2 3 (64986229860836) false).map Grid.toRows)
private def box12112_24_gram721_left : Option (Grid 12) := box12112_24_gram721_leftRows.map Grid.ofRows
private theorem box12112_24_gram721_left_eq : splitChild? row12112Orientation.signs box12112_24_gram715_right 0 0 2 3 (64986229860836) false = box12112_24_gram721_left := by decide +kernel

private def box12112_24_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram715_right 0 0 2 3 (64986229860836) true).map Grid.toRows)
private def box12112_24_gram721_right : Option (Grid 12) := box12112_24_gram721_rightRows.map Grid.ofRows
private theorem box12112_24_gram721_right_eq : splitChild? row12112Orientation.signs box12112_24_gram715_right 0 0 2 3 (64986229860836) true = box12112_24_gram721_right := by decide +kernel

private def box12112_24_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram721_left.bind (run row12112Orientation.signs 8 0x72857521728575217283b16251322130))).map Grid.toRows)
private def box12112_24_gram722_run0 : Option (Grid 12) := box12112_24_gram722_run0Rows.map Grid.ofRows
private theorem box12112_24_gram722_run0_eq : (box12112_24_gram721_left.bind (run row12112Orientation.signs 8 0x72857521728575217283b16251322130)) = box12112_24_gram722_run0 := by decide +kernel

private theorem box12112_24_gram722_run : box12112_24_gram721_left.bind (run row12112Orientation.signs 8 0x72857521728575217283b16251322130) = box12112_24_gram722_run0 :=
  box12112_24_gram722_run0_eq

private def box12112_24_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram722_run0 0 0 3 6 (31084252076401) false).map Grid.toRows)
private def box12112_24_gram722_left : Option (Grid 12) := box12112_24_gram722_leftRows.map Grid.ofRows
private theorem box12112_24_gram722_left_eq : splitChild? row12112Orientation.signs box12112_24_gram722_run0 0 0 3 6 (31084252076401) false = box12112_24_gram722_left := by decide +kernel

private def box12112_24_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram722_run0 0 0 3 6 (31084252076401) true).map Grid.toRows)
private def box12112_24_gram722_right : Option (Grid 12) := box12112_24_gram722_rightRows.map Grid.ofRows
private theorem box12112_24_gram722_right_eq : splitChild? row12112Orientation.signs box12112_24_gram722_run0 0 0 3 6 (31084252076401) true = box12112_24_gram722_right := by decide +kernel

private def box12112_24_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram722_left.bind (run row12112Orientation.signs 2 0xb2636532))).map Grid.toRows)
private def box12112_24_gram723_run0 : Option (Grid 12) := box12112_24_gram723_run0Rows.map Grid.ofRows
private theorem box12112_24_gram723_run0_eq : (box12112_24_gram722_left.bind (run row12112Orientation.signs 2 0xb2636532)) = box12112_24_gram723_run0 := by decide +kernel

private theorem box12112_24_gram723_run : box12112_24_gram722_left.bind (run row12112Orientation.signs 2 0xb2636532) = box12112_24_gram723_run0 :=
  box12112_24_gram723_run0_eq

private def box12112_24_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram723_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram723_left : Option (Grid 12) := box12112_24_gram723_leftRows.map Grid.ofRows
private theorem box12112_24_gram723_left_eq : splitChild? row12112Orientation.signs box12112_24_gram723_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram723_left := by decide +kernel

private def box12112_24_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram723_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram723_right : Option (Grid 12) := box12112_24_gram723_rightRows.map Grid.ofRows
private theorem box12112_24_gram723_right_eq : splitChild? row12112Orientation.signs box12112_24_gram723_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram723_right := by decide +kernel

private def box12112_24_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram723_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b263b3729362b132927172859183b263b37293627521b263b3727132b263b3727285b263b372927175217285b263b37271327521728575217283718381528132))).map Grid.toRows)
private def box12112_24_gram724_run0 : Option (Grid 12) := box12112_24_gram724_run0Rows.map Grid.ofRows
private theorem box12112_24_gram724_run0_eq : (box12112_24_gram723_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b563b263b3729362b132927172859183b263b37293627521b263b3727132b263b3727285b263b372927175217285b263b37271327521728575217283718381528132)) = box12112_24_gram724_run0 := by decide +kernel

private def box12112_24_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram724_run0.bind (run row12112Orientation.signs 4 0xb1a5a1949183b563))).map Grid.toRows)
private def box12112_24_gram724_run32 : Option (Grid 12) := box12112_24_gram724_run32Rows.map Grid.ofRows
private theorem box12112_24_gram724_run32_eq : (box12112_24_gram724_run0.bind (run row12112Orientation.signs 4 0xb1a5a1949183b563)) = box12112_24_gram724_run32 := by decide +kernel

private theorem box12112_24_gram724_run : box12112_24_gram723_left.bind (run row12112Orientation.signs 36 0xb1a5a1949183b563b263b3729362b132927172859183b263b37293627521b263b3727132b263b3727285b263b372927175217285b263b37271327521728575217283718381528132) = box12112_24_gram724_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a5a1949183b563b263b3729362b132927172859183b263b37293627521b263b3727132b263b3727285b263b372927175217285b263b37271327521728575217283718381528132 box12112_24_gram724_run0_eq (box12112_24_gram724_run32_eq)

private def box12112_24_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram724_run32 0 0 2 3 (58586551798106) false).map Grid.toRows)
private def box12112_24_gram724_left : Option (Grid 12) := box12112_24_gram724_leftRows.map Grid.ofRows
private theorem box12112_24_gram724_left_eq : splitChild? row12112Orientation.signs box12112_24_gram724_run32 0 0 2 3 (58586551798106) false = box12112_24_gram724_left := by decide +kernel

private def box12112_24_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram724_run32 0 0 2 3 (58586551798106) true).map Grid.toRows)
private def box12112_24_gram724_right : Option (Grid 12) := box12112_24_gram724_rightRows.map Grid.ofRows
private theorem box12112_24_gram724_right_eq : splitChild? row12112Orientation.signs box12112_24_gram724_run32 0 0 2 3 (58586551798106) true = box12112_24_gram724_right := by decide +kernel

private def box12112_24_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram724_left.bind (run row12112Orientation.signs 9 0x51bab1a5b563b372a15265325132a2b12130))).map Grid.toRows)
private def box12112_24_gram725_run0 : Option (Grid 12) := box12112_24_gram725_run0Rows.map Grid.ofRows
private theorem box12112_24_gram725_run0_eq : (box12112_24_gram724_left.bind (run row12112Orientation.signs 9 0x51bab1a5b563b372a15265325132a2b12130)) = box12112_24_gram725_run0 := by decide +kernel

private theorem box12112_24_gram725_run : box12112_24_gram724_left.bind (run row12112Orientation.signs 9 0x51bab1a5b563b372a15265325132a2b12130) = box12112_24_gram725_run0 :=
  box12112_24_gram725_run0_eq

def box12112_24_gram725 : Tree 12 := .close 9 0x51bab1a5b563b372a15265325132a2b12130
private theorem box12112_24_gram725_checked : box12112_24_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram724_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram725_run (by decide +kernel)

private def box12112_24_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram724_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b3729362a1526532b1325132a2b12130))).map Grid.toRows)
private def box12112_24_gram726_run0 : Option (Grid 12) := box12112_24_gram726_run0Rows.map Grid.ofRows
private theorem box12112_24_gram726_run0_eq : (box12112_24_gram724_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b3729362a1526532b1325132a2b12130)) = box12112_24_gram726_run0 := by decide +kernel

private theorem box12112_24_gram726_run : box12112_24_gram724_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b3729362a1526532b1325132a2b12130) = box12112_24_gram726_run0 :=
  box12112_24_gram726_run0_eq

def box12112_24_gram726 : Tree 12 := .close 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b3729362a1526532b1325132a2b12130
private theorem box12112_24_gram726_checked : box12112_24_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram724_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram726_run (by decide +kernel)

def box12112_24_gram724 : Tree 12 := .split 36 0xb1a5a1949183b563b263b3729362b132927172859183b263b37293627521b263b3727132b263b3727285b263b372927175217285b263b37271327521728575217283718381528132 2 3 (58586551798106) box12112_24_gram725 box12112_24_gram726
private theorem box12112_24_gram724_checked : box12112_24_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram723_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram724_run box12112_24_gram724_left_eq box12112_24_gram724_right_eq box12112_24_gram725_checked box12112_24_gram726_checked

private def box12112_24_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram723_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251baa152a2b1b1a5a1949183b563b2639362a152b1329271a2859183b3729362a8b5b873b863b563b263b372b263b372863265327132513292717283538286528132))).map Grid.toRows)
private def box12112_24_gram727_run0 : Option (Grid 12) := box12112_24_gram727_run0Rows.map Grid.ofRows
private theorem box12112_24_gram727_run0_eq : (box12112_24_gram723_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251baa152a2b1b1a5a1949183b563b2639362a152b1329271a2859183b3729362a8b5b873b863b563b263b372b263b372863265327132513292717283538286528132)) = box12112_24_gram727_run0 := by decide +kernel

private def box12112_24_gram727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram727_run0.bind (run row12112Orientation.signs 5 0xb1a5a1949183815251ba))).map Grid.toRows)
private def box12112_24_gram727_run32 : Option (Grid 12) := box12112_24_gram727_run32Rows.map Grid.ofRows
private theorem box12112_24_gram727_run32_eq : (box12112_24_gram727_run0.bind (run row12112Orientation.signs 5 0xb1a5a1949183815251ba)) = box12112_24_gram727_run32 := by decide +kernel

private theorem box12112_24_gram727_run : box12112_24_gram723_right.bind (run row12112Orientation.signs 37 0xb1a5a1949183815251baa152a2b1b1a5a1949183b563b2639362a152b1329271a2859183b3729362a8b5b873b863b563b263b372b263b372863265327132513292717283538286528132) = box12112_24_gram727_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a5a1949183815251baa152a2b1b1a5a1949183b563b2639362a152b1329271a2859183b3729362a8b5b873b863b563b263b372b263b372863265327132513292717283538286528132 box12112_24_gram727_run0_eq (box12112_24_gram727_run32_eq)

def box12112_24_gram727 : Tree 12 := .close 37 0xb1a5a1949183815251baa152a2b1b1a5a1949183b563b2639362a152b1329271a2859183b3729362a8b5b873b863b563b263b372b263b372863265327132513292717283538286528132
private theorem box12112_24_gram727_checked : box12112_24_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram723_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram727_run (by decide +kernel)

def box12112_24_gram723 : Tree 12 := .split 2 0xb2636532 2 8 (-128860601135486) box12112_24_gram724 box12112_24_gram727
private theorem box12112_24_gram723_checked : box12112_24_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram722_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram723_run box12112_24_gram723_left_eq box12112_24_gram723_right_eq box12112_24_gram724_checked box12112_24_gram727_checked

private def box12112_24_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram722_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372728575637683b2636532))).map Grid.toRows)
private def box12112_24_gram728_run0 : Option (Grid 12) := box12112_24_gram728_run0Rows.map Grid.ofRows
private theorem box12112_24_gram728_run0_eq : (box12112_24_gram722_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372728575637683b2636532)) = box12112_24_gram728_run0 := by decide +kernel

private theorem box12112_24_gram728_run : box12112_24_gram722_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372728575637683b2636532) = box12112_24_gram728_run0 :=
  box12112_24_gram728_run0_eq

private def box12112_24_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram728_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram728_left : Option (Grid 12) := box12112_24_gram728_leftRows.map Grid.ofRows
private theorem box12112_24_gram728_left_eq : splitChild? row12112Orientation.signs box12112_24_gram728_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram728_left := by decide +kernel

private def box12112_24_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram728_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram728_right : Option (Grid 12) := box12112_24_gram728_rightRows.map Grid.ofRows
private theorem box12112_24_gram728_right_eq : splitChild? row12112Orientation.signs box12112_24_gram728_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram728_right := by decide +kernel

private def box12112_24_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram728_left.bind (run row12112Orientation.signs 16 0x7285b263b37275217285b263b372b263b372713275217285b263b37275217283))).map Grid.toRows)
private def box12112_24_gram729_run0 : Option (Grid 12) := box12112_24_gram729_run0Rows.map Grid.ofRows
private theorem box12112_24_gram729_run0_eq : (box12112_24_gram728_left.bind (run row12112Orientation.signs 16 0x7285b263b37275217285b263b372b263b372713275217285b263b37275217283)) = box12112_24_gram729_run0 := by decide +kernel

private theorem box12112_24_gram729_run : box12112_24_gram728_left.bind (run row12112Orientation.signs 16 0x7285b263b37275217285b263b372b263b372713275217285b263b37275217283) = box12112_24_gram729_run0 :=
  box12112_24_gram729_run0_eq

private def box12112_24_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram729_run0 0 0 2 3 (58586551798106) false).map Grid.toRows)
private def box12112_24_gram729_left : Option (Grid 12) := box12112_24_gram729_leftRows.map Grid.ofRows
private theorem box12112_24_gram729_left_eq : splitChild? row12112Orientation.signs box12112_24_gram729_run0 0 0 2 3 (58586551798106) false = box12112_24_gram729_left := by decide +kernel

private def box12112_24_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram729_run0 0 0 2 3 (58586551798106) true).map Grid.toRows)
private def box12112_24_gram729_right : Option (Grid 12) := box12112_24_gram729_rightRows.map Grid.ofRows
private theorem box12112_24_gram729_right_eq : splitChild? row12112Orientation.signs box12112_24_gram729_run0 0 0 2 3 (58586551798106) true = box12112_24_gram729_right := by decide +kernel

private def box12112_24_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram729_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472839183b563b3729362653281327132513292712130))).map Grid.toRows)
private def box12112_24_gram730_run0 : Option (Grid 12) := box12112_24_gram730_run0Rows.map Grid.ofRows
private theorem box12112_24_gram730_run0_eq : (box12112_24_gram729_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472839183b563b3729362653281327132513292712130)) = box12112_24_gram730_run0 := by decide +kernel

private theorem box12112_24_gram730_run : box12112_24_gram729_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472839183b563b3729362653281327132513292712130) = box12112_24_gram730_run0 :=
  box12112_24_gram730_run0_eq

def box12112_24_gram730 : Tree 12 := .close 14 0x21b7b1a5a19472839183b563b3729362653281327132513292712130
private theorem box12112_24_gram730_checked : box12112_24_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram729_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram730_run (by decide +kernel)

private def box12112_24_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram729_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_24_gram731_run0 : Option (Grid 12) := box12112_24_gram731_run0Rows.map Grid.ofRows
private theorem box12112_24_gram731_run0_eq : (box12112_24_gram729_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130)) = box12112_24_gram731_run0 := by decide +kernel

private theorem box12112_24_gram731_run : box12112_24_gram729_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130) = box12112_24_gram731_run0 :=
  box12112_24_gram731_run0_eq

def box12112_24_gram731 : Tree 12 := .close 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130
private theorem box12112_24_gram731_checked : box12112_24_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram729_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram731_run (by decide +kernel)

def box12112_24_gram729 : Tree 12 := .split 16 0x7285b263b37275217285b263b372b263b372713275217285b263b37275217283 2 3 (58586551798106) box12112_24_gram730 box12112_24_gram731
private theorem box12112_24_gram729_checked : box12112_24_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram728_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram729_run box12112_24_gram729_left_eq box12112_24_gram729_right_eq box12112_24_gram730_checked box12112_24_gram731_checked

private def box12112_24_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram728_right.bind (run row12112Orientation.signs 28 0xb1a5a1949183815251bab563b3729362a152b1329271a2b8a8b5b873b863b563b263b372b263b3728632653251327283b2635382b3728652))).map Grid.toRows)
private def box12112_24_gram732_run0 : Option (Grid 12) := box12112_24_gram732_run0Rows.map Grid.ofRows
private theorem box12112_24_gram732_run0_eq : (box12112_24_gram728_right.bind (run row12112Orientation.signs 28 0xb1a5a1949183815251bab563b3729362a152b1329271a2b8a8b5b873b863b563b263b372b263b3728632653251327283b2635382b3728652)) = box12112_24_gram732_run0 := by decide +kernel

private theorem box12112_24_gram732_run : box12112_24_gram728_right.bind (run row12112Orientation.signs 28 0xb1a5a1949183815251bab563b3729362a152b1329271a2b8a8b5b873b863b563b263b372b263b3728632653251327283b2635382b3728652) = box12112_24_gram732_run0 :=
  box12112_24_gram732_run0_eq

def box12112_24_gram732 : Tree 12 := .close 28 0xb1a5a1949183815251bab563b3729362a152b1329271a2b8a8b5b873b863b563b263b372b263b3728632653251327283b2635382b3728652
private theorem box12112_24_gram732_checked : box12112_24_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram728_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram732_run (by decide +kernel)

def box12112_24_gram728 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372b263b372728575637683b2636532 2 8 (-128860601135486) box12112_24_gram729 box12112_24_gram732
private theorem box12112_24_gram728_checked : box12112_24_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram722_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram728_run box12112_24_gram728_left_eq box12112_24_gram728_right_eq box12112_24_gram729_checked box12112_24_gram732_checked

def box12112_24_gram722 : Tree 12 := .split 8 0x72857521728575217283b16251322130 3 6 (31084252076401) box12112_24_gram723 box12112_24_gram728
private theorem box12112_24_gram722_checked : box12112_24_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram721_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram722_run box12112_24_gram722_left_eq box12112_24_gram722_right_eq box12112_24_gram723_checked box12112_24_gram728_checked

private def box12112_24_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram721_right.bind (run row12112Orientation.signs 11 0x7285927175217285752172834253b162813251322130))).map Grid.toRows)
private def box12112_24_gram733_run0 : Option (Grid 12) := box12112_24_gram733_run0Rows.map Grid.ofRows
private theorem box12112_24_gram733_run0_eq : (box12112_24_gram721_right.bind (run row12112Orientation.signs 11 0x7285927175217285752172834253b162813251322130)) = box12112_24_gram733_run0 := by decide +kernel

private theorem box12112_24_gram733_run : box12112_24_gram721_right.bind (run row12112Orientation.signs 11 0x7285927175217285752172834253b162813251322130) = box12112_24_gram733_run0 :=
  box12112_24_gram733_run0_eq

private def box12112_24_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram733_run0 0 0 3 6 (31084252076401) false).map Grid.toRows)
private def box12112_24_gram733_left : Option (Grid 12) := box12112_24_gram733_leftRows.map Grid.ofRows
private theorem box12112_24_gram733_left_eq : splitChild? row12112Orientation.signs box12112_24_gram733_run0 0 0 3 6 (31084252076401) false = box12112_24_gram733_left := by decide +kernel

private def box12112_24_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram733_run0 0 0 3 6 (31084252076401) true).map Grid.toRows)
private def box12112_24_gram733_right : Option (Grid 12) := box12112_24_gram733_rightRows.map Grid.ofRows
private theorem box12112_24_gram733_right_eq : splitChild? row12112Orientation.signs box12112_24_gram733_run0 0 0 3 6 (31084252076401) true = box12112_24_gram733_right := by decide +kernel

private def box12112_24_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram733_left.bind (run row12112Orientation.signs 12 0x869090717063a19476839183867393629062863261326032))).map Grid.toRows)
private def box12112_24_gram734_run0 : Option (Grid 12) := box12112_24_gram734_run0Rows.map Grid.ofRows
private theorem box12112_24_gram734_run0_eq : (box12112_24_gram733_left.bind (run row12112Orientation.signs 12 0x869090717063a19476839183867393629062863261326032)) = box12112_24_gram734_run0 := by decide +kernel

private theorem box12112_24_gram734_run : box12112_24_gram733_left.bind (run row12112Orientation.signs 12 0x869090717063a19476839183867393629062863261326032) = box12112_24_gram734_run0 :=
  box12112_24_gram734_run0_eq

private def box12112_24_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram734_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram734_left : Option (Grid 12) := box12112_24_gram734_leftRows.map Grid.ofRows
private theorem box12112_24_gram734_left_eq : splitChild? row12112Orientation.signs box12112_24_gram734_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram734_left := by decide +kernel

private def box12112_24_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram734_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram734_right : Option (Grid 12) := box12112_24_gram734_rightRows.map Grid.ofRows
private theorem box12112_24_gram734_right_eq : splitChild? row12112Orientation.signs box12112_24_gram734_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram734_right := by decide +kernel

private def box12112_24_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram734_left.bind (run row12112Orientation.signs 15 0x861061988196819391838692936292719286728391837183815286328132))).map Grid.toRows)
private def box12112_24_gram735_run0 : Option (Grid 12) := box12112_24_gram735_run0Rows.map Grid.ofRows
private theorem box12112_24_gram735_run0_eq : (box12112_24_gram734_left.bind (run row12112Orientation.signs 15 0x861061988196819391838692936292719286728391837183815286328132)) = box12112_24_gram735_run0 := by decide +kernel

private theorem box12112_24_gram735_run : box12112_24_gram734_left.bind (run row12112Orientation.signs 15 0x861061988196819391838692936292719286728391837183815286328132) = box12112_24_gram735_run0 :=
  box12112_24_gram735_run0_eq

def box12112_24_gram735 : Tree 12 := .close 15 0x861061988196819391838692936292719286728391837183815286328132
private theorem box12112_24_gram735_checked : box12112_24_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram734_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram735_run (by decide +kernel)

private def box12112_24_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram734_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372728575217183b2638152))).map Grid.toRows)
private def box12112_24_gram736_run0 : Option (Grid 12) := box12112_24_gram736_run0Rows.map Grid.ofRows
private theorem box12112_24_gram736_run0_eq : (box12112_24_gram734_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372728575217183b2638152)) = box12112_24_gram736_run0 := by decide +kernel

private theorem box12112_24_gram736_run : box12112_24_gram734_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372728575217183b2638152) = box12112_24_gram736_run0 :=
  box12112_24_gram736_run0_eq

private def box12112_24_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram736_run0 0 0 2 3 (71385907923566) false).map Grid.toRows)
private def box12112_24_gram736_left : Option (Grid 12) := box12112_24_gram736_leftRows.map Grid.ofRows
private theorem box12112_24_gram736_left_eq : splitChild? row12112Orientation.signs box12112_24_gram736_run0 0 0 2 3 (71385907923566) false = box12112_24_gram736_left := by decide +kernel

private def box12112_24_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram736_run0 0 0 2 3 (71385907923566) true).map Grid.toRows)
private def box12112_24_gram736_right : Option (Grid 12) := box12112_24_gram736_rightRows.map Grid.ofRows
private theorem box12112_24_gram736_right_eq : splitChild? row12112Orientation.signs box12112_24_gram736_run0 0 0 2 3 (71385907923566) true = box12112_24_gram736_right := by decide +kernel

private def box12112_24_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram736_left.bind (run row12112Orientation.signs 29 0xb1a4a194a982b172a152b432a2b192714321b1a5b563b2634253b372b172713243915461a251421072839183b263b37293626532613251322130))).map Grid.toRows)
private def box12112_24_gram737_run0 : Option (Grid 12) := box12112_24_gram737_run0Rows.map Grid.ofRows
private theorem box12112_24_gram737_run0_eq : (box12112_24_gram736_left.bind (run row12112Orientation.signs 29 0xb1a4a194a982b172a152b432a2b192714321b1a5b563b2634253b372b172713243915461a251421072839183b263b37293626532613251322130)) = box12112_24_gram737_run0 := by decide +kernel

private theorem box12112_24_gram737_run : box12112_24_gram736_left.bind (run row12112Orientation.signs 29 0xb1a4a194a982b172a152b432a2b192714321b1a5b563b2634253b372b172713243915461a251421072839183b263b37293626532613251322130) = box12112_24_gram737_run0 :=
  box12112_24_gram737_run0_eq

def box12112_24_gram737 : Tree 12 := .close 29 0xb1a4a194a982b172a152b432a2b192714321b1a5b563b2634253b372b172713243915461a251421072839183b263b37293626532613251322130
private theorem box12112_24_gram737_checked : box12112_24_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram736_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram737_run (by decide +kernel)

private def box12112_24_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram736_right.bind (run row12112Orientation.signs 32 0x864186908490819681939183816380639362906290714031869092867063763284914391927190719031869072839183718370639362906281528052863276328132613251326032503292712130))).map Grid.toRows)
private def box12112_24_gram738_run0 : Option (Grid 12) := box12112_24_gram738_run0Rows.map Grid.ofRows
private theorem box12112_24_gram738_run0_eq : (box12112_24_gram736_right.bind (run row12112Orientation.signs 32 0x864186908490819681939183816380639362906290714031869092867063763284914391927190719031869072839183718370639362906281528052863276328132613251326032503292712130)) = box12112_24_gram738_run0 := by decide +kernel

private def box12112_24_gram738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram738_run0.bind (run row12112Orientation.signs 7 0x8641869084908196819391838163))).map Grid.toRows)
private def box12112_24_gram738_run32 : Option (Grid 12) := box12112_24_gram738_run32Rows.map Grid.ofRows
private theorem box12112_24_gram738_run32_eq : (box12112_24_gram738_run0.bind (run row12112Orientation.signs 7 0x8641869084908196819391838163)) = box12112_24_gram738_run32 := by decide +kernel

private theorem box12112_24_gram738_run : box12112_24_gram736_right.bind (run row12112Orientation.signs 39 0x864186908490819681939183816380639362906290714031869092867063763284914391927190719031869072839183718370639362906281528052863276328132613251326032503292712130) = box12112_24_gram738_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x864186908490819681939183816380639362906290714031869092867063763284914391927190719031869072839183718370639362906281528052863276328132613251326032503292712130 box12112_24_gram738_run0_eq (box12112_24_gram738_run32_eq)

def box12112_24_gram738 : Tree 12 := .close 39 0x864186908490819681939183816380639362906290714031869092867063763284914391927190719031869072839183718370639362906281528052863276328132613251326032503292712130
private theorem box12112_24_gram738_checked : box12112_24_gram738.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram736_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram738_run (by decide +kernel)

def box12112_24_gram736 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372b263b372728575217183b2638152 2 3 (71385907923566) box12112_24_gram737 box12112_24_gram738
private theorem box12112_24_gram736_checked : box12112_24_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram734_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram736_run box12112_24_gram736_left_eq box12112_24_gram736_right_eq box12112_24_gram737_checked box12112_24_gram738_checked

def box12112_24_gram734 : Tree 12 := .split 12 0x869090717063a19476839183867393629062863261326032 2 8 (-128860601135486) box12112_24_gram735 box12112_24_gram736
private theorem box12112_24_gram734_checked : box12112_24_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram733_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram734_run box12112_24_gram734_left_eq box12112_24_gram734_right_eq box12112_24_gram735_checked box12112_24_gram736_checked

private def box12112_24_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram733_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b3728673b263936276326032))).map Grid.toRows)
private def box12112_24_gram739_run0 : Option (Grid 12) := box12112_24_gram739_run0Rows.map Grid.ofRows
private theorem box12112_24_gram739_run0_eq : (box12112_24_gram733_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b3728673b263936276326032)) = box12112_24_gram739_run0 := by decide +kernel

private theorem box12112_24_gram739_run : box12112_24_gram733_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b3728673b263936276326032) = box12112_24_gram739_run0 :=
  box12112_24_gram739_run0_eq

private def box12112_24_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram739_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram739_left : Option (Grid 12) := box12112_24_gram739_leftRows.map Grid.ofRows
private theorem box12112_24_gram739_left_eq : splitChild? row12112Orientation.signs box12112_24_gram739_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram739_left := by decide +kernel

private def box12112_24_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram739_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram739_right : Option (Grid 12) := box12112_24_gram739_rightRows.map Grid.ofRows
private theorem box12112_24_gram739_right_eq : splitChild? row12112Orientation.signs box12112_24_gram739_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram739_right := by decide +kernel

private def box12112_24_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram739_left.bind (run row12112Orientation.signs 32 0xb1424251b241b421421054ba42969286b563b2636582b372b172b432439140318690643042109183b263b372936243919071903140319286728591838673b2637063b37293627632439192717521928672857683728391837183b263b372815286328132))).map Grid.toRows)
private def box12112_24_gram740_run0 : Option (Grid 12) := box12112_24_gram740_run0Rows.map Grid.ofRows
private theorem box12112_24_gram740_run0_eq : (box12112_24_gram739_left.bind (run row12112Orientation.signs 32 0xb1424251b241b421421054ba42969286b563b2636582b372b172b432439140318690643042109183b263b372936243919071903140319286728591838673b2637063b37293627632439192717521928672857683728391837183b263b372815286328132)) = box12112_24_gram740_run0 := by decide +kernel

private def box12112_24_gram740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram740_run0.bind (run row12112Orientation.signs 18 0xb1424251b241b421421054ba42969286b563b2636582b372b172b4324391403186906430))).map Grid.toRows)
private def box12112_24_gram740_run32 : Option (Grid 12) := box12112_24_gram740_run32Rows.map Grid.ofRows
private theorem box12112_24_gram740_run32_eq : (box12112_24_gram740_run0.bind (run row12112Orientation.signs 18 0xb1424251b241b421421054ba42969286b563b2636582b372b172b4324391403186906430)) = box12112_24_gram740_run32 := by decide +kernel

private theorem box12112_24_gram740_run : box12112_24_gram739_left.bind (run row12112Orientation.signs 50 0xb1424251b241b421421054ba42969286b563b2636582b372b172b432439140318690643042109183b263b372936243919071903140319286728591838673b2637063b37293627632439192717521928672857683728391837183b263b372815286328132) = box12112_24_gram740_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb1424251b241b421421054ba42969286b563b2636582b372b172b432439140318690643042109183b263b372936243919071903140319286728591838673b2637063b37293627632439192717521928672857683728391837183b263b372815286328132 box12112_24_gram740_run0_eq (box12112_24_gram740_run32_eq)

def box12112_24_gram740 : Tree 12 := .close 50 0xb1424251b241b421421054ba42969286b563b2636582b372b172b432439140318690643042109183b263b372936243919071903140319286728591838673b2637063b37293627632439192717521928672857683728391837183b263b372815286328132
private theorem box12112_24_gram740_checked : box12112_24_gram740.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram739_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram740_run (by decide +kernel)

private def box12112_24_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram739_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b3724031b263b372439172859362927175219183718381528132))).map Grid.toRows)
private def box12112_24_gram741_run0 : Option (Grid 12) := box12112_24_gram741_run0Rows.map Grid.ofRows
private theorem box12112_24_gram741_run0_eq : (box12112_24_gram739_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b3724031b263b372439172859362927175219183718381528132)) = box12112_24_gram741_run0 := by decide +kernel

private theorem box12112_24_gram741_run : box12112_24_gram739_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b3724031b263b372439172859362927175219183718381528132) = box12112_24_gram741_run0 :=
  box12112_24_gram741_run0_eq

private def box12112_24_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram741_run0 0 0 2 3 (71385907923566) false).map Grid.toRows)
private def box12112_24_gram741_left : Option (Grid 12) := box12112_24_gram741_leftRows.map Grid.ofRows
private theorem box12112_24_gram741_left_eq : splitChild? row12112Orientation.signs box12112_24_gram741_run0 0 0 2 3 (71385907923566) false = box12112_24_gram741_left := by decide +kernel

private def box12112_24_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram741_run0 0 0 2 3 (71385907923566) true).map Grid.toRows)
private def box12112_24_gram741_right : Option (Grid 12) := box12112_24_gram741_rightRows.map Grid.ofRows
private theorem box12112_24_gram741_right_eq : splitChild? row12112Orientation.signs box12112_24_gram741_run0 0 0 2 3 (71385907923566) true = box12112_24_gram741_right := by decide +kernel

private def box12112_24_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram741_left.bind (run row12112Orientation.signs 26 0xb142b43242b1425154ba51bab1a5b563b263b372b172b432713243914210a19472839183b263b372936265328132513292712130))).map Grid.toRows)
private def box12112_24_gram742_run0 : Option (Grid 12) := box12112_24_gram742_run0Rows.map Grid.ofRows
private theorem box12112_24_gram742_run0_eq : (box12112_24_gram741_left.bind (run row12112Orientation.signs 26 0xb142b43242b1425154ba51bab1a5b563b263b372b172b432713243914210a19472839183b263b372936265328132513292712130)) = box12112_24_gram742_run0 := by decide +kernel

private theorem box12112_24_gram742_run : box12112_24_gram741_left.bind (run row12112Orientation.signs 26 0xb142b43242b1425154ba51bab1a5b563b263b372b172b432713243914210a19472839183b263b372936265328132513292712130) = box12112_24_gram742_run0 :=
  box12112_24_gram742_run0_eq

def box12112_24_gram742 : Tree 12 := .close 26 0xb142b43242b1425154ba51bab1a5b563b263b372b172b432713243914210a19472839183b263b372936265328132513292712130
private theorem box12112_24_gram742_checked : box12112_24_gram742.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram741_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram742_run (by decide +kernel)

private def box12112_24_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram741_right.bind (run row12112Orientation.signs 32 0xb241b4214230431042964096b263b372b172b4329071645142514031432154ba7285b563b263b372b432703243917521421072839183718342539362906281526532813261325132603292712130))).map Grid.toRows)
private def box12112_24_gram743_run0 : Option (Grid 12) := box12112_24_gram743_run0Rows.map Grid.ofRows
private theorem box12112_24_gram743_run0_eq : (box12112_24_gram741_right.bind (run row12112Orientation.signs 32 0xb241b4214230431042964096b263b372b172b4329071645142514031432154ba7285b563b263b372b432703243917521421072839183718342539362906281526532813261325132603292712130)) = box12112_24_gram743_run0 := by decide +kernel

private def box12112_24_gram743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram743_run0.bind (run row12112Orientation.signs 7 0xb241b4214230431042964096b263))).map Grid.toRows)
private def box12112_24_gram743_run32 : Option (Grid 12) := box12112_24_gram743_run32Rows.map Grid.ofRows
private theorem box12112_24_gram743_run32_eq : (box12112_24_gram743_run0.bind (run row12112Orientation.signs 7 0xb241b4214230431042964096b263)) = box12112_24_gram743_run32 := by decide +kernel

private theorem box12112_24_gram743_run : box12112_24_gram741_right.bind (run row12112Orientation.signs 39 0xb241b4214230431042964096b263b372b172b4329071645142514031432154ba7285b563b263b372b432703243917521421072839183718342539362906281526532813261325132603292712130) = box12112_24_gram743_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb241b4214230431042964096b263b372b172b4329071645142514031432154ba7285b563b263b372b432703243917521421072839183718342539362906281526532813261325132603292712130 box12112_24_gram743_run0_eq (box12112_24_gram743_run32_eq)

def box12112_24_gram743 : Tree 12 := .close 39 0xb241b4214230431042964096b263b372b172b4329071645142514031432154ba7285b563b263b372b432703243917521421072839183718342539362906281526532813261325132603292712130
private theorem box12112_24_gram743_checked : box12112_24_gram743.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram741_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram743_run (by decide +kernel)

def box12112_24_gram741 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b3724031b263b372439172859362927175219183718381528132 2 3 (71385907923566) box12112_24_gram742 box12112_24_gram743
private theorem box12112_24_gram741_checked : box12112_24_gram741.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram739_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram741_run box12112_24_gram741_left_eq box12112_24_gram741_right_eq box12112_24_gram742_checked box12112_24_gram743_checked

def box12112_24_gram739 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372b263b3728673b263936276326032 2 8 (-128860601135486) box12112_24_gram740 box12112_24_gram741
private theorem box12112_24_gram739_checked : box12112_24_gram739.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram733_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram739_run box12112_24_gram739_left_eq box12112_24_gram739_right_eq box12112_24_gram740_checked box12112_24_gram741_checked

def box12112_24_gram733 : Tree 12 := .split 11 0x7285927175217285752172834253b162813251322130 3 6 (31084252076401) box12112_24_gram734 box12112_24_gram739
private theorem box12112_24_gram733_checked : box12112_24_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram721_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram733_run box12112_24_gram733_left_eq box12112_24_gram733_right_eq box12112_24_gram734_checked box12112_24_gram739_checked

def box12112_24_gram721 : Tree 12 := .split 0 0x0 2 3 (64986229860836) box12112_24_gram722 box12112_24_gram733
private theorem box12112_24_gram721_checked : box12112_24_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram715_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram721_run box12112_24_gram721_left_eq box12112_24_gram721_right_eq box12112_24_gram722_checked box12112_24_gram733_checked

def box12112_24_gram715 : Tree 12 := .split 5 0x50635162653261326032 2 8 (-140224205541156) box12112_24_gram716 box12112_24_gram721
theorem box12112_24_gram715_checked : box12112_24_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram714_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram715_run box12112_24_gram715_left_eq box12112_24_gram715_right_eq box12112_24_gram716_checked box12112_24_gram721_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
