module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_14_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram632_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram633_run0 : Option (Grid 11) := box36653_14_gram633_run0Rows.map Grid.ofRows
private theorem box36653_14_gram633_run0_eq : (box36653_14_gram632_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram633_run0 := by decide +kernel

private theorem box36653_14_gram633_run : box36653_14_gram632_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram633_run0 :=
  box36653_14_gram633_run0_eq

private def box36653_14_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram633_run0 0 0 0 8 (126695877778564) false).map Grid.toRows)
private def box36653_14_gram633_left : Option (Grid 11) := box36653_14_gram633_leftRows.map Grid.ofRows
private theorem box36653_14_gram633_left_eq : splitChild? row36653Orientation.signs box36653_14_gram633_run0 0 0 0 8 (126695877778564) false = box36653_14_gram633_left := by decide +kernel

private def box36653_14_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram633_run0 0 0 0 8 (126695877778564) true).map Grid.toRows)
private def box36653_14_gram633_right : Option (Grid 11) := box36653_14_gram633_rightRows.map Grid.ofRows
private theorem box36653_14_gram633_right_eq : splitChild? row36653Orientation.signs box36653_14_gram633_run0 0 0 0 8 (126695877778564) true = box36653_14_gram633_right := by decide +kernel

private theorem box36653_14_gram634_run : box36653_14_gram633_left.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram633_left :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram633_left

private def box36653_14_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram633_left 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram634_left : Option (Grid 11) := box36653_14_gram634_leftRows.map Grid.ofRows
private theorem box36653_14_gram634_left_eq : splitChild? row36653Orientation.signs box36653_14_gram633_left 0 0 5 8 (-77382656350752) false = box36653_14_gram634_left := by decide +kernel

private def box36653_14_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram633_left 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram634_right : Option (Grid 11) := box36653_14_gram634_rightRows.map Grid.ofRows
private theorem box36653_14_gram634_right_eq : splitChild? row36653Orientation.signs box36653_14_gram633_left 0 0 5 8 (-77382656350752) true = box36653_14_gram634_right := by decide +kernel

private def box36653_14_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram634_left.bind (run row36653Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36653_14_gram635_run0 : Option (Grid 11) := box36653_14_gram635_run0Rows.map Grid.ofRows
private theorem box36653_14_gram635_run0_eq : (box36653_14_gram634_left.bind (run row36653Orientation.signs 1 0x4251)) = box36653_14_gram635_run0 := by decide +kernel

private theorem box36653_14_gram635_run : box36653_14_gram634_left.bind (run row36653Orientation.signs 1 0x4251) = box36653_14_gram635_run0 :=
  box36653_14_gram635_run0_eq

private def box36653_14_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram635_run0 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram635_left : Option (Grid 11) := box36653_14_gram635_leftRows.map Grid.ofRows
private theorem box36653_14_gram635_left_eq : splitChild? row36653Orientation.signs box36653_14_gram635_run0 0 0 0 5 (163680793849423) false = box36653_14_gram635_left := by decide +kernel

private def box36653_14_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram635_run0 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram635_right : Option (Grid 11) := box36653_14_gram635_rightRows.map Grid.ofRows
private theorem box36653_14_gram635_right_eq : splitChild? row36653Orientation.signs box36653_14_gram635_run0 0 0 0 5 (163680793849423) true = box36653_14_gram635_right := by decide +kernel

private def box36653_14_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram635_left.bind (run row36653Orientation.signs 8 0x618464834380532061203210318081502150))).map Grid.toRows)
private def box36653_14_gram636_run0 : Option (Grid 11) := box36653_14_gram636_run0Rows.map Grid.ofRows
private theorem box36653_14_gram636_run0_eq : (box36653_14_gram635_left.bind (run row36653Orientation.signs 8 0x618464834380532061203210318081502150)) = box36653_14_gram636_run0 := by decide +kernel

private def box36653_14_gram636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram636_run0.bind (run row36653Orientation.signs 1 0x6184))).map Grid.toRows)
private def box36653_14_gram636_run8 : Option (Grid 11) := box36653_14_gram636_run8Rows.map Grid.ofRows
private theorem box36653_14_gram636_run8_eq : (box36653_14_gram636_run0.bind (run row36653Orientation.signs 1 0x6184)) = box36653_14_gram636_run8 := by decide +kernel

private theorem box36653_14_gram636_run : box36653_14_gram635_left.bind (run row36653Orientation.signs 9 0x618464834380532061203210318081502150) = box36653_14_gram636_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x618464834380532061203210318081502150 box36653_14_gram636_run0_eq (box36653_14_gram636_run8_eq)

private def box36653_14_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram636_run8 0 0 0 8 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram636_left : Option (Grid 11) := box36653_14_gram636_leftRows.map Grid.ofRows
private theorem box36653_14_gram636_left_eq : splitChild? row36653Orientation.signs box36653_14_gram636_run8 0 0 0 8 (114367572421611) false = box36653_14_gram636_left := by decide +kernel

private def box36653_14_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram636_run8 0 0 0 8 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram636_right : Option (Grid 11) := box36653_14_gram636_rightRows.map Grid.ofRows
private theorem box36653_14_gram636_right_eq : splitChild? row36653Orientation.signs box36653_14_gram636_run8 0 0 0 8 (114367572421611) true = box36653_14_gram636_right := by decide +kernel

private def box36653_14_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram636_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a3424286a285643142314380318082508150))).map Grid.toRows)
private def box36653_14_gram637_run0 : Option (Grid 11) := box36653_14_gram637_run0Rows.map Grid.ofRows
private theorem box36653_14_gram637_run0_eq : (box36653_14_gram636_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a052a3424286a285643142314380318082508150)) = box36653_14_gram637_run0 := by decide +kernel

private def box36653_14_gram637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram637_run0.bind (run row36653Orientation.signs 5 0x80a5a085a083a052a342))).map Grid.toRows)
private def box36653_14_gram637_run8 : Option (Grid 11) := box36653_14_gram637_run8Rows.map Grid.ofRows
private theorem box36653_14_gram637_run8_eq : (box36653_14_gram637_run0.bind (run row36653Orientation.signs 5 0x80a5a085a083a052a342)) = box36653_14_gram637_run8 := by decide +kernel

private theorem box36653_14_gram637_run : box36653_14_gram636_left.bind (run row36653Orientation.signs 13 0x80a5a085a083a052a3424286a285643142314380318082508150) = box36653_14_gram637_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x80a5a085a083a052a3424286a285643142314380318082508150 box36653_14_gram637_run0_eq (box36653_14_gram637_run8_eq)

def box36653_14_gram637 : Tree 11 := .close 13 0x80a5a085a083a052a3424286a285643142314380318082508150
private theorem box36653_14_gram637_checked : box36653_14_gram637.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram636_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram637_run (by decide +kernel)

private def box36653_14_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram636_right.bind (run row36653Orientation.signs 8 0x5420541050a84286408680a5a085a054a08360524052a34240516531643154314231432143806120821053a84286a2854085a384618460526431658053804380318082508150))).map Grid.toRows)
private def box36653_14_gram638_run0 : Option (Grid 11) := box36653_14_gram638_run0Rows.map Grid.ofRows
private theorem box36653_14_gram638_run0_eq : (box36653_14_gram636_right.bind (run row36653Orientation.signs 8 0x5420541050a84286408680a5a085a054a08360524052a34240516531643154314231432143806120821053a84286a2854085a384618460526431658053804380318082508150)) = box36653_14_gram638_run0 := by decide +kernel

private def box36653_14_gram638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram638_run0.bind (run row36653Orientation.signs 8 0x5420541050a84286408680a5a085a054a08360524052a34240516531643154314231432143806120821053a84286a2854085a3846184))).map Grid.toRows)
private def box36653_14_gram638_run8 : Option (Grid 11) := box36653_14_gram638_run8Rows.map Grid.ofRows
private theorem box36653_14_gram638_run8_eq : (box36653_14_gram638_run0.bind (run row36653Orientation.signs 8 0x5420541050a84286408680a5a085a054a08360524052a34240516531643154314231432143806120821053a84286a2854085a3846184)) = box36653_14_gram638_run8 := by decide +kernel

private def box36653_14_gram638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram638_run8.bind (run row36653Orientation.signs 8 0x5420541050a84286408680a5a085a054a08360524052a3424051653164315431423143214380))).map Grid.toRows)
private def box36653_14_gram638_run16 : Option (Grid 11) := box36653_14_gram638_run16Rows.map Grid.ofRows
private theorem box36653_14_gram638_run16_eq : (box36653_14_gram638_run8.bind (run row36653Orientation.signs 8 0x5420541050a84286408680a5a085a054a08360524052a3424051653164315431423143214380)) = box36653_14_gram638_run16 := by decide +kernel

private def box36653_14_gram638_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram638_run16.bind (run row36653Orientation.signs 8 0x5420541050a84286408680a5a085a054a08360524052))).map Grid.toRows)
private def box36653_14_gram638_run24 : Option (Grid 11) := box36653_14_gram638_run24Rows.map Grid.ofRows
private theorem box36653_14_gram638_run24_eq : (box36653_14_gram638_run16.bind (run row36653Orientation.signs 8 0x5420541050a84286408680a5a085a054a08360524052)) = box36653_14_gram638_run24 := by decide +kernel

private def box36653_14_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram638_run24.bind (run row36653Orientation.signs 3 0x5420541050a8))).map Grid.toRows)
private def box36653_14_gram638_run32 : Option (Grid 11) := box36653_14_gram638_run32Rows.map Grid.ofRows
private theorem box36653_14_gram638_run32_eq : (box36653_14_gram638_run24.bind (run row36653Orientation.signs 3 0x5420541050a8)) = box36653_14_gram638_run32 := by decide +kernel

private theorem box36653_14_gram638_run : box36653_14_gram636_right.bind (run row36653Orientation.signs 35 0x5420541050a84286408680a5a085a054a08360524052a34240516531643154314231432143806120821053a84286a2854085a384618460526431658053804380318082508150) = box36653_14_gram638_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x5420541050a84286408680a5a085a054a08360524052a34240516531643154314231432143806120821053a84286a2854085a384618460526431658053804380318082508150 box36653_14_gram638_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x5420541050a84286408680a5a085a054a08360524052a34240516531643154314231432143806120821053a84286a2854085a3846184 box36653_14_gram638_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x5420541050a84286408680a5a085a054a08360524052a3424051653164315431423143214380 box36653_14_gram638_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x5420541050a84286408680a5a085a054a08360524052 box36653_14_gram638_run24_eq (box36653_14_gram638_run32_eq))))

def box36653_14_gram638 : Tree 11 := .close 35 0x5420541050a84286408680a5a085a054a08360524052a34240516531643154314231432143806120821053a84286a2854085a384618460526431658053804380318082508150
private theorem box36653_14_gram638_checked : box36653_14_gram638.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram636_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram638_run (by decide +kernel)

def box36653_14_gram636 : Tree 11 := .split 9 0x618464834380532061203210318081502150 0 8 (114367572421611) box36653_14_gram637 box36653_14_gram638
private theorem box36653_14_gram636_checked : box36653_14_gram636.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram635_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram636_run box36653_14_gram636_left_eq box36653_14_gram636_right_eq box36653_14_gram637_checked box36653_14_gram638_checked

private def box36653_14_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram635_right.bind (run row36653Orientation.signs 8 0x532061203120618464836032405143803210318081502150))).map Grid.toRows)
private def box36653_14_gram639_run0 : Option (Grid 11) := box36653_14_gram639_run0Rows.map Grid.ofRows
private theorem box36653_14_gram639_run0_eq : (box36653_14_gram635_right.bind (run row36653Orientation.signs 8 0x532061203120618464836032405143803210318081502150)) = box36653_14_gram639_run0 := by decide +kernel

private def box36653_14_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram639_run0.bind (run row36653Orientation.signs 4 0x5320612031206184))).map Grid.toRows)
private def box36653_14_gram639_run8 : Option (Grid 11) := box36653_14_gram639_run8Rows.map Grid.ofRows
private theorem box36653_14_gram639_run8_eq : (box36653_14_gram639_run0.bind (run row36653Orientation.signs 4 0x5320612031206184)) = box36653_14_gram639_run8 := by decide +kernel

private theorem box36653_14_gram639_run : box36653_14_gram635_right.bind (run row36653Orientation.signs 12 0x532061203120618464836032405143803210318081502150) = box36653_14_gram639_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x532061203120618464836032405143803210318081502150 box36653_14_gram639_run0_eq (box36653_14_gram639_run8_eq)

private def box36653_14_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram639_run8 0 0 0 8 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram639_left : Option (Grid 11) := box36653_14_gram639_leftRows.map Grid.ofRows
private theorem box36653_14_gram639_left_eq : splitChild? row36653Orientation.signs box36653_14_gram639_run8 0 0 0 8 (114367572421611) false = box36653_14_gram639_left := by decide +kernel

private def box36653_14_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram639_run8 0 0 0 8 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram639_right : Option (Grid 11) := box36653_14_gram639_rightRows.map Grid.ofRows
private theorem box36653_14_gram639_right_eq : splitChild? row36653Orientation.signs box36653_14_gram639_run8 0 0 0 8 (114367572421611) true = box36653_14_gram639_right := by decide +kernel

private def box36653_14_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram639_left.bind (run row36653Orientation.signs 8 0x805282618241612042104286618440836052405165316431543143214380321053a84286a3846184405164315431548053804380318082508150))).map Grid.toRows)
private def box36653_14_gram640_run0 : Option (Grid 11) := box36653_14_gram640_run0Rows.map Grid.ofRows
private theorem box36653_14_gram640_run0_eq : (box36653_14_gram639_left.bind (run row36653Orientation.signs 8 0x805282618241612042104286618440836052405165316431543143214380321053a84286a3846184405164315431548053804380318082508150)) = box36653_14_gram640_run0 := by decide +kernel

private def box36653_14_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram640_run0.bind (run row36653Orientation.signs 8 0x805282618241612042104286618440836052405165316431543143214380321053a84286a38461844051))).map Grid.toRows)
private def box36653_14_gram640_run8 : Option (Grid 11) := box36653_14_gram640_run8Rows.map Grid.ofRows
private theorem box36653_14_gram640_run8_eq : (box36653_14_gram640_run0.bind (run row36653Orientation.signs 8 0x805282618241612042104286618440836052405165316431543143214380321053a84286a38461844051)) = box36653_14_gram640_run8 := by decide +kernel

private def box36653_14_gram640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram640_run8.bind (run row36653Orientation.signs 8 0x8052826182416120421042866184408360524051653164315431))).map Grid.toRows)
private def box36653_14_gram640_run16 : Option (Grid 11) := box36653_14_gram640_run16Rows.map Grid.ofRows
private theorem box36653_14_gram640_run16_eq : (box36653_14_gram640_run8.bind (run row36653Orientation.signs 8 0x8052826182416120421042866184408360524051653164315431)) = box36653_14_gram640_run16 := by decide +kernel

private def box36653_14_gram640_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram640_run16.bind (run row36653Orientation.signs 5 0x80528261824161204210))).map Grid.toRows)
private def box36653_14_gram640_run24 : Option (Grid 11) := box36653_14_gram640_run24Rows.map Grid.ofRows
private theorem box36653_14_gram640_run24_eq : (box36653_14_gram640_run16.bind (run row36653Orientation.signs 5 0x80528261824161204210)) = box36653_14_gram640_run24 := by decide +kernel

private theorem box36653_14_gram640_run : box36653_14_gram639_left.bind (run row36653Orientation.signs 29 0x805282618241612042104286618440836052405165316431543143214380321053a84286a3846184405164315431548053804380318082508150) = box36653_14_gram640_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x805282618241612042104286618440836052405165316431543143214380321053a84286a3846184405164315431548053804380318082508150 box36653_14_gram640_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x805282618241612042104286618440836052405165316431543143214380321053a84286a38461844051 box36653_14_gram640_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x8052826182416120421042866184408360524051653164315431 box36653_14_gram640_run16_eq (box36653_14_gram640_run24_eq)))

def box36653_14_gram640 : Tree 11 := .close 29 0x805282618241612042104286618440836052405165316431543143214380321053a84286a3846184405164315431548053804380318082508150
private theorem box36653_14_gram640_checked : box36653_14_gram640.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram639_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram640_run (by decide +kernel)

private def box36653_14_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram639_right.bind (run row36653Orientation.signs 8 0x50415460652065104086605240524051653164315431423143806520612053a842864085a384618460526431658053804380318082508150))).map Grid.toRows)
private def box36653_14_gram641_run0 : Option (Grid 11) := box36653_14_gram641_run0Rows.map Grid.ofRows
private theorem box36653_14_gram641_run0_eq : (box36653_14_gram639_right.bind (run row36653Orientation.signs 8 0x50415460652065104086605240524051653164315431423143806520612053a842864085a384618460526431658053804380318082508150)) = box36653_14_gram641_run0 := by decide +kernel

private def box36653_14_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram641_run0.bind (run row36653Orientation.signs 8 0x50415460652065104086605240524051653164315431423143806520612053a842864085a3846184))).map Grid.toRows)
private def box36653_14_gram641_run8 : Option (Grid 11) := box36653_14_gram641_run8Rows.map Grid.ofRows
private theorem box36653_14_gram641_run8_eq : (box36653_14_gram641_run0.bind (run row36653Orientation.signs 8 0x50415460652065104086605240524051653164315431423143806520612053a842864085a3846184)) = box36653_14_gram641_run8 := by decide +kernel

private def box36653_14_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram641_run8.bind (run row36653Orientation.signs 8 0x504154606520651040866052405240516531643154314231))).map Grid.toRows)
private def box36653_14_gram641_run16 : Option (Grid 11) := box36653_14_gram641_run16Rows.map Grid.ofRows
private theorem box36653_14_gram641_run16_eq : (box36653_14_gram641_run8.bind (run row36653Orientation.signs 8 0x504154606520651040866052405240516531643154314231)) = box36653_14_gram641_run16 := by decide +kernel

private def box36653_14_gram641_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram641_run16.bind (run row36653Orientation.signs 4 0x5041546065206510))).map Grid.toRows)
private def box36653_14_gram641_run24 : Option (Grid 11) := box36653_14_gram641_run24Rows.map Grid.ofRows
private theorem box36653_14_gram641_run24_eq : (box36653_14_gram641_run16.bind (run row36653Orientation.signs 4 0x5041546065206510)) = box36653_14_gram641_run24 := by decide +kernel

private theorem box36653_14_gram641_run : box36653_14_gram639_right.bind (run row36653Orientation.signs 28 0x50415460652065104086605240524051653164315431423143806520612053a842864085a384618460526431658053804380318082508150) = box36653_14_gram641_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x50415460652065104086605240524051653164315431423143806520612053a842864085a384618460526431658053804380318082508150 box36653_14_gram641_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x50415460652065104086605240524051653164315431423143806520612053a842864085a3846184 box36653_14_gram641_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x504154606520651040866052405240516531643154314231 box36653_14_gram641_run16_eq (box36653_14_gram641_run24_eq)))

def box36653_14_gram641 : Tree 11 := .close 28 0x50415460652065104086605240524051653164315431423143806520612053a842864085a384618460526431658053804380318082508150
private theorem box36653_14_gram641_checked : box36653_14_gram641.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram639_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram641_run (by decide +kernel)

def box36653_14_gram639 : Tree 11 := .split 12 0x532061203120618464836032405143803210318081502150 0 8 (114367572421611) box36653_14_gram640 box36653_14_gram641
private theorem box36653_14_gram639_checked : box36653_14_gram639.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram635_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram639_run box36653_14_gram639_left_eq box36653_14_gram639_right_eq box36653_14_gram640_checked box36653_14_gram641_checked

def box36653_14_gram635 : Tree 11 := .split 1 0x4251 0 5 (163680793849423) box36653_14_gram636 box36653_14_gram639
private theorem box36653_14_gram635_checked : box36653_14_gram635.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram634_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram635_run box36653_14_gram635_left_eq box36653_14_gram635_right_eq box36653_14_gram636_checked box36653_14_gram639_checked

private def box36653_14_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram634_right.bind (run row36653Orientation.signs 3 0xa083a3844380))).map Grid.toRows)
private def box36653_14_gram642_run0 : Option (Grid 11) := box36653_14_gram642_run0Rows.map Grid.ofRows
private theorem box36653_14_gram642_run0_eq : (box36653_14_gram634_right.bind (run row36653Orientation.signs 3 0xa083a3844380)) = box36653_14_gram642_run0 := by decide +kernel

private theorem box36653_14_gram642_run : box36653_14_gram634_right.bind (run row36653Orientation.signs 3 0xa083a3844380) = box36653_14_gram642_run0 :=
  box36653_14_gram642_run0_eq

private def box36653_14_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram642_run0 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram642_left : Option (Grid 11) := box36653_14_gram642_leftRows.map Grid.ofRows
private theorem box36653_14_gram642_left_eq : splitChild? row36653Orientation.signs box36653_14_gram642_run0 0 0 0 5 (163680793849423) false = box36653_14_gram642_left := by decide +kernel

private def box36653_14_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram642_run0 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram642_right : Option (Grid 11) := box36653_14_gram642_rightRows.map Grid.ofRows
private theorem box36653_14_gram642_right_eq : splitChild? row36653Orientation.signs box36653_14_gram642_run0 0 0 0 5 (163680793849423) true = box36653_14_gram642_right := by decide +kernel

private def box36653_14_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram642_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250))).map Grid.toRows)
private def box36653_14_gram643_run0 : Option (Grid 11) := box36653_14_gram643_run0Rows.map Grid.ofRows
private theorem box36653_14_gram643_run0_eq : (box36653_14_gram642_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250)) = box36653_14_gram643_run0 := by decide +kernel

private theorem box36653_14_gram643_run : box36653_14_gram642_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250) = box36653_14_gram643_run0 :=
  box36653_14_gram643_run0_eq

def box36653_14_gram643 : Tree 11 := .close 7 0x80a5a083a340a085a052a2858250
private theorem box36653_14_gram643_checked : box36653_14_gram643.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram642_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram643_run (by decide +kernel)

private def box36653_14_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram642_right.bind (run row36653Orientation.signs 6 0x531042514051318081502150))).map Grid.toRows)
private def box36653_14_gram644_run0 : Option (Grid 11) := box36653_14_gram644_run0Rows.map Grid.ofRows
private theorem box36653_14_gram644_run0_eq : (box36653_14_gram642_right.bind (run row36653Orientation.signs 6 0x531042514051318081502150)) = box36653_14_gram644_run0 := by decide +kernel

private theorem box36653_14_gram644_run : box36653_14_gram642_right.bind (run row36653Orientation.signs 6 0x531042514051318081502150) = box36653_14_gram644_run0 :=
  box36653_14_gram644_run0_eq

private def box36653_14_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram644_run0 0 0 0 8 (114367572421611) false).map Grid.toRows)
private def box36653_14_gram644_left : Option (Grid 11) := box36653_14_gram644_leftRows.map Grid.ofRows
private theorem box36653_14_gram644_left_eq : splitChild? row36653Orientation.signs box36653_14_gram644_run0 0 0 0 8 (114367572421611) false = box36653_14_gram644_left := by decide +kernel

private def box36653_14_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram644_run0 0 0 0 8 (114367572421611) true).map Grid.toRows)
private def box36653_14_gram644_right : Option (Grid 11) := box36653_14_gram644_rightRows.map Grid.ofRows
private theorem box36653_14_gram644_right_eq : splitChild? row36653Orientation.signs box36653_14_gram644_run0 0 0 0 8 (114367572421611) true = box36653_14_gram644_right := by decide +kernel

private def box36653_14_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram644_left.bind (run row36653Orientation.signs 8 0x8143814231424231432143803210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_14_gram645_run0 : Option (Grid 11) := box36653_14_gram645_run0Rows.map Grid.ofRows
private theorem box36653_14_gram645_run0_eq : (box36653_14_gram644_left.bind (run row36653Orientation.signs 8 0x8143814231424231432143803210428664536582408153804380318082508150)) = box36653_14_gram645_run0 := by decide +kernel

private def box36653_14_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram645_run0.bind (run row36653Orientation.signs 8 0x81438142314242314321438032104286))).map Grid.toRows)
private def box36653_14_gram645_run8 : Option (Grid 11) := box36653_14_gram645_run8Rows.map Grid.ofRows
private theorem box36653_14_gram645_run8_eq : (box36653_14_gram645_run0.bind (run row36653Orientation.signs 8 0x81438142314242314321438032104286)) = box36653_14_gram645_run8 := by decide +kernel

private theorem box36653_14_gram645_run : box36653_14_gram644_left.bind (run row36653Orientation.signs 16 0x8143814231424231432143803210428664536582408153804380318082508150) = box36653_14_gram645_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x8143814231424231432143803210428664536582408153804380318082508150 box36653_14_gram645_run0_eq (box36653_14_gram645_run8_eq)

def box36653_14_gram645 : Tree 11 := .close 16 0x8143814231424231432143803210428664536582408153804380318082508150
private theorem box36653_14_gram645_checked : box36653_14_gram645.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram644_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram645_run (by decide +kernel)

private def box36653_14_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram644_right.bind (run row36653Orientation.signs 8 0x50415420428640836453658282415431423143214380321053a84286a3846483408142314380318082508150))).map Grid.toRows)
private def box36653_14_gram646_run0 : Option (Grid 11) := box36653_14_gram646_run0Rows.map Grid.ofRows
private theorem box36653_14_gram646_run0_eq : (box36653_14_gram644_right.bind (run row36653Orientation.signs 8 0x50415420428640836453658282415431423143214380321053a84286a3846483408142314380318082508150)) = box36653_14_gram646_run0 := by decide +kernel

private def box36653_14_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram646_run0.bind (run row36653Orientation.signs 8 0x50415420428640836453658282415431423143214380321053a84286))).map Grid.toRows)
private def box36653_14_gram646_run8 : Option (Grid 11) := box36653_14_gram646_run8Rows.map Grid.ofRows
private theorem box36653_14_gram646_run8_eq : (box36653_14_gram646_run0.bind (run row36653Orientation.signs 8 0x50415420428640836453658282415431423143214380321053a84286)) = box36653_14_gram646_run8 := by decide +kernel

private def box36653_14_gram646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram646_run8.bind (run row36653Orientation.signs 6 0x504154204286408364536582))).map Grid.toRows)
private def box36653_14_gram646_run16 : Option (Grid 11) := box36653_14_gram646_run16Rows.map Grid.ofRows
private theorem box36653_14_gram646_run16_eq : (box36653_14_gram646_run8.bind (run row36653Orientation.signs 6 0x504154204286408364536582)) = box36653_14_gram646_run16 := by decide +kernel

private theorem box36653_14_gram646_run : box36653_14_gram644_right.bind (run row36653Orientation.signs 22 0x50415420428640836453658282415431423143214380321053a84286a3846483408142314380318082508150) = box36653_14_gram646_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x50415420428640836453658282415431423143214380321053a84286a3846483408142314380318082508150 box36653_14_gram646_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x50415420428640836453658282415431423143214380321053a84286 box36653_14_gram646_run8_eq (box36653_14_gram646_run16_eq))

def box36653_14_gram646 : Tree 11 := .close 22 0x50415420428640836453658282415431423143214380321053a84286a3846483408142314380318082508150
private theorem box36653_14_gram646_checked : box36653_14_gram646.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram644_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram646_run (by decide +kernel)

def box36653_14_gram644 : Tree 11 := .split 6 0x531042514051318081502150 0 8 (114367572421611) box36653_14_gram645 box36653_14_gram646
private theorem box36653_14_gram644_checked : box36653_14_gram644.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram642_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram644_run box36653_14_gram644_left_eq box36653_14_gram644_right_eq box36653_14_gram645_checked box36653_14_gram646_checked

def box36653_14_gram642 : Tree 11 := .split 3 0xa083a3844380 0 5 (163680793849423) box36653_14_gram643 box36653_14_gram644
private theorem box36653_14_gram642_checked : box36653_14_gram642.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram634_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram642_run box36653_14_gram642_left_eq box36653_14_gram642_right_eq box36653_14_gram643_checked box36653_14_gram644_checked

def box36653_14_gram634 : Tree 11 := .split 0 0x0 5 8 (-77382656350752) box36653_14_gram635 box36653_14_gram642
private theorem box36653_14_gram634_checked : box36653_14_gram634.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram633_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram634_run box36653_14_gram634_left_eq box36653_14_gram634_right_eq box36653_14_gram635_checked box36653_14_gram642_checked

private def box36653_14_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram633_right.bind (run row36653Orientation.signs 5 0x32106483408343803180))).map Grid.toRows)
private def box36653_14_gram647_run0 : Option (Grid 11) := box36653_14_gram647_run0Rows.map Grid.ofRows
private theorem box36653_14_gram647_run0_eq : (box36653_14_gram633_right.bind (run row36653Orientation.signs 5 0x32106483408343803180)) = box36653_14_gram647_run0 := by decide +kernel

private theorem box36653_14_gram647_run : box36653_14_gram633_right.bind (run row36653Orientation.signs 5 0x32106483408343803180) = box36653_14_gram647_run0 :=
  box36653_14_gram647_run0_eq

private def box36653_14_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram647_run0 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram647_left : Option (Grid 11) := box36653_14_gram647_leftRows.map Grid.ofRows
private theorem box36653_14_gram647_left_eq : splitChild? row36653Orientation.signs box36653_14_gram647_run0 0 0 5 8 (-77382656350752) false = box36653_14_gram647_left := by decide +kernel

private def box36653_14_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram647_run0 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram647_right : Option (Grid 11) := box36653_14_gram647_rightRows.map Grid.ofRows
private theorem box36653_14_gram647_right_eq : splitChild? row36653Orientation.signs box36653_14_gram647_run0 0 0 5 8 (-77382656350752) true = box36653_14_gram647_right := by decide +kernel

private def box36653_14_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram647_left.bind (run row36653Orientation.signs 8 0x53a8a38443803260643081303120408560526580))).map Grid.toRows)
private def box36653_14_gram648_run0 : Option (Grid 11) := box36653_14_gram648_run0Rows.map Grid.ofRows
private theorem box36653_14_gram648_run0_eq : (box36653_14_gram647_left.bind (run row36653Orientation.signs 8 0x53a8a38443803260643081303120408560526580)) = box36653_14_gram648_run0 := by decide +kernel

private def box36653_14_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram648_run0.bind (run row36653Orientation.signs 2 0x53a8a384))).map Grid.toRows)
private def box36653_14_gram648_run8 : Option (Grid 11) := box36653_14_gram648_run8Rows.map Grid.ofRows
private theorem box36653_14_gram648_run8_eq : (box36653_14_gram648_run0.bind (run row36653Orientation.signs 2 0x53a8a384)) = box36653_14_gram648_run8 := by decide +kernel

private theorem box36653_14_gram648_run : box36653_14_gram647_left.bind (run row36653Orientation.signs 10 0x53a8a38443803260643081303120408560526580) = box36653_14_gram648_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a38443803260643081303120408560526580 box36653_14_gram648_run0_eq (box36653_14_gram648_run8_eq)

private def box36653_14_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram648_run8 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram648_left : Option (Grid 11) := box36653_14_gram648_leftRows.map Grid.ofRows
private theorem box36653_14_gram648_left_eq : splitChild? row36653Orientation.signs box36653_14_gram648_run8 0 0 0 5 (163680793849423) false = box36653_14_gram648_left := by decide +kernel

private def box36653_14_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram648_run8 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram648_right : Option (Grid 11) := box36653_14_gram648_rightRows.map Grid.ofRows
private theorem box36653_14_gram648_right_eq : splitChild? row36653Orientation.signs box36653_14_gram648_run8 0 0 0 5 (163680793849423) true = box36653_14_gram648_right := by decide +kernel

private def box36653_14_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram648_left.bind (run row36653Orientation.signs 8 0x6140612040864063605240516531643154314380536031506520532061203120321053a86184a3546453654360524051543131805360326081306520312053a8a35460525431318053608150215065205320))).map Grid.toRows)
private def box36653_14_gram649_run0 : Option (Grid 11) := box36653_14_gram649_run0Rows.map Grid.ofRows
private theorem box36653_14_gram649_run0_eq : (box36653_14_gram648_left.bind (run row36653Orientation.signs 8 0x6140612040864063605240516531643154314380536031506520532061203120321053a86184a3546453654360524051543131805360326081306520312053a8a35460525431318053608150215065205320)) = box36653_14_gram649_run0 := by decide +kernel

private def box36653_14_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram649_run0.bind (run row36653Orientation.signs 8 0x6140612040864063605240516531643154314380536031506520532061203120321053a86184a3546453654360524051543131805360326081306520312053a8a354))).map Grid.toRows)
private def box36653_14_gram649_run8 : Option (Grid 11) := box36653_14_gram649_run8Rows.map Grid.ofRows
private theorem box36653_14_gram649_run8_eq : (box36653_14_gram649_run0.bind (run row36653Orientation.signs 8 0x6140612040864063605240516531643154314380536031506520532061203120321053a86184a3546453654360524051543131805360326081306520312053a8a354)) = box36653_14_gram649_run8 := by decide +kernel

private def box36653_14_gram649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram649_run8.bind (run row36653Orientation.signs 8 0x6140612040864063605240516531643154314380536031506520532061203120321053a86184a35464536543605240515431))).map Grid.toRows)
private def box36653_14_gram649_run16 : Option (Grid 11) := box36653_14_gram649_run16Rows.map Grid.ofRows
private theorem box36653_14_gram649_run16_eq : (box36653_14_gram649_run8.bind (run row36653Orientation.signs 8 0x6140612040864063605240516531643154314380536031506520532061203120321053a86184a35464536543605240515431)) = box36653_14_gram649_run16 := by decide +kernel

private def box36653_14_gram649_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram649_run16.bind (run row36653Orientation.signs 8 0x61406120408640636052405165316431543143805360315065205320612031203210))).map Grid.toRows)
private def box36653_14_gram649_run24 : Option (Grid 11) := box36653_14_gram649_run24Rows.map Grid.ofRows
private theorem box36653_14_gram649_run24_eq : (box36653_14_gram649_run16.bind (run row36653Orientation.signs 8 0x61406120408640636052405165316431543143805360315065205320612031203210)) = box36653_14_gram649_run24 := by decide +kernel

private def box36653_14_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram649_run24.bind (run row36653Orientation.signs 8 0x614061204086406360524051653164315431))).map Grid.toRows)
private def box36653_14_gram649_run32 : Option (Grid 11) := box36653_14_gram649_run32Rows.map Grid.ofRows
private theorem box36653_14_gram649_run32_eq : (box36653_14_gram649_run24.bind (run row36653Orientation.signs 8 0x614061204086406360524051653164315431)) = box36653_14_gram649_run32 := by decide +kernel

private def box36653_14_gram649_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram649_run32.bind (run row36653Orientation.signs 1 0x6140))).map Grid.toRows)
private def box36653_14_gram649_run40 : Option (Grid 11) := box36653_14_gram649_run40Rows.map Grid.ofRows
private theorem box36653_14_gram649_run40_eq : (box36653_14_gram649_run32.bind (run row36653Orientation.signs 1 0x6140)) = box36653_14_gram649_run40 := by decide +kernel

private theorem box36653_14_gram649_run : box36653_14_gram648_left.bind (run row36653Orientation.signs 41 0x6140612040864063605240516531643154314380536031506520532061203120321053a86184a3546453654360524051543131805360326081306520312053a8a35460525431318053608150215065205320) = box36653_14_gram649_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x6140612040864063605240516531643154314380536031506520532061203120321053a86184a3546453654360524051543131805360326081306520312053a8a35460525431318053608150215065205320 box36653_14_gram649_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x6140612040864063605240516531643154314380536031506520532061203120321053a86184a3546453654360524051543131805360326081306520312053a8a354 box36653_14_gram649_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x6140612040864063605240516531643154314380536031506520532061203120321053a86184a35464536543605240515431 box36653_14_gram649_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x61406120408640636052405165316431543143805360315065205320612031203210 box36653_14_gram649_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x614061204086406360524051653164315431 box36653_14_gram649_run32_eq (box36653_14_gram649_run40_eq)))))

def box36653_14_gram649 : Tree 11 := .close 41 0x6140612040864063605240516531643154314380536031506520532061203120321053a86184a3546453654360524051543131805360326081306520312053a8a35460525431318053608150215065205320
private theorem box36653_14_gram649_checked : box36653_14_gram649.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram648_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram649_run (by decide +kernel)

private def box36653_14_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram648_right.bind (run row36653Orientation.signs 8 0x4086605240516431543165215360316065106143605264314380318081306520532061203120408561846052405165805480815021506520))).map Grid.toRows)
private def box36653_14_gram650_run0 : Option (Grid 11) := box36653_14_gram650_run0Rows.map Grid.ofRows
private theorem box36653_14_gram650_run0_eq : (box36653_14_gram648_right.bind (run row36653Orientation.signs 8 0x4086605240516431543165215360316065106143605264314380318081306520532061203120408561846052405165805480815021506520)) = box36653_14_gram650_run0 := by decide +kernel

private def box36653_14_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram650_run0.bind (run row36653Orientation.signs 8 0x40866052405164315431652153603160651061436052643143803180813065205320612031204085))).map Grid.toRows)
private def box36653_14_gram650_run8 : Option (Grid 11) := box36653_14_gram650_run8Rows.map Grid.ofRows
private theorem box36653_14_gram650_run8_eq : (box36653_14_gram650_run0.bind (run row36653Orientation.signs 8 0x40866052405164315431652153603160651061436052643143803180813065205320612031204085)) = box36653_14_gram650_run8 := by decide +kernel

private def box36653_14_gram650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram650_run8.bind (run row36653Orientation.signs 8 0x408660524051643154316521536031606510614360526431))).map Grid.toRows)
private def box36653_14_gram650_run16 : Option (Grid 11) := box36653_14_gram650_run16Rows.map Grid.ofRows
private theorem box36653_14_gram650_run16_eq : (box36653_14_gram650_run8.bind (run row36653Orientation.signs 8 0x408660524051643154316521536031606510614360526431)) = box36653_14_gram650_run16 := by decide +kernel

private def box36653_14_gram650_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram650_run16.bind (run row36653Orientation.signs 4 0x4086605240516431))).map Grid.toRows)
private def box36653_14_gram650_run24 : Option (Grid 11) := box36653_14_gram650_run24Rows.map Grid.ofRows
private theorem box36653_14_gram650_run24_eq : (box36653_14_gram650_run16.bind (run row36653Orientation.signs 4 0x4086605240516431)) = box36653_14_gram650_run24 := by decide +kernel

private theorem box36653_14_gram650_run : box36653_14_gram648_right.bind (run row36653Orientation.signs 28 0x4086605240516431543165215360316065106143605264314380318081306520532061203120408561846052405165805480815021506520) = box36653_14_gram650_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x4086605240516431543165215360316065106143605264314380318081306520532061203120408561846052405165805480815021506520 box36653_14_gram650_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x40866052405164315431652153603160651061436052643143803180813065205320612031204085 box36653_14_gram650_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x408660524051643154316521536031606510614360526431 box36653_14_gram650_run16_eq (box36653_14_gram650_run24_eq)))

def box36653_14_gram650 : Tree 11 := .close 28 0x4086605240516431543165215360316065106143605264314380318081306520532061203120408561846052405165805480815021506520
private theorem box36653_14_gram650_checked : box36653_14_gram650.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram648_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram650_run (by decide +kernel)

def box36653_14_gram648 : Tree 11 := .split 10 0x53a8a38443803260643081303120408560526580 0 5 (163680793849423) box36653_14_gram649 box36653_14_gram650
private theorem box36653_14_gram648_checked : box36653_14_gram648.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram647_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram648_run box36653_14_gram648_left_eq box36653_14_gram648_right_eq box36653_14_gram649_checked box36653_14_gram650_checked

private theorem box36653_14_gram651_run : box36653_14_gram647_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram647_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram647_right

private def box36653_14_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram647_right 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram651_left : Option (Grid 11) := box36653_14_gram651_leftRows.map Grid.ofRows
private theorem box36653_14_gram651_left_eq : splitChild? row36653Orientation.signs box36653_14_gram647_right 0 0 0 5 (163680793849423) false = box36653_14_gram651_left := by decide +kernel

private def box36653_14_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram647_right 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram651_right : Option (Grid 11) := box36653_14_gram651_rightRows.map Grid.ofRows
private theorem box36653_14_gram651_right_eq : splitChild? row36653Orientation.signs box36653_14_gram647_right 0 0 0 5 (163680793849423) true = box36653_14_gram651_right := by decide +kernel

private def box36653_14_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram651_left.bind (run row36653Orientation.signs 7 0x53a8a38461844380612081505320))).map Grid.toRows)
private def box36653_14_gram652_run0 : Option (Grid 11) := box36653_14_gram652_run0Rows.map Grid.ofRows
private theorem box36653_14_gram652_run0_eq : (box36653_14_gram651_left.bind (run row36653Orientation.signs 7 0x53a8a38461844380612081505320)) = box36653_14_gram652_run0 := by decide +kernel

private theorem box36653_14_gram652_run : box36653_14_gram651_left.bind (run row36653Orientation.signs 7 0x53a8a38461844380612081505320) = box36653_14_gram652_run0 :=
  box36653_14_gram652_run0_eq

private def box36653_14_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram652_run0 0 0 0 8 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram652_left : Option (Grid 11) := box36653_14_gram652_leftRows.map Grid.ofRows
private theorem box36653_14_gram652_left_eq : splitChild? row36653Orientation.signs box36653_14_gram652_run0 0 0 0 8 (139024183135517) false = box36653_14_gram652_left := by decide +kernel

private def box36653_14_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram652_run0 0 0 0 8 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram652_right : Option (Grid 11) := box36653_14_gram652_rightRows.map Grid.ofRows
private theorem box36653_14_gram652_right_eq : splitChild? row36653Orientation.signs box36653_14_gram652_run0 0 0 0 8 (139024183135517) true = box36653_14_gram652_right := by decide +kernel

private def box36653_14_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram652_left.bind (run row36653Orientation.signs 7 0x835053a8a3545431538043803180))).map Grid.toRows)
private def box36653_14_gram653_run0 : Option (Grid 11) := box36653_14_gram653_run0Rows.map Grid.ofRows
private theorem box36653_14_gram653_run0_eq : (box36653_14_gram652_left.bind (run row36653Orientation.signs 7 0x835053a8a3545431538043803180)) = box36653_14_gram653_run0 := by decide +kernel

private theorem box36653_14_gram653_run : box36653_14_gram652_left.bind (run row36653Orientation.signs 7 0x835053a8a3545431538043803180) = box36653_14_gram653_run0 :=
  box36653_14_gram653_run0_eq

def box36653_14_gram653 : Tree 11 := .close 7 0x835053a8a3545431538043803180
private theorem box36653_14_gram653_checked : box36653_14_gram653.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram652_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram653_run (by decide +kernel)

private def box36653_14_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram652_right.bind (run row36653Orientation.signs 8 0x4086648540856584605240524251653164315431315053a842866184a3546431543153804380318082508150))).map Grid.toRows)
private def box36653_14_gram654_run0 : Option (Grid 11) := box36653_14_gram654_run0Rows.map Grid.ofRows
private theorem box36653_14_gram654_run0_eq : (box36653_14_gram652_right.bind (run row36653Orientation.signs 8 0x4086648540856584605240524251653164315431315053a842866184a3546431543153804380318082508150)) = box36653_14_gram654_run0 := by decide +kernel

private def box36653_14_gram654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram654_run0.bind (run row36653Orientation.signs 8 0x4086648540856584605240524251653164315431315053a842866184))).map Grid.toRows)
private def box36653_14_gram654_run8 : Option (Grid 11) := box36653_14_gram654_run8Rows.map Grid.ofRows
private theorem box36653_14_gram654_run8_eq : (box36653_14_gram654_run0.bind (run row36653Orientation.signs 8 0x4086648540856584605240524251653164315431315053a842866184)) = box36653_14_gram654_run8 := by decide +kernel

private def box36653_14_gram654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram654_run8.bind (run row36653Orientation.signs 6 0x408664854085658460524052))).map Grid.toRows)
private def box36653_14_gram654_run16 : Option (Grid 11) := box36653_14_gram654_run16Rows.map Grid.ofRows
private theorem box36653_14_gram654_run16_eq : (box36653_14_gram654_run8.bind (run row36653Orientation.signs 6 0x408664854085658460524052)) = box36653_14_gram654_run16 := by decide +kernel

private theorem box36653_14_gram654_run : box36653_14_gram652_right.bind (run row36653Orientation.signs 22 0x4086648540856584605240524251653164315431315053a842866184a3546431543153804380318082508150) = box36653_14_gram654_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x4086648540856584605240524251653164315431315053a842866184a3546431543153804380318082508150 box36653_14_gram654_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x4086648540856584605240524251653164315431315053a842866184 box36653_14_gram654_run8_eq (box36653_14_gram654_run16_eq))

def box36653_14_gram654 : Tree 11 := .close 22 0x4086648540856584605240524251653164315431315053a842866184a3546431543153804380318082508150
private theorem box36653_14_gram654_checked : box36653_14_gram654.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram652_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram654_run (by decide +kernel)

def box36653_14_gram652 : Tree 11 := .split 7 0x53a8a38461844380612081505320 0 8 (139024183135517) box36653_14_gram653 box36653_14_gram654
private theorem box36653_14_gram652_checked : box36653_14_gram652.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram651_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram652_run box36653_14_gram652_left_eq box36653_14_gram652_right_eq box36653_14_gram653_checked box36653_14_gram654_checked

private def box36653_14_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram651_right.bind (run row36653Orientation.signs 8 0x61846120643153a8a38461846483605243803180815081305320612031204210321065802150))).map Grid.toRows)
private def box36653_14_gram655_run0 : Option (Grid 11) := box36653_14_gram655_run0Rows.map Grid.ofRows
private theorem box36653_14_gram655_run0_eq : (box36653_14_gram651_right.bind (run row36653Orientation.signs 8 0x61846120643153a8a38461846483605243803180815081305320612031204210321065802150)) = box36653_14_gram655_run0 := by decide +kernel

private def box36653_14_gram655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram655_run0.bind (run row36653Orientation.signs 8 0x61846120643153a8a384618464836052438031808150))).map Grid.toRows)
private def box36653_14_gram655_run8 : Option (Grid 11) := box36653_14_gram655_run8Rows.map Grid.ofRows
private theorem box36653_14_gram655_run8_eq : (box36653_14_gram655_run0.bind (run row36653Orientation.signs 8 0x61846120643153a8a384618464836052438031808150)) = box36653_14_gram655_run8 := by decide +kernel

private def box36653_14_gram655_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram655_run8.bind (run row36653Orientation.signs 3 0x618461206431))).map Grid.toRows)
private def box36653_14_gram655_run16 : Option (Grid 11) := box36653_14_gram655_run16Rows.map Grid.ofRows
private theorem box36653_14_gram655_run16_eq : (box36653_14_gram655_run8.bind (run row36653Orientation.signs 3 0x618461206431)) = box36653_14_gram655_run16 := by decide +kernel

private theorem box36653_14_gram655_run : box36653_14_gram651_right.bind (run row36653Orientation.signs 19 0x61846120643153a8a38461846483605243803180815081305320612031204210321065802150) = box36653_14_gram655_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x61846120643153a8a38461846483605243803180815081305320612031204210321065802150 box36653_14_gram655_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x61846120643153a8a384618464836052438031808150 box36653_14_gram655_run8_eq (box36653_14_gram655_run16_eq))

private def box36653_14_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram655_run16 0 0 0 8 (139024183135517) false).map Grid.toRows)
private def box36653_14_gram655_left : Option (Grid 11) := box36653_14_gram655_leftRows.map Grid.ofRows
private theorem box36653_14_gram655_left_eq : splitChild? row36653Orientation.signs box36653_14_gram655_run16 0 0 0 8 (139024183135517) false = box36653_14_gram655_left := by decide +kernel

private def box36653_14_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram655_run16 0 0 0 8 (139024183135517) true).map Grid.toRows)
private def box36653_14_gram655_right : Option (Grid 11) := box36653_14_gram655_rightRows.map Grid.ofRows
private theorem box36653_14_gram655_right_eq : splitChild? row36653Orientation.signs box36653_14_gram655_run16 0 0 0 8 (139024183135517) true = box36653_14_gram655_right := by decide +kernel

private def box36653_14_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram655_left.bind (run row36653Orientation.signs 8 0x8140408664536052405240516531543153a842866184a35465826431543153804380318082508150))).map Grid.toRows)
private def box36653_14_gram656_run0 : Option (Grid 11) := box36653_14_gram656_run0Rows.map Grid.ofRows
private theorem box36653_14_gram656_run0_eq : (box36653_14_gram655_left.bind (run row36653Orientation.signs 8 0x8140408664536052405240516531543153a842866184a35465826431543153804380318082508150)) = box36653_14_gram656_run0 := by decide +kernel

private def box36653_14_gram656_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram656_run0.bind (run row36653Orientation.signs 8 0x8140408664536052405240516531543153a842866184a354))).map Grid.toRows)
private def box36653_14_gram656_run8 : Option (Grid 11) := box36653_14_gram656_run8Rows.map Grid.ofRows
private theorem box36653_14_gram656_run8_eq : (box36653_14_gram656_run0.bind (run row36653Orientation.signs 8 0x8140408664536052405240516531543153a842866184a354)) = box36653_14_gram656_run8 := by decide +kernel

private def box36653_14_gram656_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram656_run8.bind (run row36653Orientation.signs 4 0x8140408664536052))).map Grid.toRows)
private def box36653_14_gram656_run16 : Option (Grid 11) := box36653_14_gram656_run16Rows.map Grid.ofRows
private theorem box36653_14_gram656_run16_eq : (box36653_14_gram656_run8.bind (run row36653Orientation.signs 4 0x8140408664536052)) = box36653_14_gram656_run16 := by decide +kernel

private theorem box36653_14_gram656_run : box36653_14_gram655_left.bind (run row36653Orientation.signs 20 0x8140408664536052405240516531543153a842866184a35465826431543153804380318082508150) = box36653_14_gram656_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x8140408664536052405240516531543153a842866184a35465826431543153804380318082508150 box36653_14_gram656_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x8140408664536052405240516531543153a842866184a354 box36653_14_gram656_run8_eq (box36653_14_gram656_run16_eq))

def box36653_14_gram656 : Tree 11 := .close 20 0x8140408664536052405240516531543153a842866184a35465826431543153804380318082508150
private theorem box36653_14_gram656_checked : box36653_14_gram656.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram655_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram656_run (by decide +kernel)

private def box36653_14_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram655_right.bind (run row36653Orientation.signs 8 0x40866052405165316431543143806520612053a86184a354408360526431543165805380438031808150))).map Grid.toRows)
private def box36653_14_gram657_run0 : Option (Grid 11) := box36653_14_gram657_run0Rows.map Grid.ofRows
private theorem box36653_14_gram657_run0_eq : (box36653_14_gram655_right.bind (run row36653Orientation.signs 8 0x40866052405165316431543143806520612053a86184a354408360526431543165805380438031808150)) = box36653_14_gram657_run0 := by decide +kernel

private def box36653_14_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram657_run0.bind (run row36653Orientation.signs 8 0x40866052405165316431543143806520612053a86184a3544083))).map Grid.toRows)
private def box36653_14_gram657_run8 : Option (Grid 11) := box36653_14_gram657_run8Rows.map Grid.ofRows
private theorem box36653_14_gram657_run8_eq : (box36653_14_gram657_run0.bind (run row36653Orientation.signs 8 0x40866052405165316431543143806520612053a86184a3544083)) = box36653_14_gram657_run8 := by decide +kernel

private def box36653_14_gram657_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram657_run8.bind (run row36653Orientation.signs 5 0x40866052405165316431))).map Grid.toRows)
private def box36653_14_gram657_run16 : Option (Grid 11) := box36653_14_gram657_run16Rows.map Grid.ofRows
private theorem box36653_14_gram657_run16_eq : (box36653_14_gram657_run8.bind (run row36653Orientation.signs 5 0x40866052405165316431)) = box36653_14_gram657_run16 := by decide +kernel

private theorem box36653_14_gram657_run : box36653_14_gram655_right.bind (run row36653Orientation.signs 21 0x40866052405165316431543143806520612053a86184a354408360526431543165805380438031808150) = box36653_14_gram657_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x40866052405165316431543143806520612053a86184a354408360526431543165805380438031808150 box36653_14_gram657_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x40866052405165316431543143806520612053a86184a3544083 box36653_14_gram657_run8_eq (box36653_14_gram657_run16_eq))

def box36653_14_gram657 : Tree 11 := .close 21 0x40866052405165316431543143806520612053a86184a354408360526431543165805380438031808150
private theorem box36653_14_gram657_checked : box36653_14_gram657.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram655_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram657_run (by decide +kernel)

def box36653_14_gram655 : Tree 11 := .split 19 0x61846120643153a8a38461846483605243803180815081305320612031204210321065802150 0 8 (139024183135517) box36653_14_gram656 box36653_14_gram657
private theorem box36653_14_gram655_checked : box36653_14_gram655.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram651_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram655_run box36653_14_gram655_left_eq box36653_14_gram655_right_eq box36653_14_gram656_checked box36653_14_gram657_checked

def box36653_14_gram651 : Tree 11 := .split 0 0x0 0 5 (163680793849423) box36653_14_gram652 box36653_14_gram655
private theorem box36653_14_gram651_checked : box36653_14_gram651.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram647_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram651_run box36653_14_gram651_left_eq box36653_14_gram651_right_eq box36653_14_gram652_checked box36653_14_gram655_checked

def box36653_14_gram647 : Tree 11 := .split 5 0x32106483408343803180 5 8 (-77382656350752) box36653_14_gram648 box36653_14_gram651
private theorem box36653_14_gram647_checked : box36653_14_gram647.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram633_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram647_run box36653_14_gram647_left_eq box36653_14_gram647_right_eq box36653_14_gram648_checked box36653_14_gram651_checked

def box36653_14_gram633 : Tree 11 := .split 1 0x2150 0 8 (126695877778564) box36653_14_gram634 box36653_14_gram647
theorem box36653_14_gram633_checked : box36653_14_gram633.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram632_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram633_run box36653_14_gram633_left_eq box36653_14_gram633_right_eq box36653_14_gram634_checked box36653_14_gram647_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
