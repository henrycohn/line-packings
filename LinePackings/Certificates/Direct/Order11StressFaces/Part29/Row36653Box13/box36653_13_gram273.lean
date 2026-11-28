module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_13_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram272_left.bind (run row36653Orientation.signs 2 0x42512150))).map Grid.toRows)
private def box36653_13_gram273_run0 : Option (Grid 11) := box36653_13_gram273_run0Rows.map Grid.ofRows
private theorem box36653_13_gram273_run0_eq : (box36653_13_gram272_left.bind (run row36653Orientation.signs 2 0x42512150)) = box36653_13_gram273_run0 := by decide +kernel

private theorem box36653_13_gram273_run : box36653_13_gram272_left.bind (run row36653Orientation.signs 2 0x42512150) = box36653_13_gram273_run0 :=
  box36653_13_gram273_run0_eq

private def box36653_13_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram273_run0 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram273_left : Option (Grid 11) := box36653_13_gram273_leftRows.map Grid.ofRows
private theorem box36653_13_gram273_left_eq : splitChild? row36653Orientation.signs box36653_13_gram273_run0 0 0 0 8 (76457783358413) false = box36653_13_gram273_left := by decide +kernel

private def box36653_13_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram273_run0 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram273_right : Option (Grid 11) := box36653_13_gram273_rightRows.map Grid.ofRows
private theorem box36653_13_gram273_right_eq : splitChild? row36653Orientation.signs box36653_13_gram273_run0 0 0 0 8 (76457783358413) true = box36653_13_gram273_right := by decide +kernel

private theorem box36653_13_gram274_run : box36653_13_gram273_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram273_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram273_left

private def box36653_13_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram273_left 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram274_left : Option (Grid 11) := box36653_13_gram274_leftRows.map Grid.ofRows
private theorem box36653_13_gram274_left_eq : splitChild? row36653Orientation.signs box36653_13_gram273_left 0 0 5 8 (-125969007956764) false = box36653_13_gram274_left := by decide +kernel

private def box36653_13_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram273_left 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram274_right : Option (Grid 11) := box36653_13_gram274_rightRows.map Grid.ofRows
private theorem box36653_13_gram274_right_eq : splitChild? row36653Orientation.signs box36653_13_gram273_left 0 0 5 8 (-125969007956764) true = box36653_13_gram274_right := by decide +kernel

private def box36653_13_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram274_left.bind (run row36653Orientation.signs 2 0x605265a8))).map Grid.toRows)
private def box36653_13_gram275_run0 : Option (Grid 11) := box36653_13_gram275_run0Rows.map Grid.ofRows
private theorem box36653_13_gram275_run0_eq : (box36653_13_gram274_left.bind (run row36653Orientation.signs 2 0x605265a8)) = box36653_13_gram275_run0 := by decide +kernel

private theorem box36653_13_gram275_run : box36653_13_gram274_left.bind (run row36653Orientation.signs 2 0x605265a8) = box36653_13_gram275_run0 :=
  box36653_13_gram275_run0_eq

private def box36653_13_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram275_run0 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram275_left : Option (Grid 11) := box36653_13_gram275_leftRows.map Grid.ofRows
private theorem box36653_13_gram275_left_eq : splitChild? row36653Orientation.signs box36653_13_gram275_run0 0 0 0 5 (163102426405524) false = box36653_13_gram275_left := by decide +kernel

private def box36653_13_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram275_run0 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram275_right : Option (Grid 11) := box36653_13_gram275_rightRows.map Grid.ofRows
private theorem box36653_13_gram275_right_eq : splitChild? row36653Orientation.signs box36653_13_gram275_run0 0 0 0 5 (163102426405524) true = box36653_13_gram275_right := by decide +kernel

private def box36653_13_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram275_left.bind (run row36653Orientation.signs 8 0x6184a0526052405154806520605240516520612064a8a685a28560528250815021506520))).map Grid.toRows)
private def box36653_13_gram276_run0 : Option (Grid 11) := box36653_13_gram276_run0Rows.map Grid.ofRows
private theorem box36653_13_gram276_run0_eq : (box36653_13_gram275_left.bind (run row36653Orientation.signs 8 0x6184a0526052405154806520605240516520612064a8a685a28560528250815021506520)) = box36653_13_gram276_run0 := by decide +kernel

private def box36653_13_gram276_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram276_run0.bind (run row36653Orientation.signs 8 0x6184a05260524051548065206052405165206120))).map Grid.toRows)
private def box36653_13_gram276_run8 : Option (Grid 11) := box36653_13_gram276_run8Rows.map Grid.ofRows
private theorem box36653_13_gram276_run8_eq : (box36653_13_gram276_run0.bind (run row36653Orientation.signs 8 0x6184a05260524051548065206052405165206120)) = box36653_13_gram276_run8 := by decide +kernel

private def box36653_13_gram276_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram276_run8.bind (run row36653Orientation.signs 2 0x6184a052))).map Grid.toRows)
private def box36653_13_gram276_run16 : Option (Grid 11) := box36653_13_gram276_run16Rows.map Grid.ofRows
private theorem box36653_13_gram276_run16_eq : (box36653_13_gram276_run8.bind (run row36653Orientation.signs 2 0x6184a052)) = box36653_13_gram276_run16 := by decide +kernel

private theorem box36653_13_gram276_run : box36653_13_gram275_left.bind (run row36653Orientation.signs 18 0x6184a0526052405154806520605240516520612064a8a685a28560528250815021506520) = box36653_13_gram276_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x6184a0526052405154806520605240516520612064a8a685a28560528250815021506520 box36653_13_gram276_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x6184a05260524051548065206052405165206120 box36653_13_gram276_run8_eq (box36653_13_gram276_run16_eq))

private def box36653_13_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram276_run16 0 0 0 8 (64079977208826) false).map Grid.toRows)
private def box36653_13_gram276_left : Option (Grid 11) := box36653_13_gram276_leftRows.map Grid.ofRows
private theorem box36653_13_gram276_left_eq : splitChild? row36653Orientation.signs box36653_13_gram276_run16 0 0 0 8 (64079977208826) false = box36653_13_gram276_left := by decide +kernel

private def box36653_13_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram276_run16 0 0 0 8 (64079977208826) true).map Grid.toRows)
private def box36653_13_gram276_right : Option (Grid 11) := box36653_13_gram276_rightRows.map Grid.ofRows
private theorem box36653_13_gram276_right_eq : splitChild? row36653Orientation.signs box36653_13_gram276_run16 0 0 0 8 (64079977208826) true = box36653_13_gram276_right := by decide +kernel

private def box36653_13_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram276_left.bind (run row36653Orientation.signs 8 0x82618160821021866184643143806180318082508150))).map Grid.toRows)
private def box36653_13_gram277_run0 : Option (Grid 11) := box36653_13_gram277_run0Rows.map Grid.ofRows
private theorem box36653_13_gram277_run0_eq : (box36653_13_gram276_left.bind (run row36653Orientation.signs 8 0x82618160821021866184643143806180318082508150)) = box36653_13_gram277_run0 := by decide +kernel

private def box36653_13_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram277_run0.bind (run row36653Orientation.signs 3 0x826181608210))).map Grid.toRows)
private def box36653_13_gram277_run8 : Option (Grid 11) := box36653_13_gram277_run8Rows.map Grid.ofRows
private theorem box36653_13_gram277_run8_eq : (box36653_13_gram277_run0.bind (run row36653Orientation.signs 3 0x826181608210)) = box36653_13_gram277_run8 := by decide +kernel

private theorem box36653_13_gram277_run : box36653_13_gram276_left.bind (run row36653Orientation.signs 11 0x82618160821021866184643143806180318082508150) = box36653_13_gram277_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x82618160821021866184643143806180318082508150 box36653_13_gram277_run0_eq (box36653_13_gram277_run8_eq)

def box36653_13_gram277 : Tree 11 := .close 11 0x82618160821021866184643143806180318082508150
private theorem box36653_13_gram277_checked : box36653_13_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram276_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram277_run (by decide +kernel)

private def box36653_13_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram276_right.bind (run row36653Orientation.signs 8 0x108660a46184a08381626052a361a68065108210a0856184a154a05440516431548043806180318082508150))).map Grid.toRows)
private def box36653_13_gram278_run0 : Option (Grid 11) := box36653_13_gram278_run0Rows.map Grid.ofRows
private theorem box36653_13_gram278_run0_eq : (box36653_13_gram276_right.bind (run row36653Orientation.signs 8 0x108660a46184a08381626052a361a68065108210a0856184a154a05440516431548043806180318082508150)) = box36653_13_gram278_run0 := by decide +kernel

private def box36653_13_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram278_run0.bind (run row36653Orientation.signs 8 0x108660a46184a08381626052a361a68065108210a0856184a154a054))).map Grid.toRows)
private def box36653_13_gram278_run8 : Option (Grid 11) := box36653_13_gram278_run8Rows.map Grid.ofRows
private theorem box36653_13_gram278_run8_eq : (box36653_13_gram278_run0.bind (run row36653Orientation.signs 8 0x108660a46184a08381626052a361a68065108210a0856184a154a054)) = box36653_13_gram278_run8 := by decide +kernel

private def box36653_13_gram278_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram278_run8.bind (run row36653Orientation.signs 6 0x108660a46184a08381626052))).map Grid.toRows)
private def box36653_13_gram278_run16 : Option (Grid 11) := box36653_13_gram278_run16Rows.map Grid.ofRows
private theorem box36653_13_gram278_run16_eq : (box36653_13_gram278_run8.bind (run row36653Orientation.signs 6 0x108660a46184a08381626052)) = box36653_13_gram278_run16 := by decide +kernel

private theorem box36653_13_gram278_run : box36653_13_gram276_right.bind (run row36653Orientation.signs 22 0x108660a46184a08381626052a361a68065108210a0856184a154a05440516431548043806180318082508150) = box36653_13_gram278_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x108660a46184a08381626052a361a68065108210a0856184a154a05440516431548043806180318082508150 box36653_13_gram278_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x108660a46184a08381626052a361a68065108210a0856184a154a054 box36653_13_gram278_run8_eq (box36653_13_gram278_run16_eq))

def box36653_13_gram278 : Tree 11 := .close 22 0x108660a46184a08381626052a361a68065108210a0856184a154a05440516431548043806180318082508150
private theorem box36653_13_gram278_checked : box36653_13_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram276_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram278_run (by decide +kernel)

def box36653_13_gram276 : Tree 11 := .split 18 0x6184a0526052405154806520605240516520612064a8a685a28560528250815021506520 0 8 (64079977208826) box36653_13_gram277 box36653_13_gram278
private theorem box36653_13_gram276_checked : box36653_13_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram275_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram276_run box36653_13_gram276_left_eq box36653_13_gram276_right_eq box36653_13_gram277_checked box36653_13_gram278_checked

private def box36653_13_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram275_right.bind (run row36653Orientation.signs 8 0xa685605240515480405154806520612064a8a685a052605240515480a285618440518250815021506520))).map Grid.toRows)
private def box36653_13_gram279_run0 : Option (Grid 11) := box36653_13_gram279_run0Rows.map Grid.ofRows
private theorem box36653_13_gram279_run0_eq : (box36653_13_gram275_right.bind (run row36653Orientation.signs 8 0xa685605240515480405154806520612064a8a685a052605240515480a285618440518250815021506520)) = box36653_13_gram279_run0 := by decide +kernel

private def box36653_13_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram279_run0.bind (run row36653Orientation.signs 8 0xa685605240515480405154806520612064a8a685a05260524051))).map Grid.toRows)
private def box36653_13_gram279_run8 : Option (Grid 11) := box36653_13_gram279_run8Rows.map Grid.ofRows
private theorem box36653_13_gram279_run8_eq : (box36653_13_gram279_run0.bind (run row36653Orientation.signs 8 0xa685605240515480405154806520612064a8a685a05260524051)) = box36653_13_gram279_run8 := by decide +kernel

private def box36653_13_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram279_run8.bind (run row36653Orientation.signs 5 0xa6856052405154804051))).map Grid.toRows)
private def box36653_13_gram279_run16 : Option (Grid 11) := box36653_13_gram279_run16Rows.map Grid.ofRows
private theorem box36653_13_gram279_run16_eq : (box36653_13_gram279_run8.bind (run row36653Orientation.signs 5 0xa6856052405154804051)) = box36653_13_gram279_run16 := by decide +kernel

private theorem box36653_13_gram279_run : box36653_13_gram275_right.bind (run row36653Orientation.signs 21 0xa685605240515480405154806520612064a8a685a052605240515480a285618440518250815021506520) = box36653_13_gram279_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa685605240515480405154806520612064a8a685a052605240515480a285618440518250815021506520 box36653_13_gram279_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa685605240515480405154806520612064a8a685a05260524051 box36653_13_gram279_run8_eq (box36653_13_gram279_run16_eq))

private def box36653_13_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram279_run16 0 0 0 8 (64079977208826) false).map Grid.toRows)
private def box36653_13_gram279_left : Option (Grid 11) := box36653_13_gram279_leftRows.map Grid.ofRows
private theorem box36653_13_gram279_left_eq : splitChild? row36653Orientation.signs box36653_13_gram279_run16 0 0 0 8 (64079977208826) false = box36653_13_gram279_left := by decide +kernel

private def box36653_13_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram279_run16 0 0 0 8 (64079977208826) true).map Grid.toRows)
private def box36653_13_gram279_right : Option (Grid 11) := box36653_13_gram279_rightRows.map Grid.ofRows
private theorem box36653_13_gram279_right_eq : splitChild? row36653Orientation.signs box36653_13_gram279_run16 0 0 0 8 (64079977208826) true = box36653_13_gram279_right := by decide +kernel

private def box36653_13_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram279_left.bind (run row36653Orientation.signs 8 0x805282616180814082304086618460523261643165106184643143806180318082508150))).map Grid.toRows)
private def box36653_13_gram280_run0 : Option (Grid 11) := box36653_13_gram280_run0Rows.map Grid.ofRows
private theorem box36653_13_gram280_run0_eq : (box36653_13_gram279_left.bind (run row36653Orientation.signs 8 0x805282616180814082304086618460523261643165106184643143806180318082508150)) = box36653_13_gram280_run0 := by decide +kernel

private def box36653_13_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram280_run0.bind (run row36653Orientation.signs 8 0x8052826161808140823040866184605232616431))).map Grid.toRows)
private def box36653_13_gram280_run8 : Option (Grid 11) := box36653_13_gram280_run8Rows.map Grid.ofRows
private theorem box36653_13_gram280_run8_eq : (box36653_13_gram280_run0.bind (run row36653Orientation.signs 8 0x8052826161808140823040866184605232616431)) = box36653_13_gram280_run8 := by decide +kernel

private def box36653_13_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram280_run8.bind (run row36653Orientation.signs 2 0x80528261))).map Grid.toRows)
private def box36653_13_gram280_run16 : Option (Grid 11) := box36653_13_gram280_run16Rows.map Grid.ofRows
private theorem box36653_13_gram280_run16_eq : (box36653_13_gram280_run8.bind (run row36653Orientation.signs 2 0x80528261)) = box36653_13_gram280_run16 := by decide +kernel

private theorem box36653_13_gram280_run : box36653_13_gram279_left.bind (run row36653Orientation.signs 18 0x805282616180814082304086618460523261643165106184643143806180318082508150) = box36653_13_gram280_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x805282616180814082304086618460523261643165106184643143806180318082508150 box36653_13_gram280_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x8052826161808140823040866184605232616431 box36653_13_gram280_run8_eq (box36653_13_gram280_run16_eq))

def box36653_13_gram280 : Tree 11 := .close 18 0x805282616180814082304086618460523261643165106184643143806180318082508150
private theorem box36653_13_gram280_checked : box36653_13_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram279_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram280_run (by decide +kernel)

private def box36653_13_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram279_right.bind (run row36653Orientation.signs 8 0x5042405154a042a0a48054104286408660a4a083405164a0a6805480a360a340a0854085a054a0834051548043808250))).map Grid.toRows)
private def box36653_13_gram281_run0 : Option (Grid 11) := box36653_13_gram281_run0Rows.map Grid.ofRows
private theorem box36653_13_gram281_run0_eq : (box36653_13_gram279_right.bind (run row36653Orientation.signs 8 0x5042405154a042a0a48054104286408660a4a083405164a0a6805480a360a340a0854085a054a0834051548043808250)) = box36653_13_gram281_run0 := by decide +kernel

private def box36653_13_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram281_run0.bind (run row36653Orientation.signs 8 0x5042405154a042a0a48054104286408660a4a083405164a0a6805480a360a340))).map Grid.toRows)
private def box36653_13_gram281_run8 : Option (Grid 11) := box36653_13_gram281_run8Rows.map Grid.ofRows
private theorem box36653_13_gram281_run8_eq : (box36653_13_gram281_run0.bind (run row36653Orientation.signs 8 0x5042405154a042a0a48054104286408660a4a083405164a0a6805480a360a340)) = box36653_13_gram281_run8 := by decide +kernel

private def box36653_13_gram281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram281_run8.bind (run row36653Orientation.signs 8 0x5042405154a042a0a480541042864086))).map Grid.toRows)
private def box36653_13_gram281_run16 : Option (Grid 11) := box36653_13_gram281_run16Rows.map Grid.ofRows
private theorem box36653_13_gram281_run16_eq : (box36653_13_gram281_run8.bind (run row36653Orientation.signs 8 0x5042405154a042a0a480541042864086)) = box36653_13_gram281_run16 := by decide +kernel

private theorem box36653_13_gram281_run : box36653_13_gram279_right.bind (run row36653Orientation.signs 24 0x5042405154a042a0a48054104286408660a4a083405164a0a6805480a360a340a0854085a054a0834051548043808250) = box36653_13_gram281_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x5042405154a042a0a48054104286408660a4a083405164a0a6805480a360a340a0854085a054a0834051548043808250 box36653_13_gram281_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x5042405154a042a0a48054104286408660a4a083405164a0a6805480a360a340 box36653_13_gram281_run8_eq (box36653_13_gram281_run16_eq))

def box36653_13_gram281 : Tree 11 := .close 24 0x5042405154a042a0a48054104286408660a4a083405164a0a6805480a360a340a0854085a054a0834051548043808250
private theorem box36653_13_gram281_checked : box36653_13_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram279_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram281_run (by decide +kernel)

def box36653_13_gram279 : Tree 11 := .split 21 0xa685605240515480405154806520612064a8a685a052605240515480a285618440518250815021506520 0 8 (64079977208826) box36653_13_gram280 box36653_13_gram281
private theorem box36653_13_gram279_checked : box36653_13_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram275_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram279_run box36653_13_gram279_left_eq box36653_13_gram279_right_eq box36653_13_gram280_checked box36653_13_gram281_checked

def box36653_13_gram275 : Tree 11 := .split 2 0x605265a8 0 5 (163102426405524) box36653_13_gram276 box36653_13_gram279
private theorem box36653_13_gram275_checked : box36653_13_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram274_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram275_run box36653_13_gram275_left_eq box36653_13_gram275_right_eq box36653_13_gram276_checked box36653_13_gram279_checked

private theorem box36653_13_gram282_run : box36653_13_gram274_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram274_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram274_right

private def box36653_13_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram274_right 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram282_left : Option (Grid 11) := box36653_13_gram282_leftRows.map Grid.ofRows
private theorem box36653_13_gram282_left_eq : splitChild? row36653Orientation.signs box36653_13_gram274_right 0 0 0 5 (163102426405524) false = box36653_13_gram282_left := by decide +kernel

private def box36653_13_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram274_right 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram282_right : Option (Grid 11) := box36653_13_gram282_rightRows.map Grid.ofRows
private theorem box36653_13_gram282_right_eq : splitChild? row36653Orientation.signs box36653_13_gram274_right 0 0 0 5 (163102426405524) true = box36653_13_gram282_right := by decide +kernel

private def box36653_13_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram282_left.bind (run row36653Orientation.signs 8 0x618464a0405153a8a083a3506120a085a052538053103210a685a28565823180825081502150))).map Grid.toRows)
private def box36653_13_gram283_run0 : Option (Grid 11) := box36653_13_gram283_run0Rows.map Grid.ofRows
private theorem box36653_13_gram283_run0_eq : (box36653_13_gram282_left.bind (run row36653Orientation.signs 8 0x618464a0405153a8a083a3506120a085a052538053103210a685a28565823180825081502150)) = box36653_13_gram283_run0 := by decide +kernel

private def box36653_13_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram283_run0.bind (run row36653Orientation.signs 8 0x618464a0405153a8a083a3506120a085a05253805310))).map Grid.toRows)
private def box36653_13_gram283_run8 : Option (Grid 11) := box36653_13_gram283_run8Rows.map Grid.ofRows
private theorem box36653_13_gram283_run8_eq : (box36653_13_gram283_run0.bind (run row36653Orientation.signs 8 0x618464a0405153a8a083a3506120a085a05253805310)) = box36653_13_gram283_run8 := by decide +kernel

private def box36653_13_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram283_run8.bind (run row36653Orientation.signs 3 0x618464a04051))).map Grid.toRows)
private def box36653_13_gram283_run16 : Option (Grid 11) := box36653_13_gram283_run16Rows.map Grid.ofRows
private theorem box36653_13_gram283_run16_eq : (box36653_13_gram283_run8.bind (run row36653Orientation.signs 3 0x618464a04051)) = box36653_13_gram283_run16 := by decide +kernel

private theorem box36653_13_gram283_run : box36653_13_gram282_left.bind (run row36653Orientation.signs 19 0x618464a0405153a8a083a3506120a085a052538053103210a685a28565823180825081502150) = box36653_13_gram283_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x618464a0405153a8a083a3506120a085a052538053103210a685a28565823180825081502150 box36653_13_gram283_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x618464a0405153a8a083a3506120a085a05253805310 box36653_13_gram283_run8_eq (box36653_13_gram283_run16_eq))

private def box36653_13_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram283_run16 0 0 5 8 (-113591201807177) false).map Grid.toRows)
private def box36653_13_gram283_left : Option (Grid 11) := box36653_13_gram283_leftRows.map Grid.ofRows
private theorem box36653_13_gram283_left_eq : splitChild? row36653Orientation.signs box36653_13_gram283_run16 0 0 5 8 (-113591201807177) false = box36653_13_gram283_left := by decide +kernel

private def box36653_13_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram283_run16 0 0 5 8 (-113591201807177) true).map Grid.toRows)
private def box36653_13_gram283_right : Option (Grid 11) := box36653_13_gram283_rightRows.map Grid.ofRows
private theorem box36653_13_gram283_right_eq : splitChild? row36653Orientation.signs box36653_13_gram283_run16 0 0 5 8 (-113591201807177) true = box36653_13_gram283_right := by decide +kernel

private def box36653_13_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram283_left.bind (run row36653Orientation.signs 8 0xa085a0838053a360a35053a8a685a085a3656582603232615380318082508150))).map Grid.toRows)
private def box36653_13_gram284_run0 : Option (Grid 11) := box36653_13_gram284_run0Rows.map Grid.ofRows
private theorem box36653_13_gram284_run0_eq : (box36653_13_gram283_left.bind (run row36653Orientation.signs 8 0xa085a0838053a360a35053a8a685a085a3656582603232615380318082508150)) = box36653_13_gram284_run0 := by decide +kernel

private def box36653_13_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram284_run0.bind (run row36653Orientation.signs 8 0xa085a0838053a360a35053a8a685a085))).map Grid.toRows)
private def box36653_13_gram284_run8 : Option (Grid 11) := box36653_13_gram284_run8Rows.map Grid.ofRows
private theorem box36653_13_gram284_run8_eq : (box36653_13_gram284_run0.bind (run row36653Orientation.signs 8 0xa085a0838053a360a35053a8a685a085)) = box36653_13_gram284_run8 := by decide +kernel

private theorem box36653_13_gram284_run : box36653_13_gram283_left.bind (run row36653Orientation.signs 16 0xa085a0838053a360a35053a8a685a085a3656582603232615380318082508150) = box36653_13_gram284_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa085a0838053a360a35053a8a685a085a3656582603232615380318082508150 box36653_13_gram284_run0_eq (box36653_13_gram284_run8_eq)

def box36653_13_gram284 : Tree 11 := .close 16 0xa085a0838053a360a35053a8a685a085a3656582603232615380318082508150
private theorem box36653_13_gram284_checked : box36653_13_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram283_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram284_run (by decide +kernel)

private def box36653_13_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram283_right.bind (run row36653Orientation.signs 5 0x853053a8a36565828250))).map Grid.toRows)
private def box36653_13_gram285_run0 : Option (Grid 11) := box36653_13_gram285_run0Rows.map Grid.ofRows
private theorem box36653_13_gram285_run0_eq : (box36653_13_gram283_right.bind (run row36653Orientation.signs 5 0x853053a8a36565828250)) = box36653_13_gram285_run0 := by decide +kernel

private theorem box36653_13_gram285_run : box36653_13_gram283_right.bind (run row36653Orientation.signs 5 0x853053a8a36565828250) = box36653_13_gram285_run0 :=
  box36653_13_gram285_run0_eq

def box36653_13_gram285 : Tree 11 := .close 5 0x853053a8a36565828250
private theorem box36653_13_gram285_checked : box36653_13_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram283_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram285_run (by decide +kernel)

def box36653_13_gram283 : Tree 11 := .split 19 0x618464a0405153a8a083a3506120a085a052538053103210a685a28565823180825081502150 5 8 (-113591201807177) box36653_13_gram284 box36653_13_gram285
private theorem box36653_13_gram283_checked : box36653_13_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram282_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram283_run box36653_13_gram283_left_eq box36653_13_gram283_right_eq box36653_13_gram284_checked box36653_13_gram285_checked

private def box36653_13_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram282_right.bind (run row36653Orientation.signs 8 0x40516120a0525310a2853180825081502150))).map Grid.toRows)
private def box36653_13_gram286_run0 : Option (Grid 11) := box36653_13_gram286_run0Rows.map Grid.ofRows
private theorem box36653_13_gram286_run0_eq : (box36653_13_gram282_right.bind (run row36653Orientation.signs 8 0x40516120a0525310a2853180825081502150)) = box36653_13_gram286_run0 := by decide +kernel

private def box36653_13_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram286_run0.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_13_gram286_run8 : Option (Grid 11) := box36653_13_gram286_run8Rows.map Grid.ofRows
private theorem box36653_13_gram286_run8_eq : (box36653_13_gram286_run0.bind (run row36653Orientation.signs 1 0x4051)) = box36653_13_gram286_run8 := by decide +kernel

private theorem box36653_13_gram286_run : box36653_13_gram282_right.bind (run row36653Orientation.signs 9 0x40516120a0525310a2853180825081502150) = box36653_13_gram286_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x40516120a0525310a2853180825081502150 box36653_13_gram286_run0_eq (box36653_13_gram286_run8_eq)

private def box36653_13_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram286_run8 0 0 5 8 (-113591201807177) false).map Grid.toRows)
private def box36653_13_gram286_left : Option (Grid 11) := box36653_13_gram286_leftRows.map Grid.ofRows
private theorem box36653_13_gram286_left_eq : splitChild? row36653Orientation.signs box36653_13_gram286_run8 0 0 5 8 (-113591201807177) false = box36653_13_gram286_left := by decide +kernel

private def box36653_13_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram286_run8 0 0 5 8 (-113591201807177) true).map Grid.toRows)
private def box36653_13_gram286_right : Option (Grid 11) := box36653_13_gram286_rightRows.map Grid.ofRows
private theorem box36653_13_gram286_right_eq : splitChild? row36653Orientation.signs box36653_13_gram286_run8 0 0 5 8 (-113591201807177) true = box36653_13_gram286_right := by decide +kernel

private def box36653_13_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram286_left.bind (run row36653Orientation.signs 8 0x10838162316261323261318061203120618464a281626032326142a042866184a08361a2425140515480a180a350321064a8a685a285a0856582405154805380318082508150))).map Grid.toRows)
private def box36653_13_gram287_run0 : Option (Grid 11) := box36653_13_gram287_run0Rows.map Grid.ofRows
private theorem box36653_13_gram287_run0_eq : (box36653_13_gram286_left.bind (run row36653Orientation.signs 8 0x10838162316261323261318061203120618464a281626032326142a042866184a08361a2425140515480a180a350321064a8a685a285a0856582405154805380318082508150)) = box36653_13_gram287_run0 := by decide +kernel

private def box36653_13_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram287_run0.bind (run row36653Orientation.signs 8 0x10838162316261323261318061203120618464a281626032326142a042866184a08361a2425140515480a180a350321064a8a685a285))).map Grid.toRows)
private def box36653_13_gram287_run8 : Option (Grid 11) := box36653_13_gram287_run8Rows.map Grid.ofRows
private theorem box36653_13_gram287_run8_eq : (box36653_13_gram287_run0.bind (run row36653Orientation.signs 8 0x10838162316261323261318061203120618464a281626032326142a042866184a08361a2425140515480a180a350321064a8a685a285)) = box36653_13_gram287_run8 := by decide +kernel

private def box36653_13_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram287_run8.bind (run row36653Orientation.signs 8 0x10838162316261323261318061203120618464a281626032326142a042866184a08361a24251))).map Grid.toRows)
private def box36653_13_gram287_run16 : Option (Grid 11) := box36653_13_gram287_run16Rows.map Grid.ofRows
private theorem box36653_13_gram287_run16_eq : (box36653_13_gram287_run8.bind (run row36653Orientation.signs 8 0x10838162316261323261318061203120618464a281626032326142a042866184a08361a24251)) = box36653_13_gram287_run16 := by decide +kernel

private def box36653_13_gram287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram287_run16.bind (run row36653Orientation.signs 8 0x10838162316261323261318061203120618464a28162))).map Grid.toRows)
private def box36653_13_gram287_run24 : Option (Grid 11) := box36653_13_gram287_run24Rows.map Grid.ofRows
private theorem box36653_13_gram287_run24_eq : (box36653_13_gram287_run16.bind (run row36653Orientation.signs 8 0x10838162316261323261318061203120618464a28162)) = box36653_13_gram287_run24 := by decide +kernel

private def box36653_13_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram287_run24.bind (run row36653Orientation.signs 3 0x108381623162))).map Grid.toRows)
private def box36653_13_gram287_run32 : Option (Grid 11) := box36653_13_gram287_run32Rows.map Grid.ofRows
private theorem box36653_13_gram287_run32_eq : (box36653_13_gram287_run24.bind (run row36653Orientation.signs 3 0x108381623162)) = box36653_13_gram287_run32 := by decide +kernel

private theorem box36653_13_gram287_run : box36653_13_gram286_left.bind (run row36653Orientation.signs 35 0x10838162316261323261318061203120618464a281626032326142a042866184a08361a2425140515480a180a350321064a8a685a285a0856582405154805380318082508150) = box36653_13_gram287_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x10838162316261323261318061203120618464a281626032326142a042866184a08361a2425140515480a180a350321064a8a685a285a0856582405154805380318082508150 box36653_13_gram287_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x10838162316261323261318061203120618464a281626032326142a042866184a08361a2425140515480a180a350321064a8a685a285 box36653_13_gram287_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x10838162316261323261318061203120618464a281626032326142a042866184a08361a24251 box36653_13_gram287_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x10838162316261323261318061203120618464a28162 box36653_13_gram287_run24_eq (box36653_13_gram287_run32_eq))))

def box36653_13_gram287 : Tree 11 := .close 35 0x10838162316261323261318061203120618464a281626032326142a042866184a08361a2425140515480a180a350321064a8a685a285a0856582405154805380318082508150
private theorem box36653_13_gram287_checked : box36653_13_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram286_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram287_run (by decide +kernel)

private def box36653_13_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram286_right.bind (run row36653Orientation.signs 8 0x853053a8a36553a8a386a685658253808250))).map Grid.toRows)
private def box36653_13_gram288_run0 : Option (Grid 11) := box36653_13_gram288_run0Rows.map Grid.ofRows
private theorem box36653_13_gram288_run0_eq : (box36653_13_gram286_right.bind (run row36653Orientation.signs 8 0x853053a8a36553a8a386a685658253808250)) = box36653_13_gram288_run0 := by decide +kernel

private def box36653_13_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram288_run0.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_13_gram288_run8 : Option (Grid 11) := box36653_13_gram288_run8Rows.map Grid.ofRows
private theorem box36653_13_gram288_run8_eq : (box36653_13_gram288_run0.bind (run row36653Orientation.signs 1 0x8530)) = box36653_13_gram288_run8 := by decide +kernel

private theorem box36653_13_gram288_run : box36653_13_gram286_right.bind (run row36653Orientation.signs 9 0x853053a8a36553a8a386a685658253808250) = box36653_13_gram288_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x853053a8a36553a8a386a685658253808250 box36653_13_gram288_run0_eq (box36653_13_gram288_run8_eq)

def box36653_13_gram288 : Tree 11 := .close 9 0x853053a8a36553a8a386a685658253808250
private theorem box36653_13_gram288_checked : box36653_13_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram286_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram288_run (by decide +kernel)

def box36653_13_gram286 : Tree 11 := .split 9 0x40516120a0525310a2853180825081502150 5 8 (-113591201807177) box36653_13_gram287 box36653_13_gram288
private theorem box36653_13_gram286_checked : box36653_13_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram282_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram286_run box36653_13_gram286_left_eq box36653_13_gram286_right_eq box36653_13_gram287_checked box36653_13_gram288_checked

def box36653_13_gram282 : Tree 11 := .split 0 0x0 0 5 (163102426405524) box36653_13_gram283 box36653_13_gram286
private theorem box36653_13_gram282_checked : box36653_13_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram274_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram282_run box36653_13_gram282_left_eq box36653_13_gram282_right_eq box36653_13_gram283_checked box36653_13_gram286_checked

def box36653_13_gram274 : Tree 11 := .split 0 0x0 5 8 (-125969007956764) box36653_13_gram275 box36653_13_gram282
private theorem box36653_13_gram274_checked : box36653_13_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram273_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram274_run box36653_13_gram274_left_eq box36653_13_gram274_right_eq box36653_13_gram275_checked box36653_13_gram282_checked

private theorem box36653_13_gram289_run : box36653_13_gram273_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram273_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram273_right

private def box36653_13_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram273_right 0 0 5 8 (-125969007956764) false).map Grid.toRows)
private def box36653_13_gram289_left : Option (Grid 11) := box36653_13_gram289_leftRows.map Grid.ofRows
private theorem box36653_13_gram289_left_eq : splitChild? row36653Orientation.signs box36653_13_gram273_right 0 0 5 8 (-125969007956764) false = box36653_13_gram289_left := by decide +kernel

private def box36653_13_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram273_right 0 0 5 8 (-125969007956764) true).map Grid.toRows)
private def box36653_13_gram289_right : Option (Grid 11) := box36653_13_gram289_rightRows.map Grid.ofRows
private theorem box36653_13_gram289_right_eq : splitChild? row36653Orientation.signs box36653_13_gram273_right 0 0 5 8 (-125969007956764) true = box36653_13_gram289_right := by decide +kernel

private def box36653_13_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram289_left.bind (run row36653Orientation.signs 8 0xa0836052a384438040515480a052405154806520a2854085605240516580))).map Grid.toRows)
private def box36653_13_gram290_run0 : Option (Grid 11) := box36653_13_gram290_run0Rows.map Grid.ofRows
private theorem box36653_13_gram290_run0_eq : (box36653_13_gram289_left.bind (run row36653Orientation.signs 8 0xa0836052a384438040515480a052405154806520a2854085605240516580)) = box36653_13_gram290_run0 := by decide +kernel

private def box36653_13_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram290_run0.bind (run row36653Orientation.signs 7 0xa0836052a384438040515480a052))).map Grid.toRows)
private def box36653_13_gram290_run8 : Option (Grid 11) := box36653_13_gram290_run8Rows.map Grid.ofRows
private theorem box36653_13_gram290_run8_eq : (box36653_13_gram290_run0.bind (run row36653Orientation.signs 7 0xa0836052a384438040515480a052)) = box36653_13_gram290_run8 := by decide +kernel

private theorem box36653_13_gram290_run : box36653_13_gram289_left.bind (run row36653Orientation.signs 15 0xa0836052a384438040515480a052405154806520a2854085605240516580) = box36653_13_gram290_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa0836052a384438040515480a052405154806520a2854085605240516580 box36653_13_gram290_run0_eq (box36653_13_gram290_run8_eq)

private def box36653_13_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram290_run8 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram290_left : Option (Grid 11) := box36653_13_gram290_leftRows.map Grid.ofRows
private theorem box36653_13_gram290_left_eq : splitChild? row36653Orientation.signs box36653_13_gram290_run8 0 0 0 5 (163102426405524) false = box36653_13_gram290_left := by decide +kernel

private def box36653_13_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram290_run8 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram290_right : Option (Grid 11) := box36653_13_gram290_rightRows.map Grid.ofRows
private theorem box36653_13_gram290_right_eq : splitChild? row36653Orientation.signs box36653_13_gram290_run8 0 0 0 5 (163102426405524) true = box36653_13_gram290_right := by decide +kernel

private def box36653_13_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram290_left.bind (run row36653Orientation.signs 8 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a264a0a360652053206120312042104286a685a285a054a0836052405164a054803260a340652082103210a6856184a054a0526052405154803180815021506520))).map Grid.toRows)
private def box36653_13_gram291_run0 : Option (Grid 11) := box36653_13_gram291_run0Rows.map Grid.ofRows
private theorem box36653_13_gram291_run0_eq : (box36653_13_gram290_left.bind (run row36653Orientation.signs 8 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a264a0a360652053206120312042104286a685a285a054a0836052405164a054803260a340652082103210a6856184a054a0526052405154803180815021506520)) = box36653_13_gram291_run0 := by decide +kernel

private def box36653_13_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram291_run0.bind (run row36653Orientation.signs 8 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a264a0a360652053206120312042104286a685a285a054a0836052405164a054803260a340652082103210a6856184a054))).map Grid.toRows)
private def box36653_13_gram291_run8 : Option (Grid 11) := box36653_13_gram291_run8Rows.map Grid.ofRows
private theorem box36653_13_gram291_run8_eq : (box36653_13_gram291_run0.bind (run row36653Orientation.signs 8 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a264a0a360652053206120312042104286a685a285a054a0836052405164a054803260a340652082103210a6856184a054)) = box36653_13_gram291_run8 := by decide +kernel

private def box36653_13_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram291_run8.bind (run row36653Orientation.signs 8 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a264a0a360652053206120312042104286a685a285a054a0836052405164a05480))).map Grid.toRows)
private def box36653_13_gram291_run16 : Option (Grid 11) := box36653_13_gram291_run16Rows.map Grid.ofRows
private theorem box36653_13_gram291_run16_eq : (box36653_13_gram291_run8.bind (run row36653Orientation.signs 8 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a264a0a360652053206120312042104286a685a285a054a0836052405164a05480)) = box36653_13_gram291_run16 := by decide +kernel

private def box36653_13_gram291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram291_run16.bind (run row36653Orientation.signs 8 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a264a0a360652053206120312042104286))).map Grid.toRows)
private def box36653_13_gram291_run24 : Option (Grid 11) := box36653_13_gram291_run24Rows.map Grid.ofRows
private theorem box36653_13_gram291_run24_eq : (box36653_13_gram291_run16.bind (run row36653Orientation.signs 8 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a264a0a360652053206120312042104286)) = box36653_13_gram291_run24 := by decide +kernel

private def box36653_13_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram291_run24.bind (run row36653Orientation.signs 8 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a2))).map Grid.toRows)
private def box36653_13_gram291_run32 : Option (Grid 11) := box36653_13_gram291_run32Rows.map Grid.ofRows
private theorem box36653_13_gram291_run32_eq : (box36653_13_gram291_run24.bind (run row36653Orientation.signs 8 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a2)) = box36653_13_gram291_run32 := by decide +kernel

private def box36653_13_gram291_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram291_run32.bind (run row36653Orientation.signs 8 0x643131606350435061503150534065306520541053a840a543856084a354a05440a26052405165315431))).map Grid.toRows)
private def box36653_13_gram291_run40 : Option (Grid 11) := box36653_13_gram291_run40Rows.map Grid.ofRows
private theorem box36653_13_gram291_run40_eq : (box36653_13_gram291_run32.bind (run row36653Orientation.signs 8 0x643131606350435061503150534065306520541053a840a543856084a354a05440a26052405165315431)) = box36653_13_gram291_run40 := by decide +kernel

private def box36653_13_gram291_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram291_run40.bind (run row36653Orientation.signs 8 0x643131606350435061503150534065306520541053a840a54385))).map Grid.toRows)
private def box36653_13_gram291_run48 : Option (Grid 11) := box36653_13_gram291_run48Rows.map Grid.ofRows
private theorem box36653_13_gram291_run48_eq : (box36653_13_gram291_run40.bind (run row36653Orientation.signs 8 0x643131606350435061503150534065306520541053a840a54385)) = box36653_13_gram291_run48 := by decide +kernel

private def box36653_13_gram291_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram291_run48.bind (run row36653Orientation.signs 5 0x64313160635043506150))).map Grid.toRows)
private def box36653_13_gram291_run56 : Option (Grid 11) := box36653_13_gram291_run56Rows.map Grid.ofRows
private theorem box36653_13_gram291_run56_eq : (box36653_13_gram291_run48.bind (run row36653Orientation.signs 5 0x64313160635043506150)) = box36653_13_gram291_run56 := by decide +kernel

private theorem box36653_13_gram291_run : box36653_13_gram290_left.bind (run row36653Orientation.signs 61 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a264a0a360652053206120312042104286a685a285a054a0836052405164a054803260a340652082103210a6856184a054a0526052405154803180815021506520) = box36653_13_gram291_run56 :=
  run_from_eq row36653Orientation.signs 8 53 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a264a0a360652053206120312042104286a685a285a054a0836052405164a054803260a340652082103210a6856184a054a0526052405154803180815021506520 box36653_13_gram291_run0_eq (run_from_eq row36653Orientation.signs 8 45 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a264a0a360652053206120312042104286a685a285a054a0836052405164a054803260a340652082103210a6856184a054 box36653_13_gram291_run8_eq (run_from_eq row36653Orientation.signs 8 37 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a264a0a360652053206120312042104286a685a285a054a0836052405164a05480 box36653_13_gram291_run16_eq (run_from_eq row36653Orientation.signs 8 29 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a264a0a360652053206120312042104286 box36653_13_gram291_run24_eq (run_from_eq row36653Orientation.signs 8 21 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a2 box36653_13_gram291_run32_eq (run_from_eq row36653Orientation.signs 8 13 0x643131606350435061503150534065306520541053a840a543856084a354a05440a26052405165315431 box36653_13_gram291_run40_eq (run_from_eq row36653Orientation.signs 8 5 0x643131606350435061503150534065306520541053a840a54385 box36653_13_gram291_run48_eq (box36653_13_gram291_run56_eq)))))))

def box36653_13_gram291 : Tree 11 := .close 61 0x643131606350435061503150534065306520541053a840a543856084a354a05440a2605240516531543164804380a250315053a84286a08340a264a0a360652053206120312042104286a685a285a054a0836052405164a054803260a340652082103210a6856184a054a0526052405154803180815021506520
private theorem box36653_13_gram291_checked : box36653_13_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram290_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram291_run (by decide +kernel)

private def box36653_13_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram290_right.bind (run row36653Orientation.signs 8 0x6543546265426580648043805360534065205410421042a642864086a685a28560a4a054a083a6436052405164a054804380a36065208210a6854085a0546052405165805480815021506520))).map Grid.toRows)
private def box36653_13_gram292_run0 : Option (Grid 11) := box36653_13_gram292_run0Rows.map Grid.ofRows
private theorem box36653_13_gram292_run0_eq : (box36653_13_gram290_right.bind (run row36653Orientation.signs 8 0x6543546265426580648043805360534065205410421042a642864086a685a28560a4a054a083a6436052405164a054804380a36065208210a6854085a0546052405165805480815021506520)) = box36653_13_gram292_run0 := by decide +kernel

private def box36653_13_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram292_run0.bind (run row36653Orientation.signs 8 0x6543546265426580648043805360534065205410421042a642864086a685a28560a4a054a083a6436052405164a054804380a36065208210a6854085))).map Grid.toRows)
private def box36653_13_gram292_run8 : Option (Grid 11) := box36653_13_gram292_run8Rows.map Grid.ofRows
private theorem box36653_13_gram292_run8_eq : (box36653_13_gram292_run0.bind (run row36653Orientation.signs 8 0x6543546265426580648043805360534065205410421042a642864086a685a28560a4a054a083a6436052405164a054804380a36065208210a6854085)) = box36653_13_gram292_run8 := by decide +kernel

private def box36653_13_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram292_run8.bind (run row36653Orientation.signs 8 0x6543546265426580648043805360534065205410421042a642864086a685a28560a4a054a083a64360524051))).map Grid.toRows)
private def box36653_13_gram292_run16 : Option (Grid 11) := box36653_13_gram292_run16Rows.map Grid.ofRows
private theorem box36653_13_gram292_run16_eq : (box36653_13_gram292_run8.bind (run row36653Orientation.signs 8 0x6543546265426580648043805360534065205410421042a642864086a685a28560a4a054a083a64360524051)) = box36653_13_gram292_run16 := by decide +kernel

private def box36653_13_gram292_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram292_run16.bind (run row36653Orientation.signs 8 0x6543546265426580648043805360534065205410421042a642864086))).map Grid.toRows)
private def box36653_13_gram292_run24 : Option (Grid 11) := box36653_13_gram292_run24Rows.map Grid.ofRows
private theorem box36653_13_gram292_run24_eq : (box36653_13_gram292_run16.bind (run row36653Orientation.signs 8 0x6543546265426580648043805360534065205410421042a642864086)) = box36653_13_gram292_run24 := by decide +kernel

private def box36653_13_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram292_run24.bind (run row36653Orientation.signs 6 0x654354626542658064804380))).map Grid.toRows)
private def box36653_13_gram292_run32 : Option (Grid 11) := box36653_13_gram292_run32Rows.map Grid.ofRows
private theorem box36653_13_gram292_run32_eq : (box36653_13_gram292_run24.bind (run row36653Orientation.signs 6 0x654354626542658064804380)) = box36653_13_gram292_run32 := by decide +kernel

private theorem box36653_13_gram292_run : box36653_13_gram290_right.bind (run row36653Orientation.signs 38 0x6543546265426580648043805360534065205410421042a642864086a685a28560a4a054a083a6436052405164a054804380a36065208210a6854085a0546052405165805480815021506520) = box36653_13_gram292_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x6543546265426580648043805360534065205410421042a642864086a685a28560a4a054a083a6436052405164a054804380a36065208210a6854085a0546052405165805480815021506520 box36653_13_gram292_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x6543546265426580648043805360534065205410421042a642864086a685a28560a4a054a083a6436052405164a054804380a36065208210a6854085 box36653_13_gram292_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x6543546265426580648043805360534065205410421042a642864086a685a28560a4a054a083a64360524051 box36653_13_gram292_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x6543546265426580648043805360534065205410421042a642864086 box36653_13_gram292_run24_eq (box36653_13_gram292_run32_eq))))

def box36653_13_gram292 : Tree 11 := .close 38 0x6543546265426580648043805360534065205410421042a642864086a685a28560a4a054a083a6436052405164a054804380a36065208210a6854085a0546052405165805480815021506520
private theorem box36653_13_gram292_checked : box36653_13_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram290_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram292_run (by decide +kernel)

def box36653_13_gram290 : Tree 11 := .split 15 0xa0836052a384438040515480a052405154806520a2854085605240516580 0 5 (163102426405524) box36653_13_gram291 box36653_13_gram292
private theorem box36653_13_gram290_checked : box36653_13_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram289_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram290_run box36653_13_gram290_left_eq box36653_13_gram290_right_eq box36653_13_gram291_checked box36653_13_gram292_checked

private theorem box36653_13_gram293_run : box36653_13_gram289_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram289_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram289_right

private def box36653_13_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram289_right 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram293_left : Option (Grid 11) := box36653_13_gram293_leftRows.map Grid.ofRows
private theorem box36653_13_gram293_left_eq : splitChild? row36653Orientation.signs box36653_13_gram289_right 0 0 0 5 (163102426405524) false = box36653_13_gram293_left := by decide +kernel

private def box36653_13_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram289_right 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram293_right : Option (Grid 11) := box36653_13_gram293_rightRows.map Grid.ofRows
private theorem box36653_13_gram293_right_eq : splitChild? row36653Orientation.signs box36653_13_gram289_right 0 0 0 5 (163102426405524) true = box36653_13_gram293_right := by decide +kernel

private def box36653_13_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram293_left.bind (run row36653Orientation.signs 8 0x405154806120531061844051318081502150))).map Grid.toRows)
private def box36653_13_gram294_run0 : Option (Grid 11) := box36653_13_gram294_run0Rows.map Grid.ofRows
private theorem box36653_13_gram294_run0_eq : (box36653_13_gram293_left.bind (run row36653Orientation.signs 8 0x405154806120531061844051318081502150)) = box36653_13_gram294_run0 := by decide +kernel

private def box36653_13_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram294_run0.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_13_gram294_run8 : Option (Grid 11) := box36653_13_gram294_run8Rows.map Grid.ofRows
private theorem box36653_13_gram294_run8_eq : (box36653_13_gram294_run0.bind (run row36653Orientation.signs 1 0x4051)) = box36653_13_gram294_run8 := by decide +kernel

private theorem box36653_13_gram294_run : box36653_13_gram293_left.bind (run row36653Orientation.signs 9 0x405154806120531061844051318081502150) = box36653_13_gram294_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x405154806120531061844051318081502150 box36653_13_gram294_run0_eq (box36653_13_gram294_run8_eq)

private def box36653_13_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram294_run8 0 0 0 8 (88835589508000) false).map Grid.toRows)
private def box36653_13_gram294_left : Option (Grid 11) := box36653_13_gram294_leftRows.map Grid.ofRows
private theorem box36653_13_gram294_left_eq : splitChild? row36653Orientation.signs box36653_13_gram294_run8 0 0 0 8 (88835589508000) false = box36653_13_gram294_left := by decide +kernel

private def box36653_13_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram294_run8 0 0 0 8 (88835589508000) true).map Grid.toRows)
private def box36653_13_gram294_right : Option (Grid 11) := box36653_13_gram294_rightRows.map Grid.ofRows
private theorem box36653_13_gram294_right_eq : splitChild? row36653Orientation.signs box36653_13_gram294_run8 0 0 0 8 (88835589508000) true = box36653_13_gram294_right := by decide +kernel

private def box36653_13_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram294_left.bind (run row36653Orientation.signs 8 0x60323281608182613261632131808150853053a8a3656184a36464a2613232614231438032104286a685a2856184645365824081548053804380318082508150))).map Grid.toRows)
private def box36653_13_gram295_run0 : Option (Grid 11) := box36653_13_gram295_run0Rows.map Grid.ofRows
private theorem box36653_13_gram295_run0_eq : (box36653_13_gram294_left.bind (run row36653Orientation.signs 8 0x60323281608182613261632131808150853053a8a3656184a36464a2613232614231438032104286a685a2856184645365824081548053804380318082508150)) = box36653_13_gram295_run0 := by decide +kernel

private def box36653_13_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram295_run0.bind (run row36653Orientation.signs 8 0x60323281608182613261632131808150853053a8a3656184a36464a2613232614231438032104286a685a28561846453))).map Grid.toRows)
private def box36653_13_gram295_run8 : Option (Grid 11) := box36653_13_gram295_run8Rows.map Grid.ofRows
private theorem box36653_13_gram295_run8_eq : (box36653_13_gram295_run0.bind (run row36653Orientation.signs 8 0x60323281608182613261632131808150853053a8a3656184a36464a2613232614231438032104286a685a28561846453)) = box36653_13_gram295_run8 := by decide +kernel

private def box36653_13_gram295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram295_run8.bind (run row36653Orientation.signs 8 0x60323281608182613261632131808150853053a8a3656184a36464a261323261))).map Grid.toRows)
private def box36653_13_gram295_run16 : Option (Grid 11) := box36653_13_gram295_run16Rows.map Grid.ofRows
private theorem box36653_13_gram295_run16_eq : (box36653_13_gram295_run8.bind (run row36653Orientation.signs 8 0x60323281608182613261632131808150853053a8a3656184a36464a261323261)) = box36653_13_gram295_run16 := by decide +kernel

private def box36653_13_gram295_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram295_run16.bind (run row36653Orientation.signs 8 0x60323281608182613261632131808150))).map Grid.toRows)
private def box36653_13_gram295_run24 : Option (Grid 11) := box36653_13_gram295_run24Rows.map Grid.ofRows
private theorem box36653_13_gram295_run24_eq : (box36653_13_gram295_run16.bind (run row36653Orientation.signs 8 0x60323281608182613261632131808150)) = box36653_13_gram295_run24 := by decide +kernel

private theorem box36653_13_gram295_run : box36653_13_gram294_left.bind (run row36653Orientation.signs 32 0x60323281608182613261632131808150853053a8a3656184a36464a2613232614231438032104286a685a2856184645365824081548053804380318082508150) = box36653_13_gram295_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x60323281608182613261632131808150853053a8a3656184a36464a2613232614231438032104286a685a2856184645365824081548053804380318082508150 box36653_13_gram295_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x60323281608182613261632131808150853053a8a3656184a36464a2613232614231438032104286a685a28561846453 box36653_13_gram295_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x60323281608182613261632131808150853053a8a3656184a36464a261323261 box36653_13_gram295_run16_eq (box36653_13_gram295_run24_eq)))

def box36653_13_gram295 : Tree 11 := .close 32 0x60323281608182613261632131808150853053a8a3656184a36464a2613232614231438032104286a685a2856184645365824081548053804380318082508150
private theorem box36653_13_gram295_checked : box36653_13_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram294_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram295_run (by decide +kernel)

private def box36653_13_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram294_right.bind (run row36653Orientation.signs 8 0x8350853053a8a354a342543143215380531053a84286a285a38464314380318082508150))).map Grid.toRows)
private def box36653_13_gram296_run0 : Option (Grid 11) := box36653_13_gram296_run0Rows.map Grid.ofRows
private theorem box36653_13_gram296_run0_eq : (box36653_13_gram294_right.bind (run row36653Orientation.signs 8 0x8350853053a8a354a342543143215380531053a84286a285a38464314380318082508150)) = box36653_13_gram296_run0 := by decide +kernel

private def box36653_13_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram296_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a354a342543143215380531053a8))).map Grid.toRows)
private def box36653_13_gram296_run8 : Option (Grid 11) := box36653_13_gram296_run8Rows.map Grid.ofRows
private theorem box36653_13_gram296_run8_eq : (box36653_13_gram296_run0.bind (run row36653Orientation.signs 8 0x8350853053a8a354a342543143215380531053a8)) = box36653_13_gram296_run8 := by decide +kernel

private def box36653_13_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram296_run8.bind (run row36653Orientation.signs 2 0x83508530))).map Grid.toRows)
private def box36653_13_gram296_run16 : Option (Grid 11) := box36653_13_gram296_run16Rows.map Grid.ofRows
private theorem box36653_13_gram296_run16_eq : (box36653_13_gram296_run8.bind (run row36653Orientation.signs 2 0x83508530)) = box36653_13_gram296_run16 := by decide +kernel

private theorem box36653_13_gram296_run : box36653_13_gram294_right.bind (run row36653Orientation.signs 18 0x8350853053a8a354a342543143215380531053a84286a285a38464314380318082508150) = box36653_13_gram296_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x8350853053a8a354a342543143215380531053a84286a285a38464314380318082508150 box36653_13_gram296_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x8350853053a8a354a342543143215380531053a8 box36653_13_gram296_run8_eq (box36653_13_gram296_run16_eq))

def box36653_13_gram296 : Tree 11 := .close 18 0x8350853053a8a354a342543143215380531053a84286a285a38464314380318082508150
private theorem box36653_13_gram296_checked : box36653_13_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram294_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram296_run (by decide +kernel)

def box36653_13_gram294 : Tree 11 := .split 9 0x405154806120531061844051318081502150 0 8 (88835589508000) box36653_13_gram295 box36653_13_gram296
private theorem box36653_13_gram294_checked : box36653_13_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram293_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram294_run box36653_13_gram294_left_eq box36653_13_gram294_right_eq box36653_13_gram295_checked box36653_13_gram296_checked

private def box36653_13_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram293_right.bind (run row36653Orientation.signs 8 0x612060324051548032104051318081502150))).map Grid.toRows)
private def box36653_13_gram297_run0 : Option (Grid 11) := box36653_13_gram297_run0Rows.map Grid.ofRows
private theorem box36653_13_gram297_run0_eq : (box36653_13_gram293_right.bind (run row36653Orientation.signs 8 0x612060324051548032104051318081502150)) = box36653_13_gram297_run0 := by decide +kernel

private def box36653_13_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram297_run0.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_13_gram297_run8 : Option (Grid 11) := box36653_13_gram297_run8Rows.map Grid.ofRows
private theorem box36653_13_gram297_run8_eq : (box36653_13_gram297_run0.bind (run row36653Orientation.signs 1 0x6120)) = box36653_13_gram297_run8 := by decide +kernel

private theorem box36653_13_gram297_run : box36653_13_gram293_right.bind (run row36653Orientation.signs 9 0x612060324051548032104051318081502150) = box36653_13_gram297_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x612060324051548032104051318081502150 box36653_13_gram297_run0_eq (box36653_13_gram297_run8_eq)

private def box36653_13_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram297_run8 0 0 0 8 (88835589508000) false).map Grid.toRows)
private def box36653_13_gram297_left : Option (Grid 11) := box36653_13_gram297_leftRows.map Grid.ofRows
private theorem box36653_13_gram297_left_eq : splitChild? row36653Orientation.signs box36653_13_gram297_run8 0 0 0 8 (88835589508000) false = box36653_13_gram297_left := by decide +kernel

private def box36653_13_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram297_run8 0 0 0 8 (88835589508000) true).map Grid.toRows)
private def box36653_13_gram297_right : Option (Grid 11) := box36653_13_gram297_rightRows.map Grid.ofRows
private theorem box36653_13_gram297_right_eq : splitChild? row36653Orientation.signs box36653_13_gram297_run8 0 0 0 8 (88835589508000) true = box36653_13_gram297_right := by decide +kernel

private def box36653_13_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram297_left.bind (run row36653Orientation.signs 8 0x4210428621864086618481626052613232614051653164315431432182306120312053a842866184a34260323261643132606120428661846032643153103210a2856184648365824380318082508150))).map Grid.toRows)
private def box36653_13_gram298_run0 : Option (Grid 11) := box36653_13_gram298_run0Rows.map Grid.ofRows
private theorem box36653_13_gram298_run0_eq : (box36653_13_gram297_left.bind (run row36653Orientation.signs 8 0x4210428621864086618481626052613232614051653164315431432182306120312053a842866184a34260323261643132606120428661846032643153103210a2856184648365824380318082508150)) = box36653_13_gram298_run0 := by decide +kernel

private def box36653_13_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram298_run0.bind (run row36653Orientation.signs 8 0x4210428621864086618481626052613232614051653164315431432182306120312053a842866184a34260323261643132606120428661846032643153103210))).map Grid.toRows)
private def box36653_13_gram298_run8 : Option (Grid 11) := box36653_13_gram298_run8Rows.map Grid.ofRows
private theorem box36653_13_gram298_run8_eq : (box36653_13_gram298_run0.bind (run row36653Orientation.signs 8 0x4210428621864086618481626052613232614051653164315431432182306120312053a842866184a34260323261643132606120428661846032643153103210)) = box36653_13_gram298_run8 := by decide +kernel

private def box36653_13_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram298_run8.bind (run row36653Orientation.signs 8 0x4210428621864086618481626052613232614051653164315431432182306120312053a842866184a342603232616431))).map Grid.toRows)
private def box36653_13_gram298_run16 : Option (Grid 11) := box36653_13_gram298_run16Rows.map Grid.ofRows
private theorem box36653_13_gram298_run16_eq : (box36653_13_gram298_run8.bind (run row36653Orientation.signs 8 0x4210428621864086618481626052613232614051653164315431432182306120312053a842866184a342603232616431)) = box36653_13_gram298_run16 := by decide +kernel

private def box36653_13_gram298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram298_run16.bind (run row36653Orientation.signs 8 0x4210428621864086618481626052613232614051653164315431432182306120))).map Grid.toRows)
private def box36653_13_gram298_run24 : Option (Grid 11) := box36653_13_gram298_run24Rows.map Grid.ofRows
private theorem box36653_13_gram298_run24_eq : (box36653_13_gram298_run16.bind (run row36653Orientation.signs 8 0x4210428621864086618481626052613232614051653164315431432182306120)) = box36653_13_gram298_run24 := by decide +kernel

private def box36653_13_gram298_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram298_run24.bind (run row36653Orientation.signs 8 0x42104286218640866184816260526132))).map Grid.toRows)
private def box36653_13_gram298_run32 : Option (Grid 11) := box36653_13_gram298_run32Rows.map Grid.ofRows
private theorem box36653_13_gram298_run32_eq : (box36653_13_gram298_run24.bind (run row36653Orientation.signs 8 0x42104286218640866184816260526132)) = box36653_13_gram298_run32 := by decide +kernel

private theorem box36653_13_gram298_run : box36653_13_gram297_left.bind (run row36653Orientation.signs 40 0x4210428621864086618481626052613232614051653164315431432182306120312053a842866184a34260323261643132606120428661846032643153103210a2856184648365824380318082508150) = box36653_13_gram298_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x4210428621864086618481626052613232614051653164315431432182306120312053a842866184a34260323261643132606120428661846032643153103210a2856184648365824380318082508150 box36653_13_gram298_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x4210428621864086618481626052613232614051653164315431432182306120312053a842866184a34260323261643132606120428661846032643153103210 box36653_13_gram298_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x4210428621864086618481626052613232614051653164315431432182306120312053a842866184a342603232616431 box36653_13_gram298_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x4210428621864086618481626052613232614051653164315431432182306120 box36653_13_gram298_run24_eq (box36653_13_gram298_run32_eq))))

def box36653_13_gram298 : Tree 11 := .close 40 0x4210428621864086618481626052613232614051653164315431432182306120312053a842866184a34260323261643132606120428661846032643153103210a2856184648365824380318082508150
private theorem box36653_13_gram298_checked : box36653_13_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram297_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram298_run (by decide +kernel)

private def box36653_13_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram297_right.bind (run row36653Orientation.signs 8 0x4086608460524052405164315431423143216120651053a84286a38461846052643132606520532061208210321065a861846483a643605265804380318082508150))).map Grid.toRows)
private def box36653_13_gram299_run0 : Option (Grid 11) := box36653_13_gram299_run0Rows.map Grid.ofRows
private theorem box36653_13_gram299_run0_eq : (box36653_13_gram297_right.bind (run row36653Orientation.signs 8 0x4086608460524052405164315431423143216120651053a84286a38461846052643132606520532061208210321065a861846483a643605265804380318082508150)) = box36653_13_gram299_run0 := by decide +kernel

private def box36653_13_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram299_run0.bind (run row36653Orientation.signs 8 0x4086608460524052405164315431423143216120651053a84286a38461846052643132606520532061208210321065a86184))).map Grid.toRows)
private def box36653_13_gram299_run8 : Option (Grid 11) := box36653_13_gram299_run8Rows.map Grid.ofRows
private theorem box36653_13_gram299_run8_eq : (box36653_13_gram299_run0.bind (run row36653Orientation.signs 8 0x4086608460524052405164315431423143216120651053a84286a38461846052643132606520532061208210321065a86184)) = box36653_13_gram299_run8 := by decide +kernel

private def box36653_13_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram299_run8.bind (run row36653Orientation.signs 8 0x4086608460524052405164315431423143216120651053a84286a384618460526431))).map Grid.toRows)
private def box36653_13_gram299_run16 : Option (Grid 11) := box36653_13_gram299_run16Rows.map Grid.ofRows
private theorem box36653_13_gram299_run16_eq : (box36653_13_gram299_run8.bind (run row36653Orientation.signs 8 0x4086608460524052405164315431423143216120651053a84286a384618460526431)) = box36653_13_gram299_run16 := by decide +kernel

private def box36653_13_gram299_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram299_run16.bind (run row36653Orientation.signs 8 0x408660846052405240516431543142314321))).map Grid.toRows)
private def box36653_13_gram299_run24 : Option (Grid 11) := box36653_13_gram299_run24Rows.map Grid.ofRows
private theorem box36653_13_gram299_run24_eq : (box36653_13_gram299_run16.bind (run row36653Orientation.signs 8 0x408660846052405240516431543142314321)) = box36653_13_gram299_run24 := by decide +kernel

private def box36653_13_gram299_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram299_run24.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_13_gram299_run32 : Option (Grid 11) := box36653_13_gram299_run32Rows.map Grid.ofRows
private theorem box36653_13_gram299_run32_eq : (box36653_13_gram299_run24.bind (run row36653Orientation.signs 1 0x4086)) = box36653_13_gram299_run32 := by decide +kernel

private theorem box36653_13_gram299_run : box36653_13_gram297_right.bind (run row36653Orientation.signs 33 0x4086608460524052405164315431423143216120651053a84286a38461846052643132606520532061208210321065a861846483a643605265804380318082508150) = box36653_13_gram299_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x4086608460524052405164315431423143216120651053a84286a38461846052643132606520532061208210321065a861846483a643605265804380318082508150 box36653_13_gram299_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x4086608460524052405164315431423143216120651053a84286a38461846052643132606520532061208210321065a86184 box36653_13_gram299_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x4086608460524052405164315431423143216120651053a84286a384618460526431 box36653_13_gram299_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x408660846052405240516431543142314321 box36653_13_gram299_run24_eq (box36653_13_gram299_run32_eq))))

def box36653_13_gram299 : Tree 11 := .close 33 0x4086608460524052405164315431423143216120651053a84286a38461846052643132606520532061208210321065a861846483a643605265804380318082508150
private theorem box36653_13_gram299_checked : box36653_13_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram297_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram299_run (by decide +kernel)

def box36653_13_gram297 : Tree 11 := .split 9 0x612060324051548032104051318081502150 0 8 (88835589508000) box36653_13_gram298 box36653_13_gram299
private theorem box36653_13_gram297_checked : box36653_13_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram293_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram297_run box36653_13_gram297_left_eq box36653_13_gram297_right_eq box36653_13_gram298_checked box36653_13_gram299_checked

def box36653_13_gram293 : Tree 11 := .split 0 0x0 0 5 (163102426405524) box36653_13_gram294 box36653_13_gram297
private theorem box36653_13_gram293_checked : box36653_13_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram289_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram293_run box36653_13_gram293_left_eq box36653_13_gram293_right_eq box36653_13_gram294_checked box36653_13_gram297_checked

def box36653_13_gram289 : Tree 11 := .split 0 0x0 5 8 (-125969007956764) box36653_13_gram290 box36653_13_gram293
private theorem box36653_13_gram289_checked : box36653_13_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram273_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram289_run box36653_13_gram289_left_eq box36653_13_gram289_right_eq box36653_13_gram290_checked box36653_13_gram293_checked

def box36653_13_gram273 : Tree 11 := .split 2 0x42512150 0 8 (76457783358413) box36653_13_gram274 box36653_13_gram289
theorem box36653_13_gram273_checked : box36653_13_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram272_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram273_run box36653_13_gram273_left_eq box36653_13_gram273_right_eq box36653_13_gram274_checked box36653_13_gram289_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
