module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_11_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram252_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram253_run0 : Option (Grid 11) := box36653_11_gram253_run0Rows.map Grid.ofRows
private theorem box36653_11_gram253_run0_eq : (box36653_11_gram252_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram253_run0 := by decide +kernel

private theorem box36653_11_gram253_run : box36653_11_gram252_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram253_run0 :=
  box36653_11_gram253_run0_eq

private def box36653_11_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram253_run0 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram253_left : Option (Grid 11) := box36653_11_gram253_leftRows.map Grid.ofRows
private theorem box36653_11_gram253_left_eq : splitChild? row36653Orientation.signs box36653_11_gram253_run0 0 0 0 8 (74612961007904) false = box36653_11_gram253_left := by decide +kernel

private def box36653_11_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram253_run0 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram253_right : Option (Grid 11) := box36653_11_gram253_rightRows.map Grid.ofRows
private theorem box36653_11_gram253_right_eq : splitChild? row36653Orientation.signs box36653_11_gram253_run0 0 0 0 8 (74612961007904) true = box36653_11_gram253_right := by decide +kernel

private def box36653_11_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram253_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_11_gram254_run0 : Option (Grid 11) := box36653_11_gram254_run0Rows.map Grid.ofRows
private theorem box36653_11_gram254_run0_eq : (box36653_11_gram253_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_11_gram254_run0 := by decide +kernel

private theorem box36653_11_gram254_run : box36653_11_gram253_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_11_gram254_run0 :=
  box36653_11_gram254_run0_eq

private def box36653_11_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram254_run0 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram254_left : Option (Grid 11) := box36653_11_gram254_leftRows.map Grid.ofRows
private theorem box36653_11_gram254_left_eq : splitChild? row36653Orientation.signs box36653_11_gram254_run0 0 0 5 8 (-124518222493662) false = box36653_11_gram254_left := by decide +kernel

private def box36653_11_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram254_run0 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram254_right : Option (Grid 11) := box36653_11_gram254_rightRows.map Grid.ofRows
private theorem box36653_11_gram254_right_eq : splitChild? row36653Orientation.signs box36653_11_gram254_run0 0 0 5 8 (-124518222493662) true = box36653_11_gram254_right := by decide +kernel

private def box36653_11_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram254_left.bind (run row36653Orientation.signs 6 0x60526520a052605265a8a285))).map Grid.toRows)
private def box36653_11_gram255_run0 : Option (Grid 11) := box36653_11_gram255_run0Rows.map Grid.ofRows
private theorem box36653_11_gram255_run0_eq : (box36653_11_gram254_left.bind (run row36653Orientation.signs 6 0x60526520a052605265a8a285)) = box36653_11_gram255_run0 := by decide +kernel

private theorem box36653_11_gram255_run : box36653_11_gram254_left.bind (run row36653Orientation.signs 6 0x60526520a052605265a8a285) = box36653_11_gram255_run0 :=
  box36653_11_gram255_run0_eq

private def box36653_11_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram255_run0 0 0 0 5 (161947168607978) false).map Grid.toRows)
private def box36653_11_gram255_left : Option (Grid 11) := box36653_11_gram255_leftRows.map Grid.ofRows
private theorem box36653_11_gram255_left_eq : splitChild? row36653Orientation.signs box36653_11_gram255_run0 0 0 0 5 (161947168607978) false = box36653_11_gram255_left := by decide +kernel

private def box36653_11_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram255_run0 0 0 0 5 (161947168607978) true).map Grid.toRows)
private def box36653_11_gram255_right : Option (Grid 11) := box36653_11_gram255_rightRows.map Grid.ofRows
private theorem box36653_11_gram255_right_eq : splitChild? row36653Orientation.signs box36653_11_gram255_run0 0 0 0 5 (161947168607978) true = box36653_11_gram255_right := by decide +kernel

private def box36653_11_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram255_left.bind (run row36653Orientation.signs 8 0x81606140643043a64086a6856184605264316180652061203120651061846052326164313120651061846052326164a061206510a68561846052405164a05480438065206120a685a0526052405154803180815021506520))).map Grid.toRows)
private def box36653_11_gram256_run0 : Option (Grid 11) := box36653_11_gram256_run0Rows.map Grid.ofRows
private theorem box36653_11_gram256_run0_eq : (box36653_11_gram255_left.bind (run row36653Orientation.signs 8 0x81606140643043a64086a6856184605264316180652061203120651061846052326164313120651061846052326164a061206510a68561846052405164a05480438065206120a685a0526052405154803180815021506520)) = box36653_11_gram256_run0 := by decide +kernel

private def box36653_11_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram256_run0.bind (run row36653Orientation.signs 8 0x81606140643043a64086a6856184605264316180652061203120651061846052326164313120651061846052326164a061206510a68561846052405164a05480438065206120a685))).map Grid.toRows)
private def box36653_11_gram256_run8 : Option (Grid 11) := box36653_11_gram256_run8Rows.map Grid.ofRows
private theorem box36653_11_gram256_run8_eq : (box36653_11_gram256_run0.bind (run row36653Orientation.signs 8 0x81606140643043a64086a6856184605264316180652061203120651061846052326164313120651061846052326164a061206510a68561846052405164a05480438065206120a685)) = box36653_11_gram256_run8 := by decide +kernel

private def box36653_11_gram256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram256_run8.bind (run row36653Orientation.signs 8 0x81606140643043a64086a6856184605264316180652061203120651061846052326164313120651061846052326164a061206510a6856184))).map Grid.toRows)
private def box36653_11_gram256_run16 : Option (Grid 11) := box36653_11_gram256_run16Rows.map Grid.ofRows
private theorem box36653_11_gram256_run16_eq : (box36653_11_gram256_run8.bind (run row36653Orientation.signs 8 0x81606140643043a64086a6856184605264316180652061203120651061846052326164313120651061846052326164a061206510a6856184)) = box36653_11_gram256_run16 := by decide +kernel

private def box36653_11_gram256_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram256_run16.bind (run row36653Orientation.signs 8 0x81606140643043a64086a68561846052643161806520612031206510618460523261643131206510))).map Grid.toRows)
private def box36653_11_gram256_run24 : Option (Grid 11) := box36653_11_gram256_run24Rows.map Grid.ofRows
private theorem box36653_11_gram256_run24_eq : (box36653_11_gram256_run16.bind (run row36653Orientation.signs 8 0x81606140643043a64086a68561846052643161806520612031206510618460523261643131206510)) = box36653_11_gram256_run24 := by decide +kernel

private def box36653_11_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram256_run24.bind (run row36653Orientation.signs 8 0x81606140643043a64086a685618460526431618065206120))).map Grid.toRows)
private def box36653_11_gram256_run32 : Option (Grid 11) := box36653_11_gram256_run32Rows.map Grid.ofRows
private theorem box36653_11_gram256_run32_eq : (box36653_11_gram256_run24.bind (run row36653Orientation.signs 8 0x81606140643043a64086a685618460526431618065206120)) = box36653_11_gram256_run32 := by decide +kernel

private def box36653_11_gram256_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram256_run32.bind (run row36653Orientation.signs 4 0x81606140643043a6))).map Grid.toRows)
private def box36653_11_gram256_run40 : Option (Grid 11) := box36653_11_gram256_run40Rows.map Grid.ofRows
private theorem box36653_11_gram256_run40_eq : (box36653_11_gram256_run32.bind (run row36653Orientation.signs 4 0x81606140643043a6)) = box36653_11_gram256_run40 := by decide +kernel

private theorem box36653_11_gram256_run : box36653_11_gram255_left.bind (run row36653Orientation.signs 44 0x81606140643043a64086a6856184605264316180652061203120651061846052326164313120651061846052326164a061206510a68561846052405164a05480438065206120a685a0526052405154803180815021506520) = box36653_11_gram256_run40 :=
  run_from_eq row36653Orientation.signs 8 36 0x81606140643043a64086a6856184605264316180652061203120651061846052326164313120651061846052326164a061206510a68561846052405164a05480438065206120a685a0526052405154803180815021506520 box36653_11_gram256_run0_eq (run_from_eq row36653Orientation.signs 8 28 0x81606140643043a64086a6856184605264316180652061203120651061846052326164313120651061846052326164a061206510a68561846052405164a05480438065206120a685 box36653_11_gram256_run8_eq (run_from_eq row36653Orientation.signs 8 20 0x81606140643043a64086a6856184605264316180652061203120651061846052326164313120651061846052326164a061206510a6856184 box36653_11_gram256_run16_eq (run_from_eq row36653Orientation.signs 8 12 0x81606140643043a64086a68561846052643161806520612031206510618460523261643131206510 box36653_11_gram256_run24_eq (run_from_eq row36653Orientation.signs 8 4 0x81606140643043a64086a685618460526431618065206120 box36653_11_gram256_run32_eq (box36653_11_gram256_run40_eq)))))

def box36653_11_gram256 : Tree 11 := .close 44 0x81606140643043a64086a6856184605264316180652061203120651061846052326164313120651061846052326164a061206510a68561846052405164a05480438065206120a685a0526052405154803180815021506520
private theorem box36653_11_gram256_checked : box36653_11_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram255_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram256_run (by decide +kernel)

private def box36653_11_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram255_right.bind (run row36653Orientation.signs 8 0x61846052405164a0548065206120a685a0836052405154806520a386a68560524051548065206052815021506520))).map Grid.toRows)
private def box36653_11_gram257_run0 : Option (Grid 11) := box36653_11_gram257_run0Rows.map Grid.ofRows
private theorem box36653_11_gram257_run0_eq : (box36653_11_gram255_right.bind (run row36653Orientation.signs 8 0x61846052405164a0548065206120a685a0836052405154806520a386a68560524051548065206052815021506520)) = box36653_11_gram257_run0 := by decide +kernel

private def box36653_11_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram257_run0.bind (run row36653Orientation.signs 8 0x61846052405164a0548065206120a685a0836052405154806520a386a685))).map Grid.toRows)
private def box36653_11_gram257_run8 : Option (Grid 11) := box36653_11_gram257_run8Rows.map Grid.ofRows
private theorem box36653_11_gram257_run8_eq : (box36653_11_gram257_run0.bind (run row36653Orientation.signs 8 0x61846052405164a0548065206120a685a0836052405154806520a386a685)) = box36653_11_gram257_run8 := by decide +kernel

private def box36653_11_gram257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram257_run8.bind (run row36653Orientation.signs 7 0x61846052405164a0548065206120))).map Grid.toRows)
private def box36653_11_gram257_run16 : Option (Grid 11) := box36653_11_gram257_run16Rows.map Grid.ofRows
private theorem box36653_11_gram257_run16_eq : (box36653_11_gram257_run8.bind (run row36653Orientation.signs 7 0x61846052405164a0548065206120)) = box36653_11_gram257_run16 := by decide +kernel

private theorem box36653_11_gram257_run : box36653_11_gram255_right.bind (run row36653Orientation.signs 23 0x61846052405164a0548065206120a685a0836052405154806520a386a68560524051548065206052815021506520) = box36653_11_gram257_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x61846052405164a0548065206120a685a0836052405154806520a386a68560524051548065206052815021506520 box36653_11_gram257_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x61846052405164a0548065206120a685a0836052405154806520a386a685 box36653_11_gram257_run8_eq (box36653_11_gram257_run16_eq))

private def box36653_11_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram257_run16 0 0 0 8 (62136645636465) false).map Grid.toRows)
private def box36653_11_gram257_left : Option (Grid 11) := box36653_11_gram257_leftRows.map Grid.ofRows
private theorem box36653_11_gram257_left_eq : splitChild? row36653Orientation.signs box36653_11_gram257_run16 0 0 0 8 (62136645636465) false = box36653_11_gram257_left := by decide +kernel

private def box36653_11_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram257_run16 0 0 0 8 (62136645636465) true).map Grid.toRows)
private def box36653_11_gram257_right : Option (Grid 11) := box36653_11_gram257_rightRows.map Grid.ofRows
private theorem box36653_11_gram257_right_eq : splitChild? row36653Orientation.signs box36653_11_gram257_run16 0 0 0 8 (62136645636465) true = box36653_11_gram257_right := by decide +kernel

private def box36653_11_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram257_left.bind (run row36653Orientation.signs 8 0x82618160814040866184643143806180318082508150))).map Grid.toRows)
private def box36653_11_gram258_run0 : Option (Grid 11) := box36653_11_gram258_run0Rows.map Grid.ofRows
private theorem box36653_11_gram258_run0_eq : (box36653_11_gram257_left.bind (run row36653Orientation.signs 8 0x82618160814040866184643143806180318082508150)) = box36653_11_gram258_run0 := by decide +kernel

private def box36653_11_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram258_run0.bind (run row36653Orientation.signs 3 0x826181608140))).map Grid.toRows)
private def box36653_11_gram258_run8 : Option (Grid 11) := box36653_11_gram258_run8Rows.map Grid.ofRows
private theorem box36653_11_gram258_run8_eq : (box36653_11_gram258_run0.bind (run row36653Orientation.signs 3 0x826181608140)) = box36653_11_gram258_run8 := by decide +kernel

private theorem box36653_11_gram258_run : box36653_11_gram257_left.bind (run row36653Orientation.signs 11 0x82618160814040866184643143806180318082508150) = box36653_11_gram258_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x82618160814040866184643143806180318082508150 box36653_11_gram258_run0_eq (box36653_11_gram258_run8_eq)

def box36653_11_gram258 : Tree 11 := .close 11 0x82618160814040866184643143806180318082508150
private theorem box36653_11_gram258_checked : box36653_11_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram257_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram258_run (by decide +kernel)

private def box36653_11_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram257_right.bind (run row36653Orientation.signs 8 0x6521652061206510618460846052405240516431548043806510421042864085618440516431548043806180318082508150))).map Grid.toRows)
private def box36653_11_gram259_run0 : Option (Grid 11) := box36653_11_gram259_run0Rows.map Grid.ofRows
private theorem box36653_11_gram259_run0_eq : (box36653_11_gram257_right.bind (run row36653Orientation.signs 8 0x6521652061206510618460846052405240516431548043806510421042864085618440516431548043806180318082508150)) = box36653_11_gram259_run0 := by decide +kernel

private def box36653_11_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram259_run0.bind (run row36653Orientation.signs 8 0x65216520612065106184608460524052405164315480438065104210428640856184))).map Grid.toRows)
private def box36653_11_gram259_run8 : Option (Grid 11) := box36653_11_gram259_run8Rows.map Grid.ofRows
private theorem box36653_11_gram259_run8_eq : (box36653_11_gram259_run0.bind (run row36653Orientation.signs 8 0x65216520612065106184608460524052405164315480438065104210428640856184)) = box36653_11_gram259_run8 := by decide +kernel

private def box36653_11_gram259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram259_run8.bind (run row36653Orientation.signs 8 0x652165206120651061846084605240524051))).map Grid.toRows)
private def box36653_11_gram259_run16 : Option (Grid 11) := box36653_11_gram259_run16Rows.map Grid.ofRows
private theorem box36653_11_gram259_run16_eq : (box36653_11_gram259_run8.bind (run row36653Orientation.signs 8 0x652165206120651061846084605240524051)) = box36653_11_gram259_run16 := by decide +kernel

private def box36653_11_gram259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram259_run16.bind (run row36653Orientation.signs 1 0x6521))).map Grid.toRows)
private def box36653_11_gram259_run24 : Option (Grid 11) := box36653_11_gram259_run24Rows.map Grid.ofRows
private theorem box36653_11_gram259_run24_eq : (box36653_11_gram259_run16.bind (run row36653Orientation.signs 1 0x6521)) = box36653_11_gram259_run24 := by decide +kernel

private theorem box36653_11_gram259_run : box36653_11_gram257_right.bind (run row36653Orientation.signs 25 0x6521652061206510618460846052405240516431548043806510421042864085618440516431548043806180318082508150) = box36653_11_gram259_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x6521652061206510618460846052405240516431548043806510421042864085618440516431548043806180318082508150 box36653_11_gram259_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x65216520612065106184608460524052405164315480438065104210428640856184 box36653_11_gram259_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x652165206120651061846084605240524051 box36653_11_gram259_run16_eq (box36653_11_gram259_run24_eq)))

def box36653_11_gram259 : Tree 11 := .close 25 0x6521652061206510618460846052405240516431548043806510421042864085618440516431548043806180318082508150
private theorem box36653_11_gram259_checked : box36653_11_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram257_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram259_run (by decide +kernel)

def box36653_11_gram257 : Tree 11 := .split 23 0x61846052405164a0548065206120a685a0836052405154806520a386a68560524051548065206052815021506520 0 8 (62136645636465) box36653_11_gram258 box36653_11_gram259
private theorem box36653_11_gram257_checked : box36653_11_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram255_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram257_run box36653_11_gram257_left_eq box36653_11_gram257_right_eq box36653_11_gram258_checked box36653_11_gram259_checked

def box36653_11_gram255 : Tree 11 := .split 6 0x60526520a052605265a8a285 0 5 (161947168607978) box36653_11_gram256 box36653_11_gram257
private theorem box36653_11_gram255_checked : box36653_11_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram254_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram255_run box36653_11_gram255_left_eq box36653_11_gram255_right_eq box36653_11_gram256_checked box36653_11_gram257_checked

private theorem box36653_11_gram260_run : box36653_11_gram254_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram254_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram254_right

private def box36653_11_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram254_right 0 0 5 8 (-112041907122223) false).map Grid.toRows)
private def box36653_11_gram260_left : Option (Grid 11) := box36653_11_gram260_leftRows.map Grid.ofRows
private theorem box36653_11_gram260_left_eq : splitChild? row36653Orientation.signs box36653_11_gram254_right 0 0 5 8 (-112041907122223) false = box36653_11_gram260_left := by decide +kernel

private def box36653_11_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram254_right 0 0 5 8 (-112041907122223) true).map Grid.toRows)
private def box36653_11_gram260_right : Option (Grid 11) := box36653_11_gram260_rightRows.map Grid.ofRows
private theorem box36653_11_gram260_right_eq : splitChild? row36653Orientation.signs box36653_11_gram254_right 0 0 5 8 (-112041907122223) true = box36653_11_gram260_right := by decide +kernel

private def box36653_11_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram260_left.bind (run row36653Orientation.signs 5 0xa052a285318082508150))).map Grid.toRows)
private def box36653_11_gram261_run0 : Option (Grid 11) := box36653_11_gram261_run0Rows.map Grid.ofRows
private theorem box36653_11_gram261_run0_eq : (box36653_11_gram260_left.bind (run row36653Orientation.signs 5 0xa052a285318082508150)) = box36653_11_gram261_run0 := by decide +kernel

private theorem box36653_11_gram261_run : box36653_11_gram260_left.bind (run row36653Orientation.signs 5 0xa052a285318082508150) = box36653_11_gram261_run0 :=
  box36653_11_gram261_run0_eq

private def box36653_11_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram261_run0 0 0 0 5 (161947168607978) false).map Grid.toRows)
private def box36653_11_gram261_left : Option (Grid 11) := box36653_11_gram261_leftRows.map Grid.ofRows
private theorem box36653_11_gram261_left_eq : splitChild? row36653Orientation.signs box36653_11_gram261_run0 0 0 0 5 (161947168607978) false = box36653_11_gram261_left := by decide +kernel

private def box36653_11_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram261_run0 0 0 0 5 (161947168607978) true).map Grid.toRows)
private def box36653_11_gram261_right : Option (Grid 11) := box36653_11_gram261_rightRows.map Grid.ofRows
private theorem box36653_11_gram261_right_eq : splitChild? row36653Orientation.signs box36653_11_gram261_run0 0 0 0 5 (161947168607978) true = box36653_11_gram261_right := by decide +kernel

private def box36653_11_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram261_left.bind (run row36653Orientation.signs 6 0x80a5a083a350a08553805310))).map Grid.toRows)
private def box36653_11_gram262_run0 : Option (Grid 11) := box36653_11_gram262_run0Rows.map Grid.ofRows
private theorem box36653_11_gram262_run0_eq : (box36653_11_gram261_left.bind (run row36653Orientation.signs 6 0x80a5a083a350a08553805310)) = box36653_11_gram262_run0 := by decide +kernel

private theorem box36653_11_gram262_run : box36653_11_gram261_left.bind (run row36653Orientation.signs 6 0x80a5a083a350a08553805310) = box36653_11_gram262_run0 :=
  box36653_11_gram262_run0_eq

def box36653_11_gram262 : Tree 11 := .close 6 0x80a5a083a350a08553805310
private theorem box36653_11_gram262_checked : box36653_11_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram261_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram262_run (by decide +kernel)

private def box36653_11_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram261_right.bind (run row36653Orientation.signs 8 0x853053a8a385a36553a8a386a6856582538082505310))).map Grid.toRows)
private def box36653_11_gram263_run0 : Option (Grid 11) := box36653_11_gram263_run0Rows.map Grid.ofRows
private theorem box36653_11_gram263_run0_eq : (box36653_11_gram261_right.bind (run row36653Orientation.signs 8 0x853053a8a385a36553a8a386a6856582538082505310)) = box36653_11_gram263_run0 := by decide +kernel

private def box36653_11_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram263_run0.bind (run row36653Orientation.signs 3 0x853053a8a385))).map Grid.toRows)
private def box36653_11_gram263_run8 : Option (Grid 11) := box36653_11_gram263_run8Rows.map Grid.ofRows
private theorem box36653_11_gram263_run8_eq : (box36653_11_gram263_run0.bind (run row36653Orientation.signs 3 0x853053a8a385)) = box36653_11_gram263_run8 := by decide +kernel

private theorem box36653_11_gram263_run : box36653_11_gram261_right.bind (run row36653Orientation.signs 11 0x853053a8a385a36553a8a386a6856582538082505310) = box36653_11_gram263_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x853053a8a385a36553a8a386a6856582538082505310 box36653_11_gram263_run0_eq (box36653_11_gram263_run8_eq)

def box36653_11_gram263 : Tree 11 := .close 11 0x853053a8a385a36553a8a386a6856582538082505310
private theorem box36653_11_gram263_checked : box36653_11_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram261_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram263_run (by decide +kernel)

def box36653_11_gram261 : Tree 11 := .split 5 0xa052a285318082508150 0 5 (161947168607978) box36653_11_gram262 box36653_11_gram263
private theorem box36653_11_gram261_checked : box36653_11_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram260_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram261_run box36653_11_gram261_left_eq box36653_11_gram261_right_eq box36653_11_gram262_checked box36653_11_gram263_checked

private def box36653_11_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram260_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150))).map Grid.toRows)
private def box36653_11_gram264_run0 : Option (Grid 11) := box36653_11_gram264_run0Rows.map Grid.ofRows
private theorem box36653_11_gram264_run0_eq : (box36653_11_gram260_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150)) = box36653_11_gram264_run0 := by decide +kernel

private theorem box36653_11_gram264_run : box36653_11_gram260_right.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150) = box36653_11_gram264_run0 :=
  box36653_11_gram264_run0_eq

private def box36653_11_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram264_run0 0 0 0 5 (161947168607978) false).map Grid.toRows)
private def box36653_11_gram264_left : Option (Grid 11) := box36653_11_gram264_leftRows.map Grid.ofRows
private theorem box36653_11_gram264_left_eq : splitChild? row36653Orientation.signs box36653_11_gram264_run0 0 0 0 5 (161947168607978) false = box36653_11_gram264_left := by decide +kernel

private def box36653_11_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram264_run0 0 0 0 5 (161947168607978) true).map Grid.toRows)
private def box36653_11_gram264_right : Option (Grid 11) := box36653_11_gram264_rightRows.map Grid.ofRows
private theorem box36653_11_gram264_right_eq : splitChild? row36653Orientation.signs box36653_11_gram264_run0 0 0 0 5 (161947168607978) true = box36653_11_gram264_right := by decide +kernel

private def box36653_11_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram264_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380))).map Grid.toRows)
private def box36653_11_gram265_run0 : Option (Grid 11) := box36653_11_gram265_run0Rows.map Grid.ofRows
private theorem box36653_11_gram265_run0_eq : (box36653_11_gram264_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380)) = box36653_11_gram265_run0 := by decide +kernel

private theorem box36653_11_gram265_run : box36653_11_gram264_left.bind (run row36653Orientation.signs 5 0x80a5a083a350a0855380) = box36653_11_gram265_run0 :=
  box36653_11_gram265_run0_eq

def box36653_11_gram265 : Tree 11 := .close 5 0x80a5a083a350a0855380
private theorem box36653_11_gram265_checked : box36653_11_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram264_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram265_run (by decide +kernel)

private def box36653_11_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram264_right.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250))).map Grid.toRows)
private def box36653_11_gram266_run0 : Option (Grid 11) := box36653_11_gram266_run0Rows.map Grid.ofRows
private theorem box36653_11_gram266_run0_eq : (box36653_11_gram264_right.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250)) = box36653_11_gram266_run0 := by decide +kernel

private theorem box36653_11_gram266_run : box36653_11_gram264_right.bind (run row36653Orientation.signs 7 0x853053a8a365a685658253808250) = box36653_11_gram266_run0 :=
  box36653_11_gram266_run0_eq

def box36653_11_gram266 : Tree 11 := .close 7 0x853053a8a365a685658253808250
private theorem box36653_11_gram266_checked : box36653_11_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram264_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram266_run (by decide +kernel)

def box36653_11_gram264 : Tree 11 := .split 6 0xa0525310a285318082508150 0 5 (161947168607978) box36653_11_gram265 box36653_11_gram266
private theorem box36653_11_gram264_checked : box36653_11_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram260_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram264_run box36653_11_gram264_left_eq box36653_11_gram264_right_eq box36653_11_gram265_checked box36653_11_gram266_checked

def box36653_11_gram260 : Tree 11 := .split 0 0x0 5 8 (-112041907122223) box36653_11_gram261 box36653_11_gram264
private theorem box36653_11_gram260_checked : box36653_11_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram254_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram260_run box36653_11_gram260_left_eq box36653_11_gram260_right_eq box36653_11_gram261_checked box36653_11_gram264_checked

def box36653_11_gram254 : Tree 11 := .split 1 0xa083 5 8 (-124518222493662) box36653_11_gram255 box36653_11_gram260
private theorem box36653_11_gram254_checked : box36653_11_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram253_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram254_run box36653_11_gram254_left_eq box36653_11_gram254_right_eq box36653_11_gram255_checked box36653_11_gram260_checked

private theorem box36653_11_gram267_run : box36653_11_gram253_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram253_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram253_right

private def box36653_11_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram253_right 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram267_left : Option (Grid 11) := box36653_11_gram267_leftRows.map Grid.ofRows
private theorem box36653_11_gram267_left_eq : splitChild? row36653Orientation.signs box36653_11_gram253_right 0 0 5 8 (-124518222493662) false = box36653_11_gram267_left := by decide +kernel

private def box36653_11_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram253_right 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram267_right : Option (Grid 11) := box36653_11_gram267_rightRows.map Grid.ofRows
private theorem box36653_11_gram267_right_eq : splitChild? row36653Orientation.signs box36653_11_gram253_right 0 0 5 8 (-124518222493662) true = box36653_11_gram267_right := by decide +kernel

private def box36653_11_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram267_left.bind (run row36653Orientation.signs 8 0xa3844051548043806520a685a05260524051548065a8a2854085))).map Grid.toRows)
private def box36653_11_gram268_run0 : Option (Grid 11) := box36653_11_gram268_run0Rows.map Grid.ofRows
private theorem box36653_11_gram268_run0_eq : (box36653_11_gram267_left.bind (run row36653Orientation.signs 8 0xa3844051548043806520a685a05260524051548065a8a2854085)) = box36653_11_gram268_run0 := by decide +kernel

private def box36653_11_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram268_run0.bind (run row36653Orientation.signs 5 0xa3844051548043806520))).map Grid.toRows)
private def box36653_11_gram268_run8 : Option (Grid 11) := box36653_11_gram268_run8Rows.map Grid.ofRows
private theorem box36653_11_gram268_run8_eq : (box36653_11_gram268_run0.bind (run row36653Orientation.signs 5 0xa3844051548043806520)) = box36653_11_gram268_run8 := by decide +kernel

private theorem box36653_11_gram268_run : box36653_11_gram267_left.bind (run row36653Orientation.signs 13 0xa3844051548043806520a685a05260524051548065a8a2854085) = box36653_11_gram268_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa3844051548043806520a685a05260524051548065a8a2854085 box36653_11_gram268_run0_eq (box36653_11_gram268_run8_eq)

private def box36653_11_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram268_run8 0 0 0 8 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram268_left : Option (Grid 11) := box36653_11_gram268_leftRows.map Grid.ofRows
private theorem box36653_11_gram268_left_eq : splitChild? row36653Orientation.signs box36653_11_gram268_run8 0 0 0 8 (87089276379343) false = box36653_11_gram268_left := by decide +kernel

private def box36653_11_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram268_run8 0 0 0 8 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram268_right : Option (Grid 11) := box36653_11_gram268_rightRows.map Grid.ofRows
private theorem box36653_11_gram268_right_eq : splitChild? row36653Orientation.signs box36653_11_gram268_run8 0 0 0 8 (87089276379343) true = box36653_11_gram268_right := by decide +kernel

private def box36653_11_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram268_left.bind (run row36653Orientation.signs 8 0x408660846052405164806520541065a840864063a6436052643164a043806520612065a84063a643605264a0438065a86184a083a64340515480438031808150))).map Grid.toRows)
private def box36653_11_gram269_run0 : Option (Grid 11) := box36653_11_gram269_run0Rows.map Grid.ofRows
private theorem box36653_11_gram269_run0_eq : (box36653_11_gram268_left.bind (run row36653Orientation.signs 8 0x408660846052405164806520541065a840864063a6436052643164a043806520612065a84063a643605264a0438065a86184a083a64340515480438031808150)) = box36653_11_gram269_run0 := by decide +kernel

private def box36653_11_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram269_run0.bind (run row36653Orientation.signs 8 0x408660846052405164806520541065a840864063a6436052643164a043806520612065a84063a643605264a0438065a8))).map Grid.toRows)
private def box36653_11_gram269_run8 : Option (Grid 11) := box36653_11_gram269_run8Rows.map Grid.ofRows
private theorem box36653_11_gram269_run8_eq : (box36653_11_gram269_run0.bind (run row36653Orientation.signs 8 0x408660846052405164806520541065a840864063a6436052643164a043806520612065a84063a643605264a0438065a8)) = box36653_11_gram269_run8 := by decide +kernel

private def box36653_11_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram269_run8.bind (run row36653Orientation.signs 8 0x408660846052405164806520541065a840864063a6436052643164a043806520))).map Grid.toRows)
private def box36653_11_gram269_run16 : Option (Grid 11) := box36653_11_gram269_run16Rows.map Grid.ofRows
private theorem box36653_11_gram269_run16_eq : (box36653_11_gram269_run8.bind (run row36653Orientation.signs 8 0x408660846052405164806520541065a840864063a6436052643164a043806520)) = box36653_11_gram269_run16 := by decide +kernel

private def box36653_11_gram269_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram269_run16.bind (run row36653Orientation.signs 8 0x408660846052405164806520541065a8))).map Grid.toRows)
private def box36653_11_gram269_run24 : Option (Grid 11) := box36653_11_gram269_run24Rows.map Grid.ofRows
private theorem box36653_11_gram269_run24_eq : (box36653_11_gram269_run16.bind (run row36653Orientation.signs 8 0x408660846052405164806520541065a8)) = box36653_11_gram269_run24 := by decide +kernel

private theorem box36653_11_gram269_run : box36653_11_gram268_left.bind (run row36653Orientation.signs 32 0x408660846052405164806520541065a840864063a6436052643164a043806520612065a84063a643605264a0438065a86184a083a64340515480438031808150) = box36653_11_gram269_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x408660846052405164806520541065a840864063a6436052643164a043806520612065a84063a643605264a0438065a86184a083a64340515480438031808150 box36653_11_gram269_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x408660846052405164806520541065a840864063a6436052643164a043806520612065a84063a643605264a0438065a8 box36653_11_gram269_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x408660846052405164806520541065a840864063a6436052643164a043806520 box36653_11_gram269_run16_eq (box36653_11_gram269_run24_eq)))

def box36653_11_gram269 : Tree 11 := .close 32 0x408660846052405164806520541065a840864063a6436052643164a043806520612065a84063a643605264a0438065a86184a083a64340515480438031808150
private theorem box36653_11_gram269_checked : box36653_11_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram268_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram269_run (by decide +kernel)

private def box36653_11_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram268_right.bind (run row36653Orientation.signs 8 0x4086605264314380612065a840856184a64340515480438031808150))).map Grid.toRows)
private def box36653_11_gram270_run0 : Option (Grid 11) := box36653_11_gram270_run0Rows.map Grid.ofRows
private theorem box36653_11_gram270_run0_eq : (box36653_11_gram268_right.bind (run row36653Orientation.signs 8 0x4086605264314380612065a840856184a64340515480438031808150)) = box36653_11_gram270_run0 := by decide +kernel

private def box36653_11_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram270_run0.bind (run row36653Orientation.signs 6 0x4086605264314380612065a8))).map Grid.toRows)
private def box36653_11_gram270_run8 : Option (Grid 11) := box36653_11_gram270_run8Rows.map Grid.ofRows
private theorem box36653_11_gram270_run8_eq : (box36653_11_gram270_run0.bind (run row36653Orientation.signs 6 0x4086605264314380612065a8)) = box36653_11_gram270_run8 := by decide +kernel

private theorem box36653_11_gram270_run : box36653_11_gram268_right.bind (run row36653Orientation.signs 14 0x4086605264314380612065a840856184a64340515480438031808150) = box36653_11_gram270_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x4086605264314380612065a840856184a64340515480438031808150 box36653_11_gram270_run0_eq (box36653_11_gram270_run8_eq)

def box36653_11_gram270 : Tree 11 := .close 14 0x4086605264314380612065a840856184a64340515480438031808150
private theorem box36653_11_gram270_checked : box36653_11_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram268_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram270_run (by decide +kernel)

def box36653_11_gram268 : Tree 11 := .split 13 0xa3844051548043806520a685a05260524051548065a8a2854085 0 8 (87089276379343) box36653_11_gram269 box36653_11_gram270
private theorem box36653_11_gram268_checked : box36653_11_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram267_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram268_run box36653_11_gram268_left_eq box36653_11_gram268_right_eq box36653_11_gram269_checked box36653_11_gram270_checked

private theorem box36653_11_gram271_run : box36653_11_gram267_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram267_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram267_right

private def box36653_11_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram267_right 0 0 0 8 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram271_left : Option (Grid 11) := box36653_11_gram271_leftRows.map Grid.ofRows
private theorem box36653_11_gram271_left_eq : splitChild? row36653Orientation.signs box36653_11_gram267_right 0 0 0 8 (87089276379343) false = box36653_11_gram271_left := by decide +kernel

private def box36653_11_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram267_right 0 0 0 8 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram271_right : Option (Grid 11) := box36653_11_gram271_rightRows.map Grid.ofRows
private theorem box36653_11_gram271_right_eq : splitChild? row36653Orientation.signs box36653_11_gram267_right 0 0 0 8 (87089276379343) true = box36653_11_gram271_right := by decide +kernel

private def box36653_11_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram271_left.bind (run row36653Orientation.signs 6 0x425153106483438031808150))).map Grid.toRows)
private def box36653_11_gram272_run0 : Option (Grid 11) := box36653_11_gram272_run0Rows.map Grid.ofRows
private theorem box36653_11_gram272_run0_eq : (box36653_11_gram271_left.bind (run row36653Orientation.signs 6 0x425153106483438031808150)) = box36653_11_gram272_run0 := by decide +kernel

private theorem box36653_11_gram272_run : box36653_11_gram271_left.bind (run row36653Orientation.signs 6 0x425153106483438031808150) = box36653_11_gram272_run0 :=
  box36653_11_gram272_run0_eq

private def box36653_11_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram272_run0 0 0 5 8 (-112041907122223) false).map Grid.toRows)
private def box36653_11_gram272_left : Option (Grid 11) := box36653_11_gram272_leftRows.map Grid.ofRows
private theorem box36653_11_gram272_left_eq : splitChild? row36653Orientation.signs box36653_11_gram272_run0 0 0 5 8 (-112041907122223) false = box36653_11_gram272_left := by decide +kernel

private def box36653_11_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram272_run0 0 0 5 8 (-112041907122223) true).map Grid.toRows)
private def box36653_11_gram272_right : Option (Grid 11) := box36653_11_gram272_rightRows.map Grid.ofRows
private theorem box36653_11_gram272_right_eq : splitChild? row36653Orientation.signs box36653_11_gram272_run0 0 0 5 8 (-112041907122223) true = box36653_11_gram272_right := by decide +kernel

private def box36653_11_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram272_left.bind (run row36653Orientation.signs 8 0xa08353a8a38461846431438061844051643161206184a052603254803210a285318082508150))).map Grid.toRows)
private def box36653_11_gram273_run0 : Option (Grid 11) := box36653_11_gram273_run0Rows.map Grid.ofRows
private theorem box36653_11_gram273_run0_eq : (box36653_11_gram272_left.bind (run row36653Orientation.signs 8 0xa08353a8a38461846431438061844051643161206184a052603254803210a285318082508150)) = box36653_11_gram273_run0 := by decide +kernel

private def box36653_11_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram273_run0.bind (run row36653Orientation.signs 8 0xa08353a8a38461846431438061844051643161206184))).map Grid.toRows)
private def box36653_11_gram273_run8 : Option (Grid 11) := box36653_11_gram273_run8Rows.map Grid.ofRows
private theorem box36653_11_gram273_run8_eq : (box36653_11_gram273_run0.bind (run row36653Orientation.signs 8 0xa08353a8a38461846431438061844051643161206184)) = box36653_11_gram273_run8 := by decide +kernel

private def box36653_11_gram273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram273_run8.bind (run row36653Orientation.signs 3 0xa08353a8a384))).map Grid.toRows)
private def box36653_11_gram273_run16 : Option (Grid 11) := box36653_11_gram273_run16Rows.map Grid.ofRows
private theorem box36653_11_gram273_run16_eq : (box36653_11_gram273_run8.bind (run row36653Orientation.signs 3 0xa08353a8a384)) = box36653_11_gram273_run16 := by decide +kernel

private theorem box36653_11_gram273_run : box36653_11_gram272_left.bind (run row36653Orientation.signs 19 0xa08353a8a38461846431438061844051643161206184a052603254803210a285318082508150) = box36653_11_gram273_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa08353a8a38461846431438061844051643161206184a052603254803210a285318082508150 box36653_11_gram273_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa08353a8a38461846431438061844051643161206184 box36653_11_gram273_run8_eq (box36653_11_gram273_run16_eq))

private def box36653_11_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram273_run16 0 0 0 5 (161947168607978) false).map Grid.toRows)
private def box36653_11_gram273_left : Option (Grid 11) := box36653_11_gram273_leftRows.map Grid.ofRows
private theorem box36653_11_gram273_left_eq : splitChild? row36653Orientation.signs box36653_11_gram273_run16 0 0 0 5 (161947168607978) false = box36653_11_gram273_left := by decide +kernel

private def box36653_11_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram273_run16 0 0 0 5 (161947168607978) true).map Grid.toRows)
private def box36653_11_gram273_right : Option (Grid 11) := box36653_11_gram273_rightRows.map Grid.ofRows
private theorem box36653_11_gram273_right_eq : splitChild? row36653Orientation.signs box36653_11_gram273_run16 0 0 0 5 (161947168607978) true = box36653_11_gram273_right := by decide +kernel

private def box36653_11_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram273_left.bind (run row36653Orientation.signs 8 0x42515431432143805420321053a8a3864286a6856453658240814231548053803180825081502150))).map Grid.toRows)
private def box36653_11_gram274_run0 : Option (Grid 11) := box36653_11_gram274_run0Rows.map Grid.ofRows
private theorem box36653_11_gram274_run0_eq : (box36653_11_gram273_left.bind (run row36653Orientation.signs 8 0x42515431432143805420321053a8a3864286a6856453658240814231548053803180825081502150)) = box36653_11_gram274_run0 := by decide +kernel

private def box36653_11_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram274_run0.bind (run row36653Orientation.signs 8 0x42515431432143805420321053a8a3864286a68564536582))).map Grid.toRows)
private def box36653_11_gram274_run8 : Option (Grid 11) := box36653_11_gram274_run8Rows.map Grid.ofRows
private theorem box36653_11_gram274_run8_eq : (box36653_11_gram274_run0.bind (run row36653Orientation.signs 8 0x42515431432143805420321053a8a3864286a68564536582)) = box36653_11_gram274_run8 := by decide +kernel

private def box36653_11_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram274_run8.bind (run row36653Orientation.signs 4 0x4251543143214380))).map Grid.toRows)
private def box36653_11_gram274_run16 : Option (Grid 11) := box36653_11_gram274_run16Rows.map Grid.ofRows
private theorem box36653_11_gram274_run16_eq : (box36653_11_gram274_run8.bind (run row36653Orientation.signs 4 0x4251543143214380)) = box36653_11_gram274_run16 := by decide +kernel

private theorem box36653_11_gram274_run : box36653_11_gram273_left.bind (run row36653Orientation.signs 20 0x42515431432143805420321053a8a3864286a6856453658240814231548053803180825081502150) = box36653_11_gram274_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x42515431432143805420321053a8a3864286a6856453658240814231548053803180825081502150 box36653_11_gram274_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x42515431432143805420321053a8a3864286a68564536582 box36653_11_gram274_run8_eq (box36653_11_gram274_run16_eq))

def box36653_11_gram274 : Tree 11 := .close 20 0x42515431432143805420321053a8a3864286a6856453658240814231548053803180825081502150
private theorem box36653_11_gram274_checked : box36653_11_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram273_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram274_run (by decide +kernel)

private def box36653_11_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram273_right.bind (run row36653Orientation.signs 8 0x50414021421040a642862186a6856184645361536582605240816531548053803180825081502150))).map Grid.toRows)
private def box36653_11_gram275_run0 : Option (Grid 11) := box36653_11_gram275_run0Rows.map Grid.ofRows
private theorem box36653_11_gram275_run0_eq : (box36653_11_gram273_right.bind (run row36653Orientation.signs 8 0x50414021421040a642862186a6856184645361536582605240816531548053803180825081502150)) = box36653_11_gram275_run0 := by decide +kernel

private def box36653_11_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram275_run0.bind (run row36653Orientation.signs 8 0x50414021421040a642862186a68561846453615365826052))).map Grid.toRows)
private def box36653_11_gram275_run8 : Option (Grid 11) := box36653_11_gram275_run8Rows.map Grid.ofRows
private theorem box36653_11_gram275_run8_eq : (box36653_11_gram275_run0.bind (run row36653Orientation.signs 8 0x50414021421040a642862186a68561846453615365826052)) = box36653_11_gram275_run8 := by decide +kernel

private def box36653_11_gram275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram275_run8.bind (run row36653Orientation.signs 4 0x50414021421040a6))).map Grid.toRows)
private def box36653_11_gram275_run16 : Option (Grid 11) := box36653_11_gram275_run16Rows.map Grid.ofRows
private theorem box36653_11_gram275_run16_eq : (box36653_11_gram275_run8.bind (run row36653Orientation.signs 4 0x50414021421040a6)) = box36653_11_gram275_run16 := by decide +kernel

private theorem box36653_11_gram275_run : box36653_11_gram273_right.bind (run row36653Orientation.signs 20 0x50414021421040a642862186a6856184645361536582605240816531548053803180825081502150) = box36653_11_gram275_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x50414021421040a642862186a6856184645361536582605240816531548053803180825081502150 box36653_11_gram275_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x50414021421040a642862186a68561846453615365826052 box36653_11_gram275_run8_eq (box36653_11_gram275_run16_eq))

def box36653_11_gram275 : Tree 11 := .close 20 0x50414021421040a642862186a6856184645361536582605240816531548053803180825081502150
private theorem box36653_11_gram275_checked : box36653_11_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram273_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram275_run (by decide +kernel)

def box36653_11_gram273 : Tree 11 := .split 19 0xa08353a8a38461846431438061844051643161206184a052603254803210a285318082508150 0 5 (161947168607978) box36653_11_gram274 box36653_11_gram275
private theorem box36653_11_gram273_checked : box36653_11_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram272_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram273_run box36653_11_gram273_left_eq box36653_11_gram273_right_eq box36653_11_gram274_checked box36653_11_gram275_checked

private def box36653_11_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram272_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250))).map Grid.toRows)
private def box36653_11_gram276_run0 : Option (Grid 11) := box36653_11_gram276_run0Rows.map Grid.ofRows
private theorem box36653_11_gram276_run0_eq : (box36653_11_gram272_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250)) = box36653_11_gram276_run0 := by decide +kernel

private theorem box36653_11_gram276_run : box36653_11_gram272_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a052a2858250) = box36653_11_gram276_run0 :=
  box36653_11_gram276_run0_eq

def box36653_11_gram276 : Tree 11 := .close 7 0x80a5a083a340a085a052a2858250
private theorem box36653_11_gram276_checked : box36653_11_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram272_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram276_run (by decide +kernel)

def box36653_11_gram272 : Tree 11 := .split 6 0x425153106483438031808150 5 8 (-112041907122223) box36653_11_gram273 box36653_11_gram276
private theorem box36653_11_gram272_checked : box36653_11_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram271_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram272_run box36653_11_gram272_left_eq box36653_11_gram272_right_eq box36653_11_gram273_checked box36653_11_gram276_checked

private def box36653_11_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram271_right.bind (run row36653Orientation.signs 8 0x504154804086406360524051643165206120651060526520651061846052643154806520612065a86184a6436052643143806520612060524051548065a861846483a643438031808150))).map Grid.toRows)
private def box36653_11_gram277_run0 : Option (Grid 11) := box36653_11_gram277_run0Rows.map Grid.ofRows
private theorem box36653_11_gram277_run0_eq : (box36653_11_gram271_right.bind (run row36653Orientation.signs 8 0x504154804086406360524051643165206120651060526520651061846052643154806520612065a86184a6436052643143806520612060524051548065a861846483a643438031808150)) = box36653_11_gram277_run0 := by decide +kernel

private def box36653_11_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram277_run0.bind (run row36653Orientation.signs 8 0x504154804086406360524051643165206120651060526520651061846052643154806520612065a86184a6436052643143806520612060524051))).map Grid.toRows)
private def box36653_11_gram277_run8 : Option (Grid 11) := box36653_11_gram277_run8Rows.map Grid.ofRows
private theorem box36653_11_gram277_run8_eq : (box36653_11_gram277_run0.bind (run row36653Orientation.signs 8 0x504154804086406360524051643165206120651060526520651061846052643154806520612065a86184a6436052643143806520612060524051)) = box36653_11_gram277_run8 := by decide +kernel

private def box36653_11_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram277_run8.bind (run row36653Orientation.signs 8 0x504154804086406360524051643165206120651060526520651061846052643154806520612065a86184))).map Grid.toRows)
private def box36653_11_gram277_run16 : Option (Grid 11) := box36653_11_gram277_run16Rows.map Grid.ofRows
private theorem box36653_11_gram277_run16_eq : (box36653_11_gram277_run8.bind (run row36653Orientation.signs 8 0x504154804086406360524051643165206120651060526520651061846052643154806520612065a86184)) = box36653_11_gram277_run16 := by decide +kernel

private def box36653_11_gram277_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram277_run16.bind (run row36653Orientation.signs 8 0x5041548040864063605240516431652061206510605265206510))).map Grid.toRows)
private def box36653_11_gram277_run24 : Option (Grid 11) := box36653_11_gram277_run24Rows.map Grid.ofRows
private theorem box36653_11_gram277_run24_eq : (box36653_11_gram277_run16.bind (run row36653Orientation.signs 8 0x5041548040864063605240516431652061206510605265206510)) = box36653_11_gram277_run24 := by decide +kernel

private def box36653_11_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram277_run24.bind (run row36653Orientation.signs 5 0x50415480408640636052))).map Grid.toRows)
private def box36653_11_gram277_run32 : Option (Grid 11) := box36653_11_gram277_run32Rows.map Grid.ofRows
private theorem box36653_11_gram277_run32_eq : (box36653_11_gram277_run24.bind (run row36653Orientation.signs 5 0x50415480408640636052)) = box36653_11_gram277_run32 := by decide +kernel

private theorem box36653_11_gram277_run : box36653_11_gram271_right.bind (run row36653Orientation.signs 37 0x504154804086406360524051643165206120651060526520651061846052643154806520612065a86184a6436052643143806520612060524051548065a861846483a643438031808150) = box36653_11_gram277_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x504154804086406360524051643165206120651060526520651061846052643154806520612065a86184a6436052643143806520612060524051548065a861846483a643438031808150 box36653_11_gram277_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x504154804086406360524051643165206120651060526520651061846052643154806520612065a86184a6436052643143806520612060524051 box36653_11_gram277_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x504154804086406360524051643165206120651060526520651061846052643154806520612065a86184 box36653_11_gram277_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x5041548040864063605240516431652061206510605265206510 box36653_11_gram277_run24_eq (box36653_11_gram277_run32_eq))))

def box36653_11_gram277 : Tree 11 := .close 37 0x504154804086406360524051643165206120651060526520651061846052643154806520612065a86184a6436052643143806520612060524051548065a861846483a643438031808150
private theorem box36653_11_gram277_checked : box36653_11_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram271_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram277_run (by decide +kernel)

def box36653_11_gram271 : Tree 11 := .split 0 0x0 0 8 (87089276379343) box36653_11_gram272 box36653_11_gram277
private theorem box36653_11_gram271_checked : box36653_11_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram267_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram271_run box36653_11_gram271_left_eq box36653_11_gram271_right_eq box36653_11_gram272_checked box36653_11_gram277_checked

def box36653_11_gram267 : Tree 11 := .split 0 0x0 5 8 (-124518222493662) box36653_11_gram268 box36653_11_gram271
private theorem box36653_11_gram267_checked : box36653_11_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram253_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram267_run box36653_11_gram267_left_eq box36653_11_gram267_right_eq box36653_11_gram268_checked box36653_11_gram271_checked

def box36653_11_gram253 : Tree 11 := .split 1 0x2150 0 8 (74612961007904) box36653_11_gram254 box36653_11_gram267
theorem box36653_11_gram253_checked : box36653_11_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram252_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram253_run box36653_11_gram253_left_eq box36653_11_gram253_right_eq box36653_11_gram254_checked box36653_11_gram267_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
