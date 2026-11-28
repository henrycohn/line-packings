module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box09.Bounds

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_9_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram212_left.bind (run row36653Orientation.signs 2 0x42102150))).map Grid.toRows)
private def box36653_9_gram213_run0 : Option (Grid 11) := box36653_9_gram213_run0Rows.map Grid.ofRows
private theorem box36653_9_gram213_run0_eq : (box36653_9_gram212_left.bind (run row36653Orientation.signs 2 0x42102150)) = box36653_9_gram213_run0 := by decide +kernel

private theorem box36653_9_gram213_run : box36653_9_gram212_left.bind (run row36653Orientation.signs 2 0x42102150) = box36653_9_gram213_run0 :=
  box36653_9_gram213_run0_eq

private def box36653_9_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram213_run0 0 0 0 8 (72774703502950) false).map Grid.toRows)
private def box36653_9_gram213_left : Option (Grid 11) := box36653_9_gram213_leftRows.map Grid.ofRows
private theorem box36653_9_gram213_left_eq : splitChild? row36653Orientation.signs box36653_9_gram213_run0 0 0 0 8 (72774703502950) false = box36653_9_gram213_left := by decide +kernel

private def box36653_9_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram213_run0 0 0 0 8 (72774703502950) true).map Grid.toRows)
private def box36653_9_gram213_right : Option (Grid 11) := box36653_9_gram213_rightRows.map Grid.ofRows
private theorem box36653_9_gram213_right_eq : splitChild? row36653Orientation.signs box36653_9_gram213_run0 0 0 0 8 (72774703502950) true = box36653_9_gram213_right := by decide +kernel

private def box36653_9_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram213_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_9_gram214_run0 : Option (Grid 11) := box36653_9_gram214_run0Rows.map Grid.ofRows
private theorem box36653_9_gram214_run0_eq : (box36653_9_gram213_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_9_gram214_run0 := by decide +kernel

private theorem box36653_9_gram214_run : box36653_9_gram213_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_9_gram214_run0 :=
  box36653_9_gram214_run0_eq

private def box36653_9_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram214_run0 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram214_left : Option (Grid 11) := box36653_9_gram214_leftRows.map Grid.ofRows
private theorem box36653_9_gram214_left_eq : splitChild? row36653Orientation.signs box36653_9_gram214_run0 0 0 5 8 (-123071375937893) false = box36653_9_gram214_left := by decide +kernel

private def box36653_9_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram214_run0 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram214_right : Option (Grid 11) := box36653_9_gram214_rightRows.map Grid.ofRows
private theorem box36653_9_gram214_right_eq : splitChild? row36653Orientation.signs box36653_9_gram214_run0 0 0 5 8 (-123071375937893) true = box36653_9_gram214_right := by decide +kernel

private def box36653_9_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram214_left.bind (run row36653Orientation.signs 8 0x64a06120a68565206052652060526520a05260524051548065a8a28540515480))).map Grid.toRows)
private def box36653_9_gram215_run0 : Option (Grid 11) := box36653_9_gram215_run0Rows.map Grid.ofRows
private theorem box36653_9_gram215_run0_eq : (box36653_9_gram214_left.bind (run row36653Orientation.signs 8 0x64a06120a68565206052652060526520a05260524051548065a8a28540515480)) = box36653_9_gram215_run0 := by decide +kernel

private def box36653_9_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram215_run0.bind (run row36653Orientation.signs 8 0x64a06120a68565206052652060526520))).map Grid.toRows)
private def box36653_9_gram215_run8 : Option (Grid 11) := box36653_9_gram215_run8Rows.map Grid.ofRows
private theorem box36653_9_gram215_run8_eq : (box36653_9_gram215_run0.bind (run row36653Orientation.signs 8 0x64a06120a68565206052652060526520)) = box36653_9_gram215_run8 := by decide +kernel

private theorem box36653_9_gram215_run : box36653_9_gram214_left.bind (run row36653Orientation.signs 16 0x64a06120a68565206052652060526520a05260524051548065a8a28540515480) = box36653_9_gram215_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x64a06120a68565206052652060526520a05260524051548065a8a28540515480 box36653_9_gram215_run0_eq (box36653_9_gram215_run8_eq)

private def box36653_9_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram215_run8 0 0 0 5 (160793880264098) false).map Grid.toRows)
private def box36653_9_gram215_left : Option (Grid 11) := box36653_9_gram215_leftRows.map Grid.ofRows
private theorem box36653_9_gram215_left_eq : splitChild? row36653Orientation.signs box36653_9_gram215_run8 0 0 0 5 (160793880264098) false = box36653_9_gram215_left := by decide +kernel

private def box36653_9_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram215_run8 0 0 0 5 (160793880264098) true).map Grid.toRows)
private def box36653_9_gram215_right : Option (Grid 11) := box36653_9_gram215_rightRows.map Grid.ofRows
private theorem box36653_9_gram215_right_eq : splitChild? row36653Orientation.signs box36653_9_gram215_run8 0 0 0 5 (160793880264098) true = box36653_9_gram215_right := by decide +kernel

private def box36653_9_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram215_left.bind (run row36653Orientation.signs 8 0x8261823181608130612031206184605232616431438031606520612065106184605231808250815021506520))).map Grid.toRows)
private def box36653_9_gram216_run0 : Option (Grid 11) := box36653_9_gram216_run0Rows.map Grid.ofRows
private theorem box36653_9_gram216_run0_eq : (box36653_9_gram215_left.bind (run row36653Orientation.signs 8 0x8261823181608130612031206184605232616431438031606520612065106184605231808250815021506520)) = box36653_9_gram216_run0 := by decide +kernel

private def box36653_9_gram216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram216_run0.bind (run row36653Orientation.signs 8 0x82618231816081306120312061846052326164314380316065206120))).map Grid.toRows)
private def box36653_9_gram216_run8 : Option (Grid 11) := box36653_9_gram216_run8Rows.map Grid.ofRows
private theorem box36653_9_gram216_run8_eq : (box36653_9_gram216_run0.bind (run row36653Orientation.signs 8 0x82618231816081306120312061846052326164314380316065206120)) = box36653_9_gram216_run8 := by decide +kernel

private def box36653_9_gram216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram216_run8.bind (run row36653Orientation.signs 6 0x826182318160813061203120))).map Grid.toRows)
private def box36653_9_gram216_run16 : Option (Grid 11) := box36653_9_gram216_run16Rows.map Grid.ofRows
private theorem box36653_9_gram216_run16_eq : (box36653_9_gram216_run8.bind (run row36653Orientation.signs 6 0x826182318160813061203120)) = box36653_9_gram216_run16 := by decide +kernel

private theorem box36653_9_gram216_run : box36653_9_gram215_left.bind (run row36653Orientation.signs 22 0x8261823181608130612031206184605232616431438031606520612065106184605231808250815021506520) = box36653_9_gram216_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x8261823181608130612031206184605232616431438031606520612065106184605231808250815021506520 box36653_9_gram216_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x82618231816081306120312061846052326164314380316065206120 box36653_9_gram216_run8_eq (box36653_9_gram216_run16_eq))

def box36653_9_gram216 : Tree 11 := .close 22 0x8261823181608130612031206184605232616431438031606520612065106184605231808250815021506520
private theorem box36653_9_gram216_checked : box36653_9_gram216.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram215_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram216_run (by decide +kernel)

private def box36653_9_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram215_right.bind (run row36653Orientation.signs 8 0x5042425140515410428640866052643143808230652061203120651040a6a6856184605232616431312065106184326164a0a6856184a0836052405164a05480438065206120a386a68560524051548031808250815021506520))).map Grid.toRows)
private def box36653_9_gram217_run0 : Option (Grid 11) := box36653_9_gram217_run0Rows.map Grid.ofRows
private theorem box36653_9_gram217_run0_eq : (box36653_9_gram215_right.bind (run row36653Orientation.signs 8 0x5042425140515410428640866052643143808230652061203120651040a6a6856184605232616431312065106184326164a0a6856184a0836052405164a05480438065206120a386a68560524051548031808250815021506520)) = box36653_9_gram217_run0 := by decide +kernel

private def box36653_9_gram217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram217_run0.bind (run row36653Orientation.signs 8 0x5042425140515410428640866052643143808230652061203120651040a6a6856184605232616431312065106184326164a0a6856184a0836052405164a05480438065206120a386a685))).map Grid.toRows)
private def box36653_9_gram217_run8 : Option (Grid 11) := box36653_9_gram217_run8Rows.map Grid.ofRows
private theorem box36653_9_gram217_run8_eq : (box36653_9_gram217_run0.bind (run row36653Orientation.signs 8 0x5042425140515410428640866052643143808230652061203120651040a6a6856184605232616431312065106184326164a0a6856184a0836052405164a05480438065206120a386a685)) = box36653_9_gram217_run8 := by decide +kernel

private def box36653_9_gram217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram217_run8.bind (run row36653Orientation.signs 8 0x5042425140515410428640866052643143808230652061203120651040a6a6856184605232616431312065106184326164a0a6856184a0836052))).map Grid.toRows)
private def box36653_9_gram217_run16 : Option (Grid 11) := box36653_9_gram217_run16Rows.map Grid.ofRows
private theorem box36653_9_gram217_run16_eq : (box36653_9_gram217_run8.bind (run row36653Orientation.signs 8 0x5042425140515410428640866052643143808230652061203120651040a6a6856184605232616431312065106184326164a0a6856184a0836052)) = box36653_9_gram217_run16 := by decide +kernel

private def box36653_9_gram217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram217_run16.bind (run row36653Orientation.signs 8 0x5042425140515410428640866052643143808230652061203120651040a6a68561846052326164313120))).map Grid.toRows)
private def box36653_9_gram217_run24 : Option (Grid 11) := box36653_9_gram217_run24Rows.map Grid.ofRows
private theorem box36653_9_gram217_run24_eq : (box36653_9_gram217_run16.bind (run row36653Orientation.signs 8 0x5042425140515410428640866052643143808230652061203120651040a6a68561846052326164313120)) = box36653_9_gram217_run24 := by decide +kernel

private def box36653_9_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram217_run24.bind (run row36653Orientation.signs 8 0x5042425140515410428640866052643143808230652061203120))).map Grid.toRows)
private def box36653_9_gram217_run32 : Option (Grid 11) := box36653_9_gram217_run32Rows.map Grid.ofRows
private theorem box36653_9_gram217_run32_eq : (box36653_9_gram217_run24.bind (run row36653Orientation.signs 8 0x5042425140515410428640866052643143808230652061203120)) = box36653_9_gram217_run32 := by decide +kernel

private def box36653_9_gram217_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram217_run32.bind (run row36653Orientation.signs 5 0x50424251405154104286))).map Grid.toRows)
private def box36653_9_gram217_run40 : Option (Grid 11) := box36653_9_gram217_run40Rows.map Grid.ofRows
private theorem box36653_9_gram217_run40_eq : (box36653_9_gram217_run32.bind (run row36653Orientation.signs 5 0x50424251405154104286)) = box36653_9_gram217_run40 := by decide +kernel

private theorem box36653_9_gram217_run : box36653_9_gram215_right.bind (run row36653Orientation.signs 45 0x5042425140515410428640866052643143808230652061203120651040a6a6856184605232616431312065106184326164a0a6856184a0836052405164a05480438065206120a386a68560524051548031808250815021506520) = box36653_9_gram217_run40 :=
  run_from_eq row36653Orientation.signs 8 37 0x5042425140515410428640866052643143808230652061203120651040a6a6856184605232616431312065106184326164a0a6856184a0836052405164a05480438065206120a386a68560524051548031808250815021506520 box36653_9_gram217_run0_eq (run_from_eq row36653Orientation.signs 8 29 0x5042425140515410428640866052643143808230652061203120651040a6a6856184605232616431312065106184326164a0a6856184a0836052405164a05480438065206120a386a685 box36653_9_gram217_run8_eq (run_from_eq row36653Orientation.signs 8 21 0x5042425140515410428640866052643143808230652061203120651040a6a6856184605232616431312065106184326164a0a6856184a0836052 box36653_9_gram217_run16_eq (run_from_eq row36653Orientation.signs 8 13 0x5042425140515410428640866052643143808230652061203120651040a6a68561846052326164313120 box36653_9_gram217_run24_eq (run_from_eq row36653Orientation.signs 8 5 0x5042425140515410428640866052643143808230652061203120 box36653_9_gram217_run32_eq (box36653_9_gram217_run40_eq)))))

def box36653_9_gram217 : Tree 11 := .close 45 0x5042425140515410428640866052643143808230652061203120651040a6a6856184605232616431312065106184326164a0a6856184a0836052405164a05480438065206120a386a68560524051548031808250815021506520
private theorem box36653_9_gram217_checked : box36653_9_gram217.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram215_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram217_run (by decide +kernel)

def box36653_9_gram215 : Tree 11 := .split 16 0x64a06120a68565206052652060526520a05260524051548065a8a28540515480 0 5 (160793880264098) box36653_9_gram216 box36653_9_gram217
private theorem box36653_9_gram215_checked : box36653_9_gram215.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram214_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram215_run box36653_9_gram215_left_eq box36653_9_gram215_right_eq box36653_9_gram216_checked box36653_9_gram217_checked

private def box36653_9_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram214_right.bind (run row36653Orientation.signs 5 0xa052a285318082508150))).map Grid.toRows)
private def box36653_9_gram218_run0 : Option (Grid 11) := box36653_9_gram218_run0Rows.map Grid.ofRows
private theorem box36653_9_gram218_run0_eq : (box36653_9_gram214_right.bind (run row36653Orientation.signs 5 0xa052a285318082508150)) = box36653_9_gram218_run0 := by decide +kernel

private theorem box36653_9_gram218_run : box36653_9_gram214_right.bind (run row36653Orientation.signs 5 0xa052a285318082508150) = box36653_9_gram218_run0 :=
  box36653_9_gram218_run0_eq

private def box36653_9_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram218_run0 0 0 0 5 (160793880264098) false).map Grid.toRows)
private def box36653_9_gram218_left : Option (Grid 11) := box36653_9_gram218_leftRows.map Grid.ofRows
private theorem box36653_9_gram218_left_eq : splitChild? row36653Orientation.signs box36653_9_gram218_run0 0 0 0 5 (160793880264098) false = box36653_9_gram218_left := by decide +kernel

private def box36653_9_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram218_run0 0 0 0 5 (160793880264098) true).map Grid.toRows)
private def box36653_9_gram218_right : Option (Grid 11) := box36653_9_gram218_rightRows.map Grid.ofRows
private theorem box36653_9_gram218_right_eq : splitChild? row36653Orientation.signs box36653_9_gram218_run0 0 0 0 5 (160793880264098) true = box36653_9_gram218_right := by decide +kernel

private def box36653_9_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram218_left.bind (run row36653Orientation.signs 8 0x853053a8a365a6856582538082505310))).map Grid.toRows)
private def box36653_9_gram219_run0 : Option (Grid 11) := box36653_9_gram219_run0Rows.map Grid.ofRows
private theorem box36653_9_gram219_run0_eq : (box36653_9_gram218_left.bind (run row36653Orientation.signs 8 0x853053a8a365a6856582538082505310)) = box36653_9_gram219_run0 := by decide +kernel

private theorem box36653_9_gram219_run : box36653_9_gram218_left.bind (run row36653Orientation.signs 8 0x853053a8a365a6856582538082505310) = box36653_9_gram219_run0 :=
  box36653_9_gram219_run0_eq

def box36653_9_gram219 : Tree 11 := .close 8 0x853053a8a365a6856582538082505310
private theorem box36653_9_gram219_checked : box36653_9_gram219.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram218_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram219_run (by decide +kernel)

private def box36653_9_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram218_right.bind (run row36653Orientation.signs 8 0x31626132326131206184326164a06184a083405164a06120a365a0836052a3503210a685a0856582538031808250815021505310))).map Grid.toRows)
private def box36653_9_gram220_run0 : Option (Grid 11) := box36653_9_gram220_run0Rows.map Grid.ofRows
private theorem box36653_9_gram220_run0_eq : (box36653_9_gram218_right.bind (run row36653Orientation.signs 8 0x31626132326131206184326164a06184a083405164a06120a365a0836052a3503210a685a0856582538031808250815021505310)) = box36653_9_gram220_run0 := by decide +kernel

private def box36653_9_gram220_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram220_run0.bind (run row36653Orientation.signs 8 0x31626132326131206184326164a06184a083405164a06120a365a0836052a3503210a685))).map Grid.toRows)
private def box36653_9_gram220_run8 : Option (Grid 11) := box36653_9_gram220_run8Rows.map Grid.ofRows
private theorem box36653_9_gram220_run8_eq : (box36653_9_gram220_run0.bind (run row36653Orientation.signs 8 0x31626132326131206184326164a06184a083405164a06120a365a0836052a3503210a685)) = box36653_9_gram220_run8 := by decide +kernel

private def box36653_9_gram220_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram220_run8.bind (run row36653Orientation.signs 8 0x31626132326131206184326164a06184a0834051))).map Grid.toRows)
private def box36653_9_gram220_run16 : Option (Grid 11) := box36653_9_gram220_run16Rows.map Grid.ofRows
private theorem box36653_9_gram220_run16_eq : (box36653_9_gram220_run8.bind (run row36653Orientation.signs 8 0x31626132326131206184326164a06184a0834051)) = box36653_9_gram220_run16 := by decide +kernel

private def box36653_9_gram220_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram220_run16.bind (run row36653Orientation.signs 2 0x31626132))).map Grid.toRows)
private def box36653_9_gram220_run24 : Option (Grid 11) := box36653_9_gram220_run24Rows.map Grid.ofRows
private theorem box36653_9_gram220_run24_eq : (box36653_9_gram220_run16.bind (run row36653Orientation.signs 2 0x31626132)) = box36653_9_gram220_run24 := by decide +kernel

private theorem box36653_9_gram220_run : box36653_9_gram218_right.bind (run row36653Orientation.signs 26 0x31626132326131206184326164a06184a083405164a06120a365a0836052a3503210a685a0856582538031808250815021505310) = box36653_9_gram220_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x31626132326131206184326164a06184a083405164a06120a365a0836052a3503210a685a0856582538031808250815021505310 box36653_9_gram220_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x31626132326131206184326164a06184a083405164a06120a365a0836052a3503210a685 box36653_9_gram220_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x31626132326131206184326164a06184a0834051 box36653_9_gram220_run16_eq (box36653_9_gram220_run24_eq)))

def box36653_9_gram220 : Tree 11 := .close 26 0x31626132326131206184326164a06184a083405164a06120a365a0836052a3503210a685a0856582538031808250815021505310
private theorem box36653_9_gram220_checked : box36653_9_gram220.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram218_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram220_run (by decide +kernel)

def box36653_9_gram218 : Tree 11 := .split 5 0xa052a285318082508150 0 5 (160793880264098) box36653_9_gram219 box36653_9_gram220
private theorem box36653_9_gram218_checked : box36653_9_gram218.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram214_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram218_run box36653_9_gram218_left_eq box36653_9_gram218_right_eq box36653_9_gram219_checked box36653_9_gram220_checked

def box36653_9_gram214 : Tree 11 := .split 1 0xa083 5 8 (-123071375937893) box36653_9_gram215 box36653_9_gram218
private theorem box36653_9_gram214_checked : box36653_9_gram214.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram213_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram214_run box36653_9_gram214_left_eq box36653_9_gram214_right_eq box36653_9_gram215_checked box36653_9_gram218_checked

private theorem box36653_9_gram221_run : box36653_9_gram213_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram213_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram213_right

private def box36653_9_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram213_right 0 0 5 8 (-123071375937893) false).map Grid.toRows)
private def box36653_9_gram221_left : Option (Grid 11) := box36653_9_gram221_leftRows.map Grid.ofRows
private theorem box36653_9_gram221_left_eq : splitChild? row36653Orientation.signs box36653_9_gram213_right 0 0 5 8 (-123071375937893) false = box36653_9_gram221_left := by decide +kernel

private def box36653_9_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram213_right 0 0 5 8 (-123071375937893) true).map Grid.toRows)
private def box36653_9_gram221_right : Option (Grid 11) := box36653_9_gram221_rightRows.map Grid.ofRows
private theorem box36653_9_gram221_right_eq : splitChild? row36653Orientation.signs box36653_9_gram213_right 0 0 5 8 (-123071375937893) true = box36653_9_gram221_right := by decide +kernel

private def box36653_9_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram221_left.bind (run row36653Orientation.signs 8 0xa36464a0a685a0836520a36460526520a685605243806520a05260524051548065a8a28540854051))).map Grid.toRows)
private def box36653_9_gram222_run0 : Option (Grid 11) := box36653_9_gram222_run0Rows.map Grid.ofRows
private theorem box36653_9_gram222_run0_eq : (box36653_9_gram221_left.bind (run row36653Orientation.signs 8 0xa36464a0a685a0836520a36460526520a685605243806520a05260524051548065a8a28540854051)) = box36653_9_gram222_run0 := by decide +kernel

private def box36653_9_gram222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram222_run0.bind (run row36653Orientation.signs 8 0xa36464a0a685a0836520a36460526520a685605243806520))).map Grid.toRows)
private def box36653_9_gram222_run8 : Option (Grid 11) := box36653_9_gram222_run8Rows.map Grid.ofRows
private theorem box36653_9_gram222_run8_eq : (box36653_9_gram222_run0.bind (run row36653Orientation.signs 8 0xa36464a0a685a0836520a36460526520a685605243806520)) = box36653_9_gram222_run8 := by decide +kernel

private def box36653_9_gram222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram222_run8.bind (run row36653Orientation.signs 4 0xa36464a0a685a083))).map Grid.toRows)
private def box36653_9_gram222_run16 : Option (Grid 11) := box36653_9_gram222_run16Rows.map Grid.ofRows
private theorem box36653_9_gram222_run16_eq : (box36653_9_gram222_run8.bind (run row36653Orientation.signs 4 0xa36464a0a685a083)) = box36653_9_gram222_run16 := by decide +kernel

private theorem box36653_9_gram222_run : box36653_9_gram221_left.bind (run row36653Orientation.signs 20 0xa36464a0a685a0836520a36460526520a685605243806520a05260524051548065a8a28540854051) = box36653_9_gram222_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0xa36464a0a685a0836520a36460526520a685605243806520a05260524051548065a8a28540854051 box36653_9_gram222_run0_eq (run_from_eq row36653Orientation.signs 8 4 0xa36464a0a685a0836520a36460526520a685605243806520 box36653_9_gram222_run8_eq (box36653_9_gram222_run16_eq))

private def box36653_9_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram222_run16 0 0 0 5 (160793880264098) false).map Grid.toRows)
private def box36653_9_gram222_left : Option (Grid 11) := box36653_9_gram222_leftRows.map Grid.ofRows
private theorem box36653_9_gram222_left_eq : splitChild? row36653Orientation.signs box36653_9_gram222_run16 0 0 0 5 (160793880264098) false = box36653_9_gram222_left := by decide +kernel

private def box36653_9_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram222_run16 0 0 0 5 (160793880264098) true).map Grid.toRows)
private def box36653_9_gram222_right : Option (Grid 11) := box36653_9_gram222_rightRows.map Grid.ofRows
private theorem box36653_9_gram222_right_eq : splitChild? row36653Orientation.signs box36653_9_gram222_run16 0 0 0 5 (160793880264098) true = box36653_9_gram222_right := by decide +kernel

private def box36653_9_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram222_left.bind (run row36653Orientation.signs 8 0x608440a26052a051405165315431a250315065205320a12061203120421053a840a64286a054a08364a05480a36032608250a34082103210a685a28540856184a154a054a083a05260524051548031808250815021506520))).map Grid.toRows)
private def box36653_9_gram223_run0 : Option (Grid 11) := box36653_9_gram223_run0Rows.map Grid.ofRows
private theorem box36653_9_gram223_run0_eq : (box36653_9_gram222_left.bind (run row36653Orientation.signs 8 0x608440a26052a051405165315431a250315065205320a12061203120421053a840a64286a054a08364a05480a36032608250a34082103210a685a28540856184a154a054a083a05260524051548031808250815021506520)) = box36653_9_gram223_run0 := by decide +kernel

private def box36653_9_gram223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram223_run0.bind (run row36653Orientation.signs 8 0x608440a26052a051405165315431a250315065205320a12061203120421053a840a64286a054a08364a05480a36032608250a34082103210a685a28540856184a154a054a083a052))).map Grid.toRows)
private def box36653_9_gram223_run8 : Option (Grid 11) := box36653_9_gram223_run8Rows.map Grid.ofRows
private theorem box36653_9_gram223_run8_eq : (box36653_9_gram223_run0.bind (run row36653Orientation.signs 8 0x608440a26052a051405165315431a250315065205320a12061203120421053a840a64286a054a08364a05480a36032608250a34082103210a685a28540856184a154a054a083a052)) = box36653_9_gram223_run8 := by decide +kernel

private def box36653_9_gram223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram223_run8.bind (run row36653Orientation.signs 8 0x608440a26052a051405165315431a250315065205320a12061203120421053a840a64286a054a08364a05480a36032608250a34082103210))).map Grid.toRows)
private def box36653_9_gram223_run16 : Option (Grid 11) := box36653_9_gram223_run16Rows.map Grid.ofRows
private theorem box36653_9_gram223_run16_eq : (box36653_9_gram223_run8.bind (run row36653Orientation.signs 8 0x608440a26052a051405165315431a250315065205320a12061203120421053a840a64286a054a08364a05480a36032608250a34082103210)) = box36653_9_gram223_run16 := by decide +kernel

private def box36653_9_gram223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram223_run16.bind (run row36653Orientation.signs 8 0x608440a26052a051405165315431a250315065205320a12061203120421053a840a64286a054a083))).map Grid.toRows)
private def box36653_9_gram223_run24 : Option (Grid 11) := box36653_9_gram223_run24Rows.map Grid.ofRows
private theorem box36653_9_gram223_run24_eq : (box36653_9_gram223_run16.bind (run row36653Orientation.signs 8 0x608440a26052a051405165315431a250315065205320a12061203120421053a840a64286a054a083)) = box36653_9_gram223_run24 := by decide +kernel

private def box36653_9_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram223_run24.bind (run row36653Orientation.signs 8 0x608440a26052a051405165315431a250315065205320a120))).map Grid.toRows)
private def box36653_9_gram223_run32 : Option (Grid 11) := box36653_9_gram223_run32Rows.map Grid.ofRows
private theorem box36653_9_gram223_run32_eq : (box36653_9_gram223_run24.bind (run row36653Orientation.signs 8 0x608440a26052a051405165315431a250315065205320a120)) = box36653_9_gram223_run32 := by decide +kernel

private def box36653_9_gram223_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram223_run32.bind (run row36653Orientation.signs 4 0x608440a26052a051))).map Grid.toRows)
private def box36653_9_gram223_run40 : Option (Grid 11) := box36653_9_gram223_run40Rows.map Grid.ofRows
private theorem box36653_9_gram223_run40_eq : (box36653_9_gram223_run32.bind (run row36653Orientation.signs 4 0x608440a26052a051)) = box36653_9_gram223_run40 := by decide +kernel

private theorem box36653_9_gram223_run : box36653_9_gram222_left.bind (run row36653Orientation.signs 44 0x608440a26052a051405165315431a250315065205320a12061203120421053a840a64286a054a08364a05480a36032608250a34082103210a685a28540856184a154a054a083a05260524051548031808250815021506520) = box36653_9_gram223_run40 :=
  run_from_eq row36653Orientation.signs 8 36 0x608440a26052a051405165315431a250315065205320a12061203120421053a840a64286a054a08364a05480a36032608250a34082103210a685a28540856184a154a054a083a05260524051548031808250815021506520 box36653_9_gram223_run0_eq (run_from_eq row36653Orientation.signs 8 28 0x608440a26052a051405165315431a250315065205320a12061203120421053a840a64286a054a08364a05480a36032608250a34082103210a685a28540856184a154a054a083a052 box36653_9_gram223_run8_eq (run_from_eq row36653Orientation.signs 8 20 0x608440a26052a051405165315431a250315065205320a12061203120421053a840a64286a054a08364a05480a36032608250a34082103210 box36653_9_gram223_run16_eq (run_from_eq row36653Orientation.signs 8 12 0x608440a26052a051405165315431a250315065205320a12061203120421053a840a64286a054a083 box36653_9_gram223_run24_eq (run_from_eq row36653Orientation.signs 8 4 0x608440a26052a051405165315431a250315065205320a120 box36653_9_gram223_run32_eq (box36653_9_gram223_run40_eq)))))

def box36653_9_gram223 : Tree 11 := .close 44 0x608440a26052a051405165315431a250315065205320a12061203120421053a840a64286a054a08364a05480a36032608250a34082103210a685a28540856184a154a054a083a05260524051548031808250815021506520
private theorem box36653_9_gram223_checked : box36653_9_gram223.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram222_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram223_run (by decide +kernel)

private def box36653_9_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram222_right.bind (run row36653Orientation.signs 8 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a68560a4a054a083a6436052405164a054804380a3603260652065a8a685a285a054a64360524051548043806520821040856184a083605240515480815021506520))).map Grid.toRows)
private def box36653_9_gram224_run0 : Option (Grid 11) := box36653_9_gram224_run0Rows.map Grid.ofRows
private theorem box36653_9_gram224_run0_eq : (box36653_9_gram222_right.bind (run row36653Orientation.signs 8 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a68560a4a054a083a6436052405164a054804380a3603260652065a8a685a285a054a64360524051548043806520821040856184a083605240515480815021506520)) = box36653_9_gram224_run0 := by decide +kernel

private def box36653_9_gram224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram224_run0.bind (run row36653Orientation.signs 8 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a68560a4a054a083a6436052405164a054804380a3603260652065a8a685a285a054a6436052405154804380652082104085))).map Grid.toRows)
private def box36653_9_gram224_run8 : Option (Grid 11) := box36653_9_gram224_run8Rows.map Grid.ofRows
private theorem box36653_9_gram224_run8_eq : (box36653_9_gram224_run0.bind (run row36653Orientation.signs 8 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a68560a4a054a083a6436052405164a054804380a3603260652065a8a685a285a054a6436052405154804380652082104085)) = box36653_9_gram224_run8 := by decide +kernel

private def box36653_9_gram224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram224_run8.bind (run row36653Orientation.signs 8 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a68560a4a054a083a6436052405164a054804380a3603260652065a8a685a285a054))).map Grid.toRows)
private def box36653_9_gram224_run16 : Option (Grid 11) := box36653_9_gram224_run16Rows.map Grid.ofRows
private theorem box36653_9_gram224_run16_eq : (box36653_9_gram224_run8.bind (run row36653Orientation.signs 8 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a68560a4a054a083a6436052405164a054804380a3603260652065a8a685a285a054)) = box36653_9_gram224_run16 := by decide +kernel

private def box36653_9_gram224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram224_run16.bind (run row36653Orientation.signs 8 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a68560a4a054a083a6436052405164a05480))).map Grid.toRows)
private def box36653_9_gram224_run24 : Option (Grid 11) := box36653_9_gram224_run24Rows.map Grid.ofRows
private theorem box36653_9_gram224_run24_eq : (box36653_9_gram224_run16.bind (run row36653Orientation.signs 8 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a68560a4a054a083a6436052405164a05480)) = box36653_9_gram224_run24 := by decide +kernel

private def box36653_9_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram224_run24.bind (run row36653Orientation.signs 8 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a685))).map Grid.toRows)
private def box36653_9_gram224_run32 : Option (Grid 11) := box36653_9_gram224_run32Rows.map Grid.ofRows
private theorem box36653_9_gram224_run32_eq : (box36653_9_gram224_run24.bind (run row36653Orientation.signs 8 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a685)) = box36653_9_gram224_run32 := by decide +kernel

private def box36653_9_gram224_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram224_run32.bind (run row36653Orientation.signs 8 0x60434362605265424251325140516341504165316480438031805360326081406520))).map Grid.toRows)
private def box36653_9_gram224_run40 : Option (Grid 11) := box36653_9_gram224_run40Rows.map Grid.ofRows
private theorem box36653_9_gram224_run40_eq : (box36653_9_gram224_run32.bind (run row36653Orientation.signs 8 0x60434362605265424251325140516341504165316480438031805360326081406520)) = box36653_9_gram224_run40 := by decide +kernel

private def box36653_9_gram224_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram224_run40.bind (run row36653Orientation.signs 8 0x604343626052654242513251405163415041))).map Grid.toRows)
private def box36653_9_gram224_run48 : Option (Grid 11) := box36653_9_gram224_run48Rows.map Grid.ofRows
private theorem box36653_9_gram224_run48_eq : (box36653_9_gram224_run40.bind (run row36653Orientation.signs 8 0x604343626052654242513251405163415041)) = box36653_9_gram224_run48 := by decide +kernel

private def box36653_9_gram224_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram224_run48.bind (run row36653Orientation.signs 1 0x6043))).map Grid.toRows)
private def box36653_9_gram224_run56 : Option (Grid 11) := box36653_9_gram224_run56Rows.map Grid.ofRows
private theorem box36653_9_gram224_run56_eq : (box36653_9_gram224_run48.bind (run row36653Orientation.signs 1 0x6043)) = box36653_9_gram224_run56 := by decide +kernel

private theorem box36653_9_gram224_run : box36653_9_gram222_right.bind (run row36653Orientation.signs 57 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a68560a4a054a083a6436052405164a054804380a3603260652065a8a685a285a054a64360524051548043806520821040856184a083605240515480815021506520) = box36653_9_gram224_run56 :=
  run_from_eq row36653Orientation.signs 8 49 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a68560a4a054a083a6436052405164a054804380a3603260652065a8a685a285a054a64360524051548043806520821040856184a083605240515480815021506520 box36653_9_gram224_run0_eq (run_from_eq row36653Orientation.signs 8 41 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a68560a4a054a083a6436052405164a054804380a3603260652065a8a685a285a054a6436052405154804380652082104085 box36653_9_gram224_run8_eq (run_from_eq row36653Orientation.signs 8 33 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a68560a4a054a083a6436052405164a054804380a3603260652065a8a685a285a054 box36653_9_gram224_run16_eq (run_from_eq row36653Orientation.signs 8 25 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a68560a4a054a083a6436052405164a05480 box36653_9_gram224_run24_eq (run_from_eq row36653Orientation.signs 8 17 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a685 box36653_9_gram224_run32_eq (run_from_eq row36653Orientation.signs 8 9 0x60434362605265424251325140516341504165316480438031805360326081406520 box36653_9_gram224_run40_eq (run_from_eq row36653Orientation.signs 8 1 0x604343626052654242513251405163415041 box36653_9_gram224_run48_eq (box36653_9_gram224_run56_eq)))))))

def box36653_9_gram224 : Tree 11 := .close 57 0x6043436260526542425132514051634150416531648043803180536032608140652061203120541053a842a642864086a68560a4a054a083a6436052405164a054804380a3603260652065a8a685a285a054a64360524051548043806520821040856184a083605240515480815021506520
private theorem box36653_9_gram224_checked : box36653_9_gram224.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram222_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram224_run (by decide +kernel)

def box36653_9_gram222 : Tree 11 := .split 20 0xa36464a0a685a0836520a36460526520a685605243806520a05260524051548065a8a28540854051 0 5 (160793880264098) box36653_9_gram223 box36653_9_gram224
private theorem box36653_9_gram222_checked : box36653_9_gram222.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram221_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram222_run box36653_9_gram222_left_eq box36653_9_gram222_right_eq box36653_9_gram223_checked box36653_9_gram224_checked

private theorem box36653_9_gram225_run : box36653_9_gram221_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram221_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram221_right

private def box36653_9_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram221_right 0 0 0 5 (160793880264098) false).map Grid.toRows)
private def box36653_9_gram225_left : Option (Grid 11) := box36653_9_gram225_leftRows.map Grid.ofRows
private theorem box36653_9_gram225_left_eq : splitChild? row36653Orientation.signs box36653_9_gram221_right 0 0 0 5 (160793880264098) false = box36653_9_gram225_left := by decide +kernel

private def box36653_9_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram221_right 0 0 0 5 (160793880264098) true).map Grid.toRows)
private def box36653_9_gram225_right : Option (Grid 11) := box36653_9_gram225_rightRows.map Grid.ofRows
private theorem box36653_9_gram225_right_eq : splitChild? row36653Orientation.signs box36653_9_gram221_right 0 0 0 5 (160793880264098) true = box36653_9_gram225_right := by decide +kernel

private def box36653_9_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram225_left.bind (run row36653Orientation.signs 8 0x6120618464836032405154804380531032104051318081502150))).map Grid.toRows)
private def box36653_9_gram226_run0 : Option (Grid 11) := box36653_9_gram226_run0Rows.map Grid.ofRows
private theorem box36653_9_gram226_run0_eq : (box36653_9_gram225_left.bind (run row36653Orientation.signs 8 0x6120618464836032405154804380531032104051318081502150)) = box36653_9_gram226_run0 := by decide +kernel

private def box36653_9_gram226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram226_run0.bind (run row36653Orientation.signs 5 0x61206184648360324051))).map Grid.toRows)
private def box36653_9_gram226_run8 : Option (Grid 11) := box36653_9_gram226_run8Rows.map Grid.ofRows
private theorem box36653_9_gram226_run8_eq : (box36653_9_gram226_run0.bind (run row36653Orientation.signs 5 0x61206184648360324051)) = box36653_9_gram226_run8 := by decide +kernel

private theorem box36653_9_gram226_run : box36653_9_gram225_left.bind (run row36653Orientation.signs 13 0x6120618464836032405154804380531032104051318081502150) = box36653_9_gram226_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x6120618464836032405154804380531032104051318081502150 box36653_9_gram226_run0_eq (box36653_9_gram226_run8_eq)

private def box36653_9_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram226_run8 0 0 0 8 (85348871611685) false).map Grid.toRows)
private def box36653_9_gram226_left : Option (Grid 11) := box36653_9_gram226_leftRows.map Grid.ofRows
private theorem box36653_9_gram226_left_eq : splitChild? row36653Orientation.signs box36653_9_gram226_run8 0 0 0 8 (85348871611685) false = box36653_9_gram226_left := by decide +kernel

private def box36653_9_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram226_run8 0 0 0 8 (85348871611685) true).map Grid.toRows)
private def box36653_9_gram226_right : Option (Grid 11) := box36653_9_gram226_rightRows.map Grid.ofRows
private theorem box36653_9_gram226_right_eq : splitChild? row36653Orientation.signs box36653_9_gram226_run8 0 0 0 8 (85348871611685) true = box36653_9_gram226_right := by decide +kernel

private def box36653_9_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram226_left.bind (run row36653Orientation.signs 8 0x31626132321061846431438031808150))).map Grid.toRows)
private def box36653_9_gram227_run0 : Option (Grid 11) := box36653_9_gram227_run0Rows.map Grid.ofRows
private theorem box36653_9_gram227_run0_eq : (box36653_9_gram226_left.bind (run row36653Orientation.signs 8 0x31626132321061846431438031808150)) = box36653_9_gram227_run0 := by decide +kernel

private theorem box36653_9_gram227_run : box36653_9_gram226_left.bind (run row36653Orientation.signs 8 0x31626132321061846431438031808150) = box36653_9_gram227_run0 :=
  box36653_9_gram227_run0_eq

def box36653_9_gram227 : Tree 11 := .close 8 0x31626132321061846431438031808150
private theorem box36653_9_gram227_checked : box36653_9_gram227.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram226_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram227_run (by decide +kernel)

private def box36653_9_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram226_right.bind (run row36653Orientation.signs 8 0x81646453615381436582816231626152824165315431423143214380321053a84286a384618465824081643153804380318082508150))).map Grid.toRows)
private def box36653_9_gram228_run0 : Option (Grid 11) := box36653_9_gram228_run0Rows.map Grid.ofRows
private theorem box36653_9_gram228_run0_eq : (box36653_9_gram226_right.bind (run row36653Orientation.signs 8 0x81646453615381436582816231626152824165315431423143214380321053a84286a384618465824081643153804380318082508150)) = box36653_9_gram228_run0 := by decide +kernel

private def box36653_9_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram228_run0.bind (run row36653Orientation.signs 8 0x81646453615381436582816231626152824165315431423143214380321053a84286a3846184))).map Grid.toRows)
private def box36653_9_gram228_run8 : Option (Grid 11) := box36653_9_gram228_run8Rows.map Grid.ofRows
private theorem box36653_9_gram228_run8_eq : (box36653_9_gram228_run0.bind (run row36653Orientation.signs 8 0x81646453615381436582816231626152824165315431423143214380321053a84286a3846184)) = box36653_9_gram228_run8 := by decide +kernel

private def box36653_9_gram228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram228_run8.bind (run row36653Orientation.signs 8 0x81646453615381436582816231626152824165315431))).map Grid.toRows)
private def box36653_9_gram228_run16 : Option (Grid 11) := box36653_9_gram228_run16Rows.map Grid.ofRows
private theorem box36653_9_gram228_run16_eq : (box36653_9_gram228_run8.bind (run row36653Orientation.signs 8 0x81646453615381436582816231626152824165315431)) = box36653_9_gram228_run16 := by decide +kernel

private def box36653_9_gram228_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram228_run16.bind (run row36653Orientation.signs 3 0x816464536153))).map Grid.toRows)
private def box36653_9_gram228_run24 : Option (Grid 11) := box36653_9_gram228_run24Rows.map Grid.ofRows
private theorem box36653_9_gram228_run24_eq : (box36653_9_gram228_run16.bind (run row36653Orientation.signs 3 0x816464536153)) = box36653_9_gram228_run24 := by decide +kernel

private theorem box36653_9_gram228_run : box36653_9_gram226_right.bind (run row36653Orientation.signs 27 0x81646453615381436582816231626152824165315431423143214380321053a84286a384618465824081643153804380318082508150) = box36653_9_gram228_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x81646453615381436582816231626152824165315431423143214380321053a84286a384618465824081643153804380318082508150 box36653_9_gram228_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x81646453615381436582816231626152824165315431423143214380321053a84286a3846184 box36653_9_gram228_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x81646453615381436582816231626152824165315431 box36653_9_gram228_run16_eq (box36653_9_gram228_run24_eq)))

def box36653_9_gram228 : Tree 11 := .close 27 0x81646453615381436582816231626152824165315431423143214380321053a84286a384618465824081643153804380318082508150
private theorem box36653_9_gram228_checked : box36653_9_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram226_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram228_run (by decide +kernel)

def box36653_9_gram226 : Tree 11 := .split 13 0x6120618464836032405154804380531032104051318081502150 0 8 (85348871611685) box36653_9_gram227 box36653_9_gram228
private theorem box36653_9_gram226_checked : box36653_9_gram226.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram225_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram226_run box36653_9_gram226_left_eq box36653_9_gram226_right_eq box36653_9_gram227_checked box36653_9_gram228_checked

private def box36653_9_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram225_right.bind (run row36653Orientation.signs 8 0x612061846483603243805310321040515480318081502150))).map Grid.toRows)
private def box36653_9_gram229_run0 : Option (Grid 11) := box36653_9_gram229_run0Rows.map Grid.ofRows
private theorem box36653_9_gram229_run0_eq : (box36653_9_gram225_right.bind (run row36653Orientation.signs 8 0x612061846483603243805310321040515480318081502150)) = box36653_9_gram229_run0 := by decide +kernel

private def box36653_9_gram229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram229_run0.bind (run row36653Orientation.signs 4 0x6120618464836032))).map Grid.toRows)
private def box36653_9_gram229_run8 : Option (Grid 11) := box36653_9_gram229_run8Rows.map Grid.ofRows
private theorem box36653_9_gram229_run8_eq : (box36653_9_gram229_run0.bind (run row36653Orientation.signs 4 0x6120618464836032)) = box36653_9_gram229_run8 := by decide +kernel

private theorem box36653_9_gram229_run : box36653_9_gram225_right.bind (run row36653Orientation.signs 12 0x612061846483603243805310321040515480318081502150) = box36653_9_gram229_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x612061846483603243805310321040515480318081502150 box36653_9_gram229_run0_eq (box36653_9_gram229_run8_eq)

private def box36653_9_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram229_run8 0 0 0 8 (85348871611685) false).map Grid.toRows)
private def box36653_9_gram229_left : Option (Grid 11) := box36653_9_gram229_leftRows.map Grid.ofRows
private theorem box36653_9_gram229_left_eq : splitChild? row36653Orientation.signs box36653_9_gram229_run8 0 0 0 8 (85348871611685) false = box36653_9_gram229_left := by decide +kernel

private def box36653_9_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram229_run8 0 0 0 8 (85348871611685) true).map Grid.toRows)
private def box36653_9_gram229_right : Option (Grid 11) := box36653_9_gram229_rightRows.map Grid.ofRows
private theorem box36653_9_gram229_right_eq : splitChild? row36653Orientation.signs box36653_9_gram229_run8 0 0 0 8 (85348871611685) true = box36653_9_gram229_right := by decide +kernel

private def box36653_9_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram229_left.bind (run row36653Orientation.signs 8 0x814381623162613232614321428661846431438032106184645365824081548053804380318082508150))).map Grid.toRows)
private def box36653_9_gram230_run0 : Option (Grid 11) := box36653_9_gram230_run0Rows.map Grid.ofRows
private theorem box36653_9_gram230_run0_eq : (box36653_9_gram229_left.bind (run row36653Orientation.signs 8 0x814381623162613232614321428661846431438032106184645365824081548053804380318082508150)) = box36653_9_gram230_run0 := by decide +kernel

private def box36653_9_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram230_run0.bind (run row36653Orientation.signs 8 0x8143816231626132326143214286618464314380321061846453))).map Grid.toRows)
private def box36653_9_gram230_run8 : Option (Grid 11) := box36653_9_gram230_run8Rows.map Grid.ofRows
private theorem box36653_9_gram230_run8_eq : (box36653_9_gram230_run0.bind (run row36653Orientation.signs 8 0x8143816231626132326143214286618464314380321061846453)) = box36653_9_gram230_run8 := by decide +kernel

private def box36653_9_gram230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram230_run8.bind (run row36653Orientation.signs 5 0x81438162316261323261))).map Grid.toRows)
private def box36653_9_gram230_run16 : Option (Grid 11) := box36653_9_gram230_run16Rows.map Grid.ofRows
private theorem box36653_9_gram230_run16_eq : (box36653_9_gram230_run8.bind (run row36653Orientation.signs 5 0x81438162316261323261)) = box36653_9_gram230_run16 := by decide +kernel

private theorem box36653_9_gram230_run : box36653_9_gram229_left.bind (run row36653Orientation.signs 21 0x814381623162613232614321428661846431438032106184645365824081548053804380318082508150) = box36653_9_gram230_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x814381623162613232614321428661846431438032106184645365824081548053804380318082508150 box36653_9_gram230_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x8143816231626132326143214286618464314380321061846453 box36653_9_gram230_run8_eq (box36653_9_gram230_run16_eq))

def box36653_9_gram230 : Tree 11 := .close 21 0x814381623162613232614321428661846431438032106184645365824081548053804380318082508150
private theorem box36653_9_gram230_checked : box36653_9_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram229_left = true :=
  Tree.checkToFrom_close_eq box36653_9_gram230_run (by decide +kernel)

private def box36653_9_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram229_right.bind (run row36653Orientation.signs 8 0x40866084406360524051653164315431432153a84286a3846184658264314380318082508150))).map Grid.toRows)
private def box36653_9_gram231_run0 : Option (Grid 11) := box36653_9_gram231_run0Rows.map Grid.ofRows
private theorem box36653_9_gram231_run0_eq : (box36653_9_gram229_right.bind (run row36653Orientation.signs 8 0x40866084406360524051653164315431432153a84286a3846184658264314380318082508150)) = box36653_9_gram231_run0 := by decide +kernel

private def box36653_9_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram231_run0.bind (run row36653Orientation.signs 8 0x40866084406360524051653164315431432153a84286))).map Grid.toRows)
private def box36653_9_gram231_run8 : Option (Grid 11) := box36653_9_gram231_run8Rows.map Grid.ofRows
private theorem box36653_9_gram231_run8_eq : (box36653_9_gram231_run0.bind (run row36653Orientation.signs 8 0x40866084406360524051653164315431432153a84286)) = box36653_9_gram231_run8 := by decide +kernel

private def box36653_9_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram231_run8.bind (run row36653Orientation.signs 3 0x408660844063))).map Grid.toRows)
private def box36653_9_gram231_run16 : Option (Grid 11) := box36653_9_gram231_run16Rows.map Grid.ofRows
private theorem box36653_9_gram231_run16_eq : (box36653_9_gram231_run8.bind (run row36653Orientation.signs 3 0x408660844063)) = box36653_9_gram231_run16 := by decide +kernel

private theorem box36653_9_gram231_run : box36653_9_gram229_right.bind (run row36653Orientation.signs 19 0x40866084406360524051653164315431432153a84286a3846184658264314380318082508150) = box36653_9_gram231_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x40866084406360524051653164315431432153a84286a3846184658264314380318082508150 box36653_9_gram231_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40866084406360524051653164315431432153a84286 box36653_9_gram231_run8_eq (box36653_9_gram231_run16_eq))

def box36653_9_gram231 : Tree 11 := .close 19 0x40866084406360524051653164315431432153a84286a3846184658264314380318082508150
private theorem box36653_9_gram231_checked : box36653_9_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram229_right = true :=
  Tree.checkToFrom_close_eq box36653_9_gram231_run (by decide +kernel)

def box36653_9_gram229 : Tree 11 := .split 12 0x612061846483603243805310321040515480318081502150 0 8 (85348871611685) box36653_9_gram230 box36653_9_gram231
private theorem box36653_9_gram229_checked : box36653_9_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram225_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram229_run box36653_9_gram229_left_eq box36653_9_gram229_right_eq box36653_9_gram230_checked box36653_9_gram231_checked

def box36653_9_gram225 : Tree 11 := .split 0 0x0 0 5 (160793880264098) box36653_9_gram226 box36653_9_gram229
private theorem box36653_9_gram225_checked : box36653_9_gram225.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram221_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram225_run box36653_9_gram225_left_eq box36653_9_gram225_right_eq box36653_9_gram226_checked box36653_9_gram229_checked

def box36653_9_gram221 : Tree 11 := .split 0 0x0 5 8 (-123071375937893) box36653_9_gram222 box36653_9_gram225
private theorem box36653_9_gram221_checked : box36653_9_gram221.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram213_right = true :=
  Tree.checkToFrom_split_eq box36653_9_gram221_run box36653_9_gram221_left_eq box36653_9_gram221_right_eq box36653_9_gram222_checked box36653_9_gram225_checked

def box36653_9_gram213 : Tree 11 := .split 2 0x42102150 0 8 (72774703502950) box36653_9_gram214 box36653_9_gram221
theorem box36653_9_gram213_checked : box36653_9_gram213.checkToFrom row36653Orientation.signs (fun _ => false) box36653_9_gram212_left = true :=
  Tree.checkToFrom_split_eq box36653_9_gram213_run box36653_9_gram213_left_eq box36653_9_gram213_right_eq box36653_9_gram214_checked box36653_9_gram221_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
