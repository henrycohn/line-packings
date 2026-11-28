module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.Bounds

/-! # Gram checks for row 27773 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram62_right.bind (run row27773Orientation.signs 2 0x63203210))).map Grid.toRows)
private def box27773_13_gram78_run0 : Option (Grid 12) := box27773_13_gram78_run0Rows.map Grid.ofRows
private theorem box27773_13_gram78_run0_eq : (box27773_13_gram62_right.bind (run row27773Orientation.signs 2 0x63203210)) = box27773_13_gram78_run0 := by decide +kernel

private theorem box27773_13_gram78_run : box27773_13_gram62_right.bind (run row27773Orientation.signs 2 0x63203210) = box27773_13_gram78_run0 :=
  box27773_13_gram78_run0_eq

private def box27773_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram78_run0 0 0 0 5 (142481401950508) false).map Grid.toRows)
private def box27773_13_gram78_left : Option (Grid 12) := box27773_13_gram78_leftRows.map Grid.ofRows
private theorem box27773_13_gram78_left_eq : splitChild? row27773Orientation.signs box27773_13_gram78_run0 0 0 0 5 (142481401950508) false = box27773_13_gram78_left := by decide +kernel

private def box27773_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram78_run0 0 0 0 5 (142481401950508) true).map Grid.toRows)
private def box27773_13_gram78_right : Option (Grid 12) := box27773_13_gram78_rightRows.map Grid.ofRows
private theorem box27773_13_gram78_right_eq : splitChild? row27773Orientation.signs box27773_13_gram78_run0 0 0 0 5 (142481401950508) true = box27773_13_gram78_right := by decide +kernel

private def box27773_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram78_left.bind (run row27773Orientation.signs 4 0xa295923191505210))).map Grid.toRows)
private def box27773_13_gram79_run0 : Option (Grid 12) := box27773_13_gram79_run0Rows.map Grid.ofRows
private theorem box27773_13_gram79_run0_eq : (box27773_13_gram78_left.bind (run row27773Orientation.signs 4 0xa295923191505210)) = box27773_13_gram79_run0 := by decide +kernel

private theorem box27773_13_gram79_run : box27773_13_gram78_left.bind (run row27773Orientation.signs 4 0xa295923191505210) = box27773_13_gram79_run0 :=
  box27773_13_gram79_run0_eq

private def box27773_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram79_run0 0 0 1 2 (75629228445363) false).map Grid.toRows)
private def box27773_13_gram79_left : Option (Grid 12) := box27773_13_gram79_leftRows.map Grid.ofRows
private theorem box27773_13_gram79_left_eq : splitChild? row27773Orientation.signs box27773_13_gram79_run0 0 0 1 2 (75629228445363) false = box27773_13_gram79_left := by decide +kernel

private def box27773_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram79_run0 0 0 1 2 (75629228445363) true).map Grid.toRows)
private def box27773_13_gram79_right : Option (Grid 12) := box27773_13_gram79_rightRows.map Grid.ofRows
private theorem box27773_13_gram79_right_eq : splitChild? row27773Orientation.signs box27773_13_gram79_run0 0 0 1 2 (75629228445363) true = box27773_13_gram79_right := by decide +kernel

private def box27773_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram79_left.bind (run row27773Orientation.signs 2 0xa2818271))).map Grid.toRows)
private def box27773_13_gram80_run0 : Option (Grid 12) := box27773_13_gram80_run0Rows.map Grid.ofRows
private theorem box27773_13_gram80_run0_eq : (box27773_13_gram79_left.bind (run row27773Orientation.signs 2 0xa2818271)) = box27773_13_gram80_run0 := by decide +kernel

private theorem box27773_13_gram80_run : box27773_13_gram79_left.bind (run row27773Orientation.signs 2 0xa2818271) = box27773_13_gram80_run0 :=
  box27773_13_gram80_run0_eq

private def box27773_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram80_run0 0 0 0 5 (131401637969664) false).map Grid.toRows)
private def box27773_13_gram80_left : Option (Grid 12) := box27773_13_gram80_leftRows.map Grid.ofRows
private theorem box27773_13_gram80_left_eq : splitChild? row27773Orientation.signs box27773_13_gram80_run0 0 0 0 5 (131401637969664) false = box27773_13_gram80_left := by decide +kernel

private def box27773_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram80_run0 0 0 0 5 (131401637969664) true).map Grid.toRows)
private def box27773_13_gram80_right : Option (Grid 12) := box27773_13_gram80_rightRows.map Grid.ofRows
private theorem box27773_13_gram80_right_eq : splitChild? row27773Orientation.signs box27773_13_gram80_run0 0 0 0 5 (131401637969664) true = box27773_13_gram80_right := by decide +kernel

private def box27773_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram80_left.bind (run row27773Orientation.signs 11 0x954090539540905343509540a2656152405153105210))).map Grid.toRows)
private def box27773_13_gram81_run0 : Option (Grid 12) := box27773_13_gram81_run0Rows.map Grid.ofRows
private theorem box27773_13_gram81_run0_eq : (box27773_13_gram80_left.bind (run row27773Orientation.signs 11 0x954090539540905343509540a2656152405153105210)) = box27773_13_gram81_run0 := by decide +kernel

private theorem box27773_13_gram81_run : box27773_13_gram80_left.bind (run row27773Orientation.signs 11 0x954090539540905343509540a2656152405153105210) = box27773_13_gram81_run0 :=
  box27773_13_gram81_run0_eq

private def box27773_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram81_run0 0 0 1 2 (67638072388190) false).map Grid.toRows)
private def box27773_13_gram81_left : Option (Grid 12) := box27773_13_gram81_leftRows.map Grid.ofRows
private theorem box27773_13_gram81_left_eq : splitChild? row27773Orientation.signs box27773_13_gram81_run0 0 0 1 2 (67638072388190) false = box27773_13_gram81_left := by decide +kernel

private def box27773_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram81_run0 0 0 1 2 (67638072388190) true).map Grid.toRows)
private def box27773_13_gram81_right : Option (Grid 12) := box27773_13_gram81_rightRows.map Grid.ofRows
private theorem box27773_13_gram81_right_eq : splitChild? row27773Orientation.signs box27773_13_gram81_run0 0 0 1 2 (67638072388190) true = box27773_13_gram81_right := by decide +kernel

private def box27773_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram81_left.bind (run row27773Orientation.signs 26 0xa253a38282a1a2818271a3217154a283754343727532732173a88271a721a321a26571547532a28182714251a621732152103210))).map Grid.toRows)
private def box27773_13_gram82_run0 : Option (Grid 12) := box27773_13_gram82_run0Rows.map Grid.ofRows
private theorem box27773_13_gram82_run0_eq : (box27773_13_gram81_left.bind (run row27773Orientation.signs 26 0xa253a38282a1a2818271a3217154a283754343727532732173a88271a721a321a26571547532a28182714251a621732152103210)) = box27773_13_gram82_run0 := by decide +kernel

private theorem box27773_13_gram82_run : box27773_13_gram81_left.bind (run row27773Orientation.signs 26 0xa253a38282a1a2818271a3217154a283754343727532732173a88271a721a321a26571547532a28182714251a621732152103210) = box27773_13_gram82_run0 :=
  box27773_13_gram82_run0_eq

def box27773_13_gram82 : Tree 12 := .close 26 0xa253a38282a1a2818271a3217154a283754343727532732173a88271a721a321a26571547532a28182714251a621732152103210
private theorem box27773_13_gram82_checked : box27773_13_gram82.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram81_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram82_run (by decide +kernel)

private def box27773_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram81_right.bind (run row27773Orientation.signs 32 0xb46364534372b362635242515321b49063b973a852b6b265b06596b4b59352636453b243b043b342a721a321b49063b9b265b065b0647154b593b243b3427532a281b49073a8b296b064b062a721a3216321b4a09650a45064509640a265a065b264b06492536152605242518231a62152103210))).map Grid.toRows)
private def box27773_13_gram83_run0 : Option (Grid 12) := box27773_13_gram83_run0Rows.map Grid.ofRows
private theorem box27773_13_gram83_run0_eq : (box27773_13_gram81_right.bind (run row27773Orientation.signs 32 0xb46364534372b362635242515321b49063b973a852b6b265b06596b4b59352636453b243b043b342a721a321b49063b9b265b065b0647154b593b243b3427532a281b49073a8b296b064b062a721a3216321b4a09650a45064509640a265a065b264b06492536152605242518231a62152103210)) = box27773_13_gram83_run0 := by decide +kernel

private def box27773_13_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram83_run0.bind (run row27773Orientation.signs 26 0xb46364534372b362635242515321b49063b973a852b6b265b06596b4b59352636453b243b043b342a721a321b49063b9b265b065))).map Grid.toRows)
private def box27773_13_gram83_run32 : Option (Grid 12) := box27773_13_gram83_run32Rows.map Grid.ofRows
private theorem box27773_13_gram83_run32_eq : (box27773_13_gram83_run0.bind (run row27773Orientation.signs 26 0xb46364534372b362635242515321b49063b973a852b6b265b06596b4b59352636453b243b043b342a721a321b49063b9b265b065)) = box27773_13_gram83_run32 := by decide +kernel

private theorem box27773_13_gram83_run : box27773_13_gram81_right.bind (run row27773Orientation.signs 58 0xb46364534372b362635242515321b49063b973a852b6b265b06596b4b59352636453b243b043b342a721a321b49063b9b265b065b0647154b593b243b3427532a281b49073a8b296b064b062a721a3216321b4a09650a45064509640a265a065b264b06492536152605242518231a62152103210) = box27773_13_gram83_run32 :=
  run_from_eq row27773Orientation.signs 32 26 0xb46364534372b362635242515321b49063b973a852b6b265b06596b4b59352636453b243b043b342a721a321b49063b9b265b065b0647154b593b243b3427532a281b49073a8b296b064b062a721a3216321b4a09650a45064509640a265a065b264b06492536152605242518231a62152103210 box27773_13_gram83_run0_eq (box27773_13_gram83_run32_eq)

def box27773_13_gram83 : Tree 12 := .close 58 0xb46364534372b362635242515321b49063b973a852b6b265b06596b4b59352636453b243b043b342a721a321b49063b9b265b065b0647154b593b243b3427532a281b49073a8b296b064b062a721a3216321b4a09650a45064509640a265a065b264b06492536152605242518231a62152103210
private theorem box27773_13_gram83_checked : box27773_13_gram83.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram81_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram83_run (by decide +kernel)

def box27773_13_gram81 : Tree 12 := .split 11 0x954090539540905343509540a2656152405153105210 1 2 (67638072388190) box27773_13_gram82 box27773_13_gram83
private theorem box27773_13_gram81_checked : box27773_13_gram81.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram80_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram81_run box27773_13_gram81_left_eq box27773_13_gram81_right_eq box27773_13_gram82_checked box27773_13_gram83_checked

private def box27773_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram80_right.bind (run row27773Orientation.signs 20 0x9053b4a04390a450954090539540a065b0649053a62160219540a265905361526052405153105210))).map Grid.toRows)
private def box27773_13_gram84_run0 : Option (Grid 12) := box27773_13_gram84_run0Rows.map Grid.ofRows
private theorem box27773_13_gram84_run0_eq : (box27773_13_gram80_right.bind (run row27773Orientation.signs 20 0x9053b4a04390a450954090539540a065b0649053a62160219540a265905361526052405153105210)) = box27773_13_gram84_run0 := by decide +kernel

private theorem box27773_13_gram84_run : box27773_13_gram80_right.bind (run row27773Orientation.signs 20 0x9053b4a04390a450954090539540a065b0649053a62160219540a265905361526052405153105210) = box27773_13_gram84_run0 :=
  box27773_13_gram84_run0_eq

private def box27773_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram84_run0 0 0 1 2 (67638072388190) false).map Grid.toRows)
private def box27773_13_gram84_left : Option (Grid 12) := box27773_13_gram84_leftRows.map Grid.ofRows
private theorem box27773_13_gram84_left_eq : splitChild? row27773Orientation.signs box27773_13_gram84_run0 0 0 1 2 (67638072388190) false = box27773_13_gram84_left := by decide +kernel

private def box27773_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram84_run0 0 0 1 2 (67638072388190) true).map Grid.toRows)
private def box27773_13_gram84_right : Option (Grid 12) := box27773_13_gram84_rightRows.map Grid.ofRows
private theorem box27773_13_gram84_right_eq : splitChild? row27773Orientation.signs box27773_13_gram84_run0 0 0 1 2 (67638072388190) true = box27773_13_gram84_right := by decide +kernel

private def box27773_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram84_left.bind (run row27773Orientation.signs 23 0x52b6b593b243b342b490b265b065b054b593b342b490b296b064b062432196509640b26492536052425152103210))).map Grid.toRows)
private def box27773_13_gram85_run0 : Option (Grid 12) := box27773_13_gram85_run0Rows.map Grid.ofRows
private theorem box27773_13_gram85_run0_eq : (box27773_13_gram84_left.bind (run row27773Orientation.signs 23 0x52b6b593b243b342b490b265b065b054b593b342b490b296b064b062432196509640b26492536052425152103210)) = box27773_13_gram85_run0 := by decide +kernel

private theorem box27773_13_gram85_run : box27773_13_gram84_left.bind (run row27773Orientation.signs 23 0x52b6b593b243b342b490b265b065b054b593b342b490b296b064b062432196509640b26492536052425152103210) = box27773_13_gram85_run0 :=
  box27773_13_gram85_run0_eq

def box27773_13_gram85 : Tree 12 := .close 23 0x52b6b593b243b342b490b265b065b054b593b342b490b296b064b062432196509640b26492536052425152103210
private theorem box27773_13_gram85_checked : box27773_13_gram85.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram84_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram85_run (by decide +kernel)

private def box27773_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram84_right.bind (run row27773Orientation.signs 32 0xb593b563b5626352b342b49063b952b6b265b065b054b593b243b342b4909650b296b06243216021b4a09650a4509640a065b264925361526052425152103210))).map Grid.toRows)
private def box27773_13_gram86_run0 : Option (Grid 12) := box27773_13_gram86_run0Rows.map Grid.ofRows
private theorem box27773_13_gram86_run0_eq : (box27773_13_gram84_right.bind (run row27773Orientation.signs 32 0xb593b563b5626352b342b49063b952b6b265b065b054b593b243b342b4909650b296b06243216021b4a09650a4509640a065b264925361526052425152103210)) = box27773_13_gram86_run0 := by decide +kernel

private theorem box27773_13_gram86_run : box27773_13_gram84_right.bind (run row27773Orientation.signs 32 0xb593b563b5626352b342b49063b952b6b265b065b054b593b243b342b4909650b296b06243216021b4a09650a4509640a065b264925361526052425152103210) = box27773_13_gram86_run0 :=
  box27773_13_gram86_run0_eq

def box27773_13_gram86 : Tree 12 := .close 32 0xb593b563b5626352b342b49063b952b6b265b065b054b593b243b342b4909650b296b06243216021b4a09650a4509640a065b264925361526052425152103210
private theorem box27773_13_gram86_checked : box27773_13_gram86.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram84_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram86_run (by decide +kernel)

def box27773_13_gram84 : Tree 12 := .split 20 0x9053b4a04390a450954090539540a065b0649053a62160219540a265905361526052405153105210 1 2 (67638072388190) box27773_13_gram85 box27773_13_gram86
private theorem box27773_13_gram84_checked : box27773_13_gram84.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram80_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram84_run box27773_13_gram84_left_eq box27773_13_gram84_right_eq box27773_13_gram85_checked box27773_13_gram86_checked

def box27773_13_gram80 : Tree 12 := .split 2 0xa2818271 0 5 (131401637969664) box27773_13_gram81 box27773_13_gram84
private theorem box27773_13_gram80_checked : box27773_13_gram80.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram79_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram80_run box27773_13_gram80_left_eq box27773_13_gram80_right_eq box27773_13_gram81_checked box27773_13_gram84_checked

private def box27773_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram79_right.bind (run row27773Orientation.signs 9 0xa621a2656152a28182718231732152103210))).map Grid.toRows)
private def box27773_13_gram87_run0 : Option (Grid 12) := box27773_13_gram87_run0Rows.map Grid.ofRows
private theorem box27773_13_gram87_run0_eq : (box27773_13_gram79_right.bind (run row27773Orientation.signs 9 0xa621a2656152a28182718231732152103210)) = box27773_13_gram87_run0 := by decide +kernel

private theorem box27773_13_gram87_run : box27773_13_gram79_right.bind (run row27773Orientation.signs 9 0xa621a2656152a28182718231732152103210) = box27773_13_gram87_run0 :=
  box27773_13_gram87_run0_eq

private def box27773_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram87_run0 0 0 0 5 (131401637969664) false).map Grid.toRows)
private def box27773_13_gram87_left : Option (Grid 12) := box27773_13_gram87_leftRows.map Grid.ofRows
private theorem box27773_13_gram87_left_eq : splitChild? row27773Orientation.signs box27773_13_gram87_run0 0 0 0 5 (131401637969664) false = box27773_13_gram87_left := by decide +kernel

private def box27773_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram87_run0 0 0 0 5 (131401637969664) true).map Grid.toRows)
private def box27773_13_gram87_right : Option (Grid 12) := box27773_13_gram87_rightRows.map Grid.ofRows
private theorem box27773_13_gram87_right_eq : splitChild? row27773Orientation.signs box27773_13_gram87_run0 0 0 0 5 (131401637969664) true = box27773_13_gram87_right := by decide +kernel

private def box27773_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram87_left.bind (run row27773Orientation.signs 9 0x9053954090539540a2659053405143505310))).map Grid.toRows)
private def box27773_13_gram88_run0 : Option (Grid 12) := box27773_13_gram88_run0Rows.map Grid.ofRows
private theorem box27773_13_gram88_run0_eq : (box27773_13_gram87_left.bind (run row27773Orientation.signs 9 0x9053954090539540a2659053405143505310)) = box27773_13_gram88_run0 := by decide +kernel

private theorem box27773_13_gram88_run : box27773_13_gram87_left.bind (run row27773Orientation.signs 9 0x9053954090539540a2659053405143505310) = box27773_13_gram88_run0 :=
  box27773_13_gram88_run0_eq

private def box27773_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram88_run0 0 0 1 2 (83620384502535) false).map Grid.toRows)
private def box27773_13_gram88_left : Option (Grid 12) := box27773_13_gram88_leftRows.map Grid.ofRows
private theorem box27773_13_gram88_left_eq : splitChild? row27773Orientation.signs box27773_13_gram88_run0 0 0 1 2 (83620384502535) false = box27773_13_gram88_left := by decide +kernel

private def box27773_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram88_run0 0 0 1 2 (83620384502535) true).map Grid.toRows)
private def box27773_13_gram88_right : Option (Grid 12) := box27773_13_gram88_rightRows.map Grid.ofRows
private theorem box27773_13_gram88_right_eq : splitChild? row27773Orientation.signs box27773_13_gram88_run0 0 0 1 2 (83620384502535) true = box27773_13_gram88_right := by decide +kernel

private def box27773_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram88_left.bind (run row27773Orientation.signs 32 0xb06560b4b094b593b4636453b043b562b342b49063b9b265b065b054b593b243b342b490b5a6b296b062b032a62163214321b4a09650a4509640a265a065b264a08392536152605260428032a28142518231a32152103210))).map Grid.toRows)
private def box27773_13_gram89_run0 : Option (Grid 12) := box27773_13_gram89_run0Rows.map Grid.ofRows
private theorem box27773_13_gram89_run0_eq : (box27773_13_gram88_left.bind (run row27773Orientation.signs 32 0xb06560b4b094b593b4636453b043b562b342b49063b9b265b065b054b593b243b342b490b5a6b296b062b032a62163214321b4a09650a4509640a265a065b264a08392536152605260428032a28142518231a32152103210)) = box27773_13_gram89_run0 := by decide +kernel

private def box27773_13_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram89_run0.bind (run row27773Orientation.signs 12 0xb06560b4b094b593b4636453b043b562b342b49063b9b265))).map Grid.toRows)
private def box27773_13_gram89_run32 : Option (Grid 12) := box27773_13_gram89_run32Rows.map Grid.ofRows
private theorem box27773_13_gram89_run32_eq : (box27773_13_gram89_run0.bind (run row27773Orientation.signs 12 0xb06560b4b094b593b4636453b043b562b342b49063b9b265)) = box27773_13_gram89_run32 := by decide +kernel

private theorem box27773_13_gram89_run : box27773_13_gram88_left.bind (run row27773Orientation.signs 44 0xb06560b4b094b593b4636453b043b562b342b49063b9b265b065b054b593b243b342b490b5a6b296b062b032a62163214321b4a09650a4509640a265a065b264a08392536152605260428032a28142518231a32152103210) = box27773_13_gram89_run32 :=
  run_from_eq row27773Orientation.signs 32 12 0xb06560b4b094b593b4636453b043b562b342b49063b9b265b065b054b593b243b342b490b5a6b296b062b032a62163214321b4a09650a4509640a265a065b264a08392536152605260428032a28142518231a32152103210 box27773_13_gram89_run0_eq (box27773_13_gram89_run32_eq)

def box27773_13_gram89 : Tree 12 := .close 44 0xb06560b4b094b593b4636453b043b562b342b49063b9b265b065b054b593b243b342b490b5a6b296b062b032a62163214321b4a09650a4509640a265a065b264a08392536152605260428032a28142518231a32152103210
private theorem box27773_13_gram89_checked : box27773_13_gram89.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram88_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram89_run (by decide +kernel)

private def box27773_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram88_right.bind (run row27773Orientation.signs 32 0x50b6b576b7a5b065b593756376536053b043b362a7327632b032b49063b9b296b376b7a5b2a3b593a382b342a732b0a1a2817621a32163214321b4a09650a4509640a265a065b7949754a0839253b1626352615260526042753281327132b0328032a28142518231a621a321732152103210))).map Grid.toRows)
private def box27773_13_gram90_run0 : Option (Grid 12) := box27773_13_gram90_run0Rows.map Grid.ofRows
private theorem box27773_13_gram90_run0_eq : (box27773_13_gram88_right.bind (run row27773Orientation.signs 32 0x50b6b576b7a5b065b593756376536053b043b362a7327632b032b49063b9b296b376b7a5b2a3b593a382b342a732b0a1a2817621a32163214321b4a09650a4509640a265a065b7949754a0839253b1626352615260526042753281327132b0328032a28142518231a621a321732152103210)) = box27773_13_gram90_run0 := by decide +kernel

private def box27773_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram90_run0.bind (run row27773Orientation.signs 25 0x50b6b576b7a5b065b593756376536053b043b362a7327632b032b49063b9b296b376b7a5b2a3b593a382b342a732b0a1a281))).map Grid.toRows)
private def box27773_13_gram90_run32 : Option (Grid 12) := box27773_13_gram90_run32Rows.map Grid.ofRows
private theorem box27773_13_gram90_run32_eq : (box27773_13_gram90_run0.bind (run row27773Orientation.signs 25 0x50b6b576b7a5b065b593756376536053b043b362a7327632b032b49063b9b296b376b7a5b2a3b593a382b342a732b0a1a281)) = box27773_13_gram90_run32 := by decide +kernel

private theorem box27773_13_gram90_run : box27773_13_gram88_right.bind (run row27773Orientation.signs 57 0x50b6b576b7a5b065b593756376536053b043b362a7327632b032b49063b9b296b376b7a5b2a3b593a382b342a732b0a1a2817621a32163214321b4a09650a4509640a265a065b7949754a0839253b1626352615260526042753281327132b0328032a28142518231a621a321732152103210) = box27773_13_gram90_run32 :=
  run_from_eq row27773Orientation.signs 32 25 0x50b6b576b7a5b065b593756376536053b043b362a7327632b032b49063b9b296b376b7a5b2a3b593a382b342a732b0a1a2817621a32163214321b4a09650a4509640a265a065b7949754a0839253b1626352615260526042753281327132b0328032a28142518231a621a321732152103210 box27773_13_gram90_run0_eq (box27773_13_gram90_run32_eq)

def box27773_13_gram90 : Tree 12 := .close 57 0x50b6b576b7a5b065b593756376536053b043b362a7327632b032b49063b9b296b376b7a5b2a3b593a382b342a732b0a1a2817621a32163214321b4a09650a4509640a265a065b7949754a0839253b1626352615260526042753281327132b0328032a28142518231a621a321732152103210
private theorem box27773_13_gram90_checked : box27773_13_gram90.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram88_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram90_run (by decide +kernel)

def box27773_13_gram88 : Tree 12 := .split 9 0x9053954090539540a2659053405143505310 1 2 (83620384502535) box27773_13_gram89 box27773_13_gram90
private theorem box27773_13_gram88_checked : box27773_13_gram88.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram87_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram88_run box27773_13_gram88_left_eq box27773_13_gram88_right_eq box27773_13_gram89_checked box27773_13_gram90_checked

private def box27773_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram87_right.bind (run row27773Orientation.signs 32 0xa781b4a096509640954064a5a495719497539053b0329540a065a08390538032a621a421a32143509540a26597549053615260526042753242514051954053105210))).map Grid.toRows)
private def box27773_13_gram91_run0 : Option (Grid 12) := box27773_13_gram91_run0Rows.map Grid.ofRows
private theorem box27773_13_gram91_run0_eq : (box27773_13_gram87_right.bind (run row27773Orientation.signs 32 0xa781b4a096509640954064a5a495719497539053b0329540a065a08390538032a621a421a32143509540a26597549053615260526042753242514051954053105210)) = box27773_13_gram91_run0 := by decide +kernel

private def box27773_13_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram91_run0.bind (run row27773Orientation.signs 1 0xa781))).map Grid.toRows)
private def box27773_13_gram91_run32 : Option (Grid 12) := box27773_13_gram91_run32Rows.map Grid.ofRows
private theorem box27773_13_gram91_run32_eq : (box27773_13_gram91_run0.bind (run row27773Orientation.signs 1 0xa781)) = box27773_13_gram91_run32 := by decide +kernel

private theorem box27773_13_gram91_run : box27773_13_gram87_right.bind (run row27773Orientation.signs 33 0xa781b4a096509640954064a5a495719497539053b0329540a065a08390538032a621a421a32143509540a26597549053615260526042753242514051954053105210) = box27773_13_gram91_run32 :=
  run_from_eq row27773Orientation.signs 32 1 0xa781b4a096509640954064a5a495719497539053b0329540a065a08390538032a621a421a32143509540a26597549053615260526042753242514051954053105210 box27773_13_gram91_run0_eq (box27773_13_gram91_run32_eq)

private def box27773_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram91_run32 0 0 1 2 (83620384502535) false).map Grid.toRows)
private def box27773_13_gram91_left : Option (Grid 12) := box27773_13_gram91_leftRows.map Grid.ofRows
private theorem box27773_13_gram91_left_eq : splitChild? row27773Orientation.signs box27773_13_gram91_run32 0 0 1 2 (83620384502535) false = box27773_13_gram91_left := by decide +kernel

private def box27773_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram91_run32 0 0 1 2 (83620384502535) true).map Grid.toRows)
private def box27773_13_gram91_right : Option (Grid 12) := box27773_13_gram91_rightRows.map Grid.ofRows
private theorem box27773_13_gram91_right_eq : splitChild? row27773Orientation.signs box27773_13_gram91_run32 0 0 1 2 (83620384502535) true = box27773_13_gram91_right := by decide +kernel

private def box27773_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram91_left.bind (run row27773Orientation.signs 32 0xb065b094b593b4636053b043b562b3625362b03263b9b296b376b7a564a5b243b342a7217621a42163214321b4a0964064a5a265a065b794b593a083925361526052b3427532b0324251a421a3217321602152103210))).map Grid.toRows)
private def box27773_13_gram92_run0 : Option (Grid 12) := box27773_13_gram92_run0Rows.map Grid.ofRows
private theorem box27773_13_gram92_run0_eq : (box27773_13_gram91_left.bind (run row27773Orientation.signs 32 0xb065b094b593b4636053b043b562b3625362b03263b9b296b376b7a564a5b243b342a7217621a42163214321b4a0964064a5a265a065b794b593a083925361526052b3427532b0324251a421a3217321602152103210)) = box27773_13_gram92_run0 := by decide +kernel

private def box27773_13_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram92_run0.bind (run row27773Orientation.signs 11 0xb065b094b593b4636053b043b562b3625362b03263b9))).map Grid.toRows)
private def box27773_13_gram92_run32 : Option (Grid 12) := box27773_13_gram92_run32Rows.map Grid.ofRows
private theorem box27773_13_gram92_run32_eq : (box27773_13_gram92_run0.bind (run row27773Orientation.signs 11 0xb065b094b593b4636053b043b562b3625362b03263b9)) = box27773_13_gram92_run32 := by decide +kernel

private theorem box27773_13_gram92_run : box27773_13_gram91_left.bind (run row27773Orientation.signs 43 0xb065b094b593b4636053b043b562b3625362b03263b9b296b376b7a564a5b243b342a7217621a42163214321b4a0964064a5a265a065b794b593a083925361526052b3427532b0324251a421a3217321602152103210) = box27773_13_gram92_run32 :=
  run_from_eq row27773Orientation.signs 32 11 0xb065b094b593b4636053b043b562b3625362b03263b9b296b376b7a564a5b243b342a7217621a42163214321b4a0964064a5a265a065b794b593a083925361526052b3427532b0324251a421a3217321602152103210 box27773_13_gram92_run0_eq (box27773_13_gram92_run32_eq)

def box27773_13_gram92 : Tree 12 := .close 43 0xb065b094b593b4636053b043b562b3625362b03263b9b296b376b7a564a5b243b342a7217621a42163214321b4a0964064a5a265a065b794b593a083925361526052b3427532b0324251a421a3217321602152103210
private theorem box27773_13_gram92_checked : box27773_13_gram92.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram91_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram92_run (by decide +kernel)

private def box27773_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram91_right.bind (run row27773Orientation.signs 32 0xb576b7a576a5b765a7657594b593b7639753765353627632a781632163b9b376b7a576a5b794759471949754b593975363526152b342a732753242517621a3217321632152103210))).map Grid.toRows)
private def box27773_13_gram93_run0 : Option (Grid 12) := box27773_13_gram93_run0Rows.map Grid.ofRows
private theorem box27773_13_gram93_run0_eq : (box27773_13_gram91_right.bind (run row27773Orientation.signs 32 0xb576b7a576a5b765a7657594b593b7639753765353627632a781632163b9b376b7a576a5b794759471949754b593975363526152b342a732753242517621a3217321632152103210)) = box27773_13_gram93_run0 := by decide +kernel

private def box27773_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram93_run0.bind (run row27773Orientation.signs 4 0xb576b7a576a5b765))).map Grid.toRows)
private def box27773_13_gram93_run32 : Option (Grid 12) := box27773_13_gram93_run32Rows.map Grid.ofRows
private theorem box27773_13_gram93_run32_eq : (box27773_13_gram93_run0.bind (run row27773Orientation.signs 4 0xb576b7a576a5b765)) = box27773_13_gram93_run32 := by decide +kernel

private theorem box27773_13_gram93_run : box27773_13_gram91_right.bind (run row27773Orientation.signs 36 0xb576b7a576a5b765a7657594b593b7639753765353627632a781632163b9b376b7a576a5b794759471949754b593975363526152b342a732753242517621a3217321632152103210) = box27773_13_gram93_run32 :=
  run_from_eq row27773Orientation.signs 32 4 0xb576b7a576a5b765a7657594b593b7639753765353627632a781632163b9b376b7a576a5b794759471949754b593975363526152b342a732753242517621a3217321632152103210 box27773_13_gram93_run0_eq (box27773_13_gram93_run32_eq)

def box27773_13_gram93 : Tree 12 := .close 36 0xb576b7a576a5b765a7657594b593b7639753765353627632a781632163b9b376b7a576a5b794759471949754b593975363526152b342a732753242517621a3217321632152103210
private theorem box27773_13_gram93_checked : box27773_13_gram93.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram93_run (by decide +kernel)

def box27773_13_gram91 : Tree 12 := .split 33 0xa781b4a096509640954064a5a495719497539053b0329540a065a08390538032a621a421a32143509540a26597549053615260526042753242514051954053105210 1 2 (83620384502535) box27773_13_gram92 box27773_13_gram93
private theorem box27773_13_gram91_checked : box27773_13_gram91.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram87_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram91_run box27773_13_gram91_left_eq box27773_13_gram91_right_eq box27773_13_gram92_checked box27773_13_gram93_checked

def box27773_13_gram87 : Tree 12 := .split 9 0xa621a2656152a28182718231732152103210 0 5 (131401637969664) box27773_13_gram88 box27773_13_gram91
private theorem box27773_13_gram87_checked : box27773_13_gram87.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram79_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram87_run box27773_13_gram87_left_eq box27773_13_gram87_right_eq box27773_13_gram88_checked box27773_13_gram91_checked

def box27773_13_gram79 : Tree 12 := .split 4 0xa295923191505210 1 2 (75629228445363) box27773_13_gram80 box27773_13_gram87
private theorem box27773_13_gram79_checked : box27773_13_gram79.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram78_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram79_run box27773_13_gram79_left_eq box27773_13_gram79_right_eq box27773_13_gram80_checked box27773_13_gram87_checked

private def box27773_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram78_right.bind (run row27773Orientation.signs 32 0x9410409550949053914390515341403153904390954043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431090435043534140314390431090434031439090434390431090534051435095405310))).map Grid.toRows)
private def box27773_13_gram94_run0 : Option (Grid 12) := box27773_13_gram94_run0Rows.map Grid.ofRows
private theorem box27773_13_gram94_run0_eq : (box27773_13_gram78_right.bind (run row27773Orientation.signs 32 0x9410409550949053914390515341403153904390954043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431090435043534140314390431090434031439090434390431090534051435095405310)) = box27773_13_gram94_run0 := by decide +kernel

private def box27773_13_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram94_run0.bind (run row27773Orientation.signs 29 0x94104095509490539143905153414031539043909540431050949053534140314390954053104310509490535341403143909540531043105094))).map Grid.toRows)
private def box27773_13_gram94_run32 : Option (Grid 12) := box27773_13_gram94_run32Rows.map Grid.ofRows
private theorem box27773_13_gram94_run32_eq : (box27773_13_gram94_run0.bind (run row27773Orientation.signs 29 0x94104095509490539143905153414031539043909540431050949053534140314390954053104310509490535341403143909540531043105094)) = box27773_13_gram94_run32 := by decide +kernel

private theorem box27773_13_gram94_run : box27773_13_gram78_right.bind (run row27773Orientation.signs 61 0x9410409550949053914390515341403153904390954043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431090435043534140314390431090434031439090434390431090534051435095405310) = box27773_13_gram94_run32 :=
  run_from_eq row27773Orientation.signs 32 29 0x9410409550949053914390515341403153904390954043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431090435043534140314390431090434031439090434390431090534051435095405310 box27773_13_gram94_run0_eq (box27773_13_gram94_run32_eq)

def box27773_13_gram94 : Tree 12 := .close 61 0x9410409550949053914390515341403153904390954043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431090435043534140314390431090434031439090434390431090534051435095405310
private theorem box27773_13_gram94_checked : box27773_13_gram94.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram94_run (by decide +kernel)

def box27773_13_gram78 : Tree 12 := .split 2 0x63203210 0 5 (142481401950508) box27773_13_gram79 box27773_13_gram94
theorem box27773_13_gram78_checked : box27773_13_gram78.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram62_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram78_run box27773_13_gram78_left_eq box27773_13_gram78_right_eq box27773_13_gram79_checked box27773_13_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
