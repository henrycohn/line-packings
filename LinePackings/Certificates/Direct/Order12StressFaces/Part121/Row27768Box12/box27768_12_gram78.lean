module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box12.Bounds

/-! # Gram checks for row 27768 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_12_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram60_right.bind (run row27768Orientation.signs 8 0x73a1a321764252a1a271a25152103210))).map Grid.toRows)
private def box27768_12_gram78_run0 : Option (Grid 12) := box27768_12_gram78_run0Rows.map Grid.ofRows
private theorem box27768_12_gram78_run0_eq : (box27768_12_gram60_right.bind (run row27768Orientation.signs 8 0x73a1a321764252a1a271a25152103210)) = box27768_12_gram78_run0 := by decide +kernel

private theorem box27768_12_gram78_run : box27768_12_gram60_right.bind (run row27768Orientation.signs 8 0x73a1a321764252a1a271a25152103210) = box27768_12_gram78_run0 :=
  box27768_12_gram78_run0_eq

private def box27768_12_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram78_run0 0 0 0 5 (141863825270063) false).map Grid.toRows)
private def box27768_12_gram78_left : Option (Grid 12) := box27768_12_gram78_leftRows.map Grid.ofRows
private theorem box27768_12_gram78_left_eq : splitChild? row27768Orientation.signs box27768_12_gram78_run0 0 0 0 5 (141863825270063) false = box27768_12_gram78_left := by decide +kernel

private def box27768_12_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram78_run0 0 0 0 5 (141863825270063) true).map Grid.toRows)
private def box27768_12_gram78_right : Option (Grid 12) := box27768_12_gram78_rightRows.map Grid.ofRows
private theorem box27768_12_gram78_right_eq : splitChild? row27768Orientation.signs box27768_12_gram78_run0 0 0 0 5 (141863825270063) true = box27768_12_gram78_right := by decide +kernel

private def box27768_12_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram78_left.bind (run row27768Orientation.signs 8 0x63207354a05490537532405143505310))).map Grid.toRows)
private def box27768_12_gram79_run0 : Option (Grid 12) := box27768_12_gram79_run0Rows.map Grid.ofRows
private theorem box27768_12_gram79_run0_eq : (box27768_12_gram78_left.bind (run row27768Orientation.signs 8 0x63207354a05490537532405143505310)) = box27768_12_gram79_run0 := by decide +kernel

private theorem box27768_12_gram79_run : box27768_12_gram78_left.bind (run row27768Orientation.signs 8 0x63207354a05490537532405143505310) = box27768_12_gram79_run0 :=
  box27768_12_gram79_run0_eq

private def box27768_12_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram79_run0 0 0 1 2 (74739318826375) false).map Grid.toRows)
private def box27768_12_gram79_left : Option (Grid 12) := box27768_12_gram79_leftRows.map Grid.ofRows
private theorem box27768_12_gram79_left_eq : splitChild? row27768Orientation.signs box27768_12_gram79_run0 0 0 1 2 (74739318826375) false = box27768_12_gram79_left := by decide +kernel

private def box27768_12_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram79_run0 0 0 1 2 (74739318826375) true).map Grid.toRows)
private def box27768_12_gram79_right : Option (Grid 12) := box27768_12_gram79_rightRows.map Grid.ofRows
private theorem box27768_12_gram79_right_eq : splitChild? row27768Orientation.signs box27768_12_gram79_run0 0 0 1 2 (74739318826375) true = box27768_12_gram79_right := by decide +kernel

private def box27768_12_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram79_left.bind (run row27768Orientation.signs 11 0x87a1872182a182a080a3a321a021a032a271a3217321))).map Grid.toRows)
private def box27768_12_gram80_run0 : Option (Grid 12) := box27768_12_gram80_run0Rows.map Grid.ofRows
private theorem box27768_12_gram80_run0_eq : (box27768_12_gram79_left.bind (run row27768Orientation.signs 11 0x87a1872182a182a080a3a321a021a032a271a3217321)) = box27768_12_gram80_run0 := by decide +kernel

private theorem box27768_12_gram80_run : box27768_12_gram79_left.bind (run row27768Orientation.signs 11 0x87a1872182a182a080a3a321a021a032a271a3217321) = box27768_12_gram80_run0 :=
  box27768_12_gram80_run0_eq

private def box27768_12_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram80_run0 0 0 0 5 (130742704493633) false).map Grid.toRows)
private def box27768_12_gram80_left : Option (Grid 12) := box27768_12_gram80_leftRows.map Grid.ofRows
private theorem box27768_12_gram80_left_eq : splitChild? row27768Orientation.signs box27768_12_gram80_run0 0 0 0 5 (130742704493633) false = box27768_12_gram80_left := by decide +kernel

private def box27768_12_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram80_run0 0 0 0 5 (130742704493633) true).map Grid.toRows)
private def box27768_12_gram80_right : Option (Grid 12) := box27768_12_gram80_rightRows.map Grid.ofRows
private theorem box27768_12_gram80_right_eq : splitChild? row27768Orientation.signs box27768_12_gram80_run0 0 0 0 5 (130742704493633) true = box27768_12_gram80_right := by decide +kernel

private def box27768_12_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram80_left.bind (run row27768Orientation.signs 4 0x9150905395405310))).map Grid.toRows)
private def box27768_12_gram81_run0 : Option (Grid 12) := box27768_12_gram81_run0Rows.map Grid.ofRows
private theorem box27768_12_gram81_run0_eq : (box27768_12_gram80_left.bind (run row27768Orientation.signs 4 0x9150905395405310)) = box27768_12_gram81_run0 := by decide +kernel

private theorem box27768_12_gram81_run : box27768_12_gram80_left.bind (run row27768Orientation.signs 4 0x9150905395405310) = box27768_12_gram81_run0 :=
  box27768_12_gram81_run0_eq

private def box27768_12_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram81_run0 0 0 1 2 (66714125936055) false).map Grid.toRows)
private def box27768_12_gram81_left : Option (Grid 12) := box27768_12_gram81_leftRows.map Grid.ofRows
private theorem box27768_12_gram81_left_eq : splitChild? row27768Orientation.signs box27768_12_gram81_run0 0 0 1 2 (66714125936055) false = box27768_12_gram81_left := by decide +kernel

private def box27768_12_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram81_run0 0 0 1 2 (66714125936055) true).map Grid.toRows)
private def box27768_12_gram81_right : Option (Grid 12) := box27768_12_gram81_rightRows.map Grid.ofRows
private theorem box27768_12_gram81_right_eq : splitChild? row27768Orientation.signs box27768_12_gram81_run0 0 0 1 2 (66714125936055) true = box27768_12_gram81_right := by decide +kernel

private def box27768_12_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram81_left.bind (run row27768Orientation.signs 21 0x81628132826186b996b898b6983282a18671a27176219650964071546152605275329231732152103210))).map Grid.toRows)
private def box27768_12_gram82_run0 : Option (Grid 12) := box27768_12_gram82_run0Rows.map Grid.ofRows
private theorem box27768_12_gram82_run0_eq : (box27768_12_gram81_left.bind (run row27768Orientation.signs 21 0x81628132826186b996b898b6983282a18671a27176219650964071546152605275329231732152103210)) = box27768_12_gram82_run0 := by decide +kernel

private theorem box27768_12_gram82_run : box27768_12_gram81_left.bind (run row27768Orientation.signs 21 0x81628132826186b996b898b6983282a18671a27176219650964071546152605275329231732152103210) = box27768_12_gram82_run0 :=
  box27768_12_gram82_run0_eq

def box27768_12_gram82 : Tree 12 := .close 21 0x81628132826186b996b898b6983282a18671a27176219650964071546152605275329231732152103210
private theorem box27768_12_gram82_checked : box27768_12_gram82.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram81_left = true :=
  Tree.checkToFrom_close_eq box27768_12_gram82_run (by decide +kernel)

private def box27768_12_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram81_right.bind (run row27768Orientation.signs 23 0x81628132826186b996b898b68273983282a18671a271762173219650964071546152605275329231732152103210))).map Grid.toRows)
private def box27768_12_gram83_run0 : Option (Grid 12) := box27768_12_gram83_run0Rows.map Grid.ofRows
private theorem box27768_12_gram83_run0_eq : (box27768_12_gram81_right.bind (run row27768Orientation.signs 23 0x81628132826186b996b898b68273983282a18671a271762173219650964071546152605275329231732152103210)) = box27768_12_gram83_run0 := by decide +kernel

private theorem box27768_12_gram83_run : box27768_12_gram81_right.bind (run row27768Orientation.signs 23 0x81628132826186b996b898b68273983282a18671a271762173219650964071546152605275329231732152103210) = box27768_12_gram83_run0 :=
  box27768_12_gram83_run0_eq

def box27768_12_gram83 : Tree 12 := .close 23 0x81628132826186b996b898b68273983282a18671a271762173219650964071546152605275329231732152103210
private theorem box27768_12_gram83_checked : box27768_12_gram83.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram81_right = true :=
  Tree.checkToFrom_close_eq box27768_12_gram83_run (by decide +kernel)

def box27768_12_gram81 : Tree 12 := .split 4 0x9150905395405310 1 2 (66714125936055) box27768_12_gram82 box27768_12_gram83
private theorem box27768_12_gram81_checked : box27768_12_gram81.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram80_left = true :=
  Tree.checkToFrom_split_eq box27768_12_gram81_run box27768_12_gram81_left_eq box27768_12_gram81_right_eq box27768_12_gram82_checked box27768_12_gram83_checked

private def box27768_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram80_right.bind (run row27768Orientation.signs 30 0x98b6a95496509640954090539540905395409053954090538671762160219150a9409540a475a054a9539053615260527532a2514051954053105210))).map Grid.toRows)
private def box27768_12_gram84_run0 : Option (Grid 12) := box27768_12_gram84_run0Rows.map Grid.ofRows
private theorem box27768_12_gram84_run0_eq : (box27768_12_gram80_right.bind (run row27768Orientation.signs 30 0x98b6a95496509640954090539540905395409053954090538671762160219150a9409540a475a054a9539053615260527532a2514051954053105210)) = box27768_12_gram84_run0 := by decide +kernel

private theorem box27768_12_gram84_run : box27768_12_gram80_right.bind (run row27768Orientation.signs 30 0x98b6a95496509640954090539540905395409053954090538671762160219150a9409540a475a054a9539053615260527532a2514051954053105210) = box27768_12_gram84_run0 :=
  box27768_12_gram84_run0_eq

private def box27768_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram84_run0 0 0 1 2 (66714125936055) false).map Grid.toRows)
private def box27768_12_gram84_left : Option (Grid 12) := box27768_12_gram84_leftRows.map Grid.ofRows
private theorem box27768_12_gram84_left_eq : splitChild? row27768Orientation.signs box27768_12_gram84_run0 0 0 1 2 (66714125936055) false = box27768_12_gram84_left := by decide +kernel

private def box27768_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram84_run0 0 0 1 2 (66714125936055) true).map Grid.toRows)
private def box27768_12_gram84_right : Option (Grid 12) := box27768_12_gram84_rightRows.map Grid.ofRows
private theorem box27768_12_gram84_right_eq : splitChild? row27768Orientation.signs box27768_12_gram84_run0 0 0 1 2 (66714125936055) true = box27768_12_gram84_right := by decide +kernel

private def box27768_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram84_left.bind (run row27768Orientation.signs 32 0x218682a3a283a273a3827382813287a182a186718261a25186217621a321732186b998b686a5715485938193a6536352a15261529832753282a18271a2519231a32152103210))).map Grid.toRows)
private def box27768_12_gram85_run0 : Option (Grid 12) := box27768_12_gram85_run0Rows.map Grid.ofRows
private theorem box27768_12_gram85_run0_eq : (box27768_12_gram84_left.bind (run row27768Orientation.signs 32 0x218682a3a283a273a3827382813287a182a186718261a25186217621a321732186b998b686a5715485938193a6536352a15261529832753282a18271a2519231a32152103210)) = box27768_12_gram85_run0 := by decide +kernel

private def box27768_12_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram85_run0.bind (run row27768Orientation.signs 3 0x218682a3a283))).map Grid.toRows)
private def box27768_12_gram85_run32 : Option (Grid 12) := box27768_12_gram85_run32Rows.map Grid.ofRows
private theorem box27768_12_gram85_run32_eq : (box27768_12_gram85_run0.bind (run row27768Orientation.signs 3 0x218682a3a283)) = box27768_12_gram85_run32 := by decide +kernel

private theorem box27768_12_gram85_run : box27768_12_gram84_left.bind (run row27768Orientation.signs 35 0x218682a3a283a273a3827382813287a182a186718261a25186217621a321732186b998b686a5715485938193a6536352a15261529832753282a18271a2519231a32152103210) = box27768_12_gram85_run32 :=
  run_from_eq row27768Orientation.signs 32 3 0x218682a3a283a273a3827382813287a182a186718261a25186217621a321732186b998b686a5715485938193a6536352a15261529832753282a18271a2519231a32152103210 box27768_12_gram85_run0_eq (box27768_12_gram85_run32_eq)

def box27768_12_gram85 : Tree 12 := .close 35 0x218682a3a283a273a3827382813287a182a186718261a25186217621a321732186b998b686a5715485938193a6536352a15261529832753282a18271a2519231a32152103210
private theorem box27768_12_gram85_checked : box27768_12_gram85.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram84_left = true :=
  Tree.checkToFrom_close_eq box27768_12_gram85_run (by decide +kernel)

private def box27768_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram84_right.bind (run row27768Orientation.signs 24 0xa15252a1a2818261a25186b996b898b698a586a585938193a653a9526352a1526152983282a1a2519231a32152103210))).map Grid.toRows)
private def box27768_12_gram86_run0 : Option (Grid 12) := box27768_12_gram86_run0Rows.map Grid.ofRows
private theorem box27768_12_gram86_run0_eq : (box27768_12_gram84_right.bind (run row27768Orientation.signs 24 0xa15252a1a2818261a25186b996b898b698a586a585938193a653a9526352a1526152983282a1a2519231a32152103210)) = box27768_12_gram86_run0 := by decide +kernel

private theorem box27768_12_gram86_run : box27768_12_gram84_right.bind (run row27768Orientation.signs 24 0xa15252a1a2818261a25186b996b898b698a586a585938193a653a9526352a1526152983282a1a2519231a32152103210) = box27768_12_gram86_run0 :=
  box27768_12_gram86_run0_eq

def box27768_12_gram86 : Tree 12 := .close 24 0xa15252a1a2818261a25186b996b898b698a586a585938193a653a9526352a1526152983282a1a2519231a32152103210
private theorem box27768_12_gram86_checked : box27768_12_gram86.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram84_right = true :=
  Tree.checkToFrom_close_eq box27768_12_gram86_run (by decide +kernel)

def box27768_12_gram84 : Tree 12 := .split 30 0x98b6a95496509640954090539540905395409053954090538671762160219150a9409540a475a054a9539053615260527532a2514051954053105210 1 2 (66714125936055) box27768_12_gram85 box27768_12_gram86
private theorem box27768_12_gram84_checked : box27768_12_gram84.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram80_right = true :=
  Tree.checkToFrom_split_eq box27768_12_gram84_run box27768_12_gram84_left_eq box27768_12_gram84_right_eq box27768_12_gram85_checked box27768_12_gram86_checked

def box27768_12_gram80 : Tree 12 := .split 11 0x87a1872182a182a080a3a321a021a032a271a3217321 0 5 (130742704493633) box27768_12_gram81 box27768_12_gram84
private theorem box27768_12_gram80_checked : box27768_12_gram80.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram79_left = true :=
  Tree.checkToFrom_split_eq box27768_12_gram80_run box27768_12_gram80_left_eq box27768_12_gram80_right_eq box27768_12_gram81_checked box27768_12_gram84_checked

private def box27768_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram79_right.bind (run row27768Orientation.signs 20 0x7321a974715487a175a18271872182a18230a475715480a37532a321a03252a1a251732152103210))).map Grid.toRows)
private def box27768_12_gram87_run0 : Option (Grid 12) := box27768_12_gram87_run0Rows.map Grid.ofRows
private theorem box27768_12_gram87_run0_eq : (box27768_12_gram79_right.bind (run row27768Orientation.signs 20 0x7321a974715487a175a18271872182a18230a475715480a37532a321a03252a1a251732152103210)) = box27768_12_gram87_run0 := by decide +kernel

private theorem box27768_12_gram87_run : box27768_12_gram79_right.bind (run row27768Orientation.signs 20 0x7321a974715487a175a18271872182a18230a475715480a37532a321a03252a1a251732152103210) = box27768_12_gram87_run0 :=
  box27768_12_gram87_run0_eq

private def box27768_12_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram87_run0 0 0 0 5 (130742704493633) false).map Grid.toRows)
private def box27768_12_gram87_left : Option (Grid 12) := box27768_12_gram87_leftRows.map Grid.ofRows
private theorem box27768_12_gram87_left_eq : splitChild? row27768Orientation.signs box27768_12_gram87_run0 0 0 0 5 (130742704493633) false = box27768_12_gram87_left := by decide +kernel

private def box27768_12_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram87_run0 0 0 0 5 (130742704493633) true).map Grid.toRows)
private def box27768_12_gram87_right : Option (Grid 12) := box27768_12_gram87_rightRows.map Grid.ofRows
private theorem box27768_12_gram87_right_eq : splitChild? row27768Orientation.signs box27768_12_gram87_run0 0 0 0 5 (130742704493633) true = box27768_12_gram87_right := by decide +kernel

private def box27768_12_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram87_left.bind (run row27768Orientation.signs 16 0x9650964071549053915095409053615260526042753242514051954053105210))).map Grid.toRows)
private def box27768_12_gram88_run0 : Option (Grid 12) := box27768_12_gram88_run0Rows.map Grid.ofRows
private theorem box27768_12_gram88_run0_eq : (box27768_12_gram87_left.bind (run row27768Orientation.signs 16 0x9650964071549053915095409053615260526042753242514051954053105210)) = box27768_12_gram88_run0 := by decide +kernel

private theorem box27768_12_gram88_run : box27768_12_gram87_left.bind (run row27768Orientation.signs 16 0x9650964071549053915095409053615260526042753242514051954053105210) = box27768_12_gram88_run0 :=
  box27768_12_gram88_run0_eq

private def box27768_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram88_run0 0 0 1 2 (82764511716694) false).map Grid.toRows)
private def box27768_12_gram88_left : Option (Grid 12) := box27768_12_gram88_leftRows.map Grid.ofRows
private theorem box27768_12_gram88_left_eq : splitChild? row27768Orientation.signs box27768_12_gram88_run0 0 0 1 2 (82764511716694) false = box27768_12_gram88_left := by decide +kernel

private def box27768_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_12_gram88_run0 0 0 1 2 (82764511716694) true).map Grid.toRows)
private def box27768_12_gram88_right : Option (Grid 12) := box27768_12_gram88_rightRows.map Grid.ofRows
private theorem box27768_12_gram88_right_eq : splitChild? row27768Orientation.signs box27768_12_gram88_run0 0 0 1 2 (82764511716694) true = box27768_12_gram88_right := by decide +kernel

private def box27768_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram88_left.bind (run row27768Orientation.signs 32 0xa681a62186b996b898b6a653983282a18671a2517621a32163219650964086b998b6715486736352a1526152605260429832753282a1a2514251923176217321632152103210))).map Grid.toRows)
private def box27768_12_gram89_run0 : Option (Grid 12) := box27768_12_gram89_run0Rows.map Grid.ofRows
private theorem box27768_12_gram89_run0_eq : (box27768_12_gram88_left.bind (run row27768Orientation.signs 32 0xa681a62186b996b898b6a653983282a18671a2517621a32163219650964086b998b6715486736352a1526152605260429832753282a1a2514251923176217321632152103210)) = box27768_12_gram89_run0 := by decide +kernel

private def box27768_12_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram89_run0.bind (run row27768Orientation.signs 3 0xa681a62186b9))).map Grid.toRows)
private def box27768_12_gram89_run32 : Option (Grid 12) := box27768_12_gram89_run32Rows.map Grid.ofRows
private theorem box27768_12_gram89_run32_eq : (box27768_12_gram89_run0.bind (run row27768Orientation.signs 3 0xa681a62186b9)) = box27768_12_gram89_run32 := by decide +kernel

private theorem box27768_12_gram89_run : box27768_12_gram88_left.bind (run row27768Orientation.signs 35 0xa681a62186b996b898b6a653983282a18671a2517621a32163219650964086b998b6715486736352a1526152605260429832753282a1a2514251923176217321632152103210) = box27768_12_gram89_run32 :=
  run_from_eq row27768Orientation.signs 32 3 0xa681a62186b996b898b6a653983282a18671a2517621a32163219650964086b998b6715486736352a1526152605260429832753282a1a2514251923176217321632152103210 box27768_12_gram89_run0_eq (box27768_12_gram89_run32_eq)

def box27768_12_gram89 : Tree 12 := .close 35 0xa681a62186b996b898b6a653983282a18671a2517621a32163219650964086b998b6715486736352a1526152605260429832753282a1a2514251923176217321632152103210
private theorem box27768_12_gram89_checked : box27768_12_gram89.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box27768_12_gram89_run (by decide +kernel)

private def box27768_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram88_right.bind (run row27768Orientation.signs 19 0x63b996b8b39898b6867176216321965071a56352615260526042983275324251923152103210))).map Grid.toRows)
private def box27768_12_gram90_run0 : Option (Grid 12) := box27768_12_gram90_run0Rows.map Grid.ofRows
private theorem box27768_12_gram90_run0_eq : (box27768_12_gram88_right.bind (run row27768Orientation.signs 19 0x63b996b8b39898b6867176216321965071a56352615260526042983275324251923152103210)) = box27768_12_gram90_run0 := by decide +kernel

private theorem box27768_12_gram90_run : box27768_12_gram88_right.bind (run row27768Orientation.signs 19 0x63b996b8b39898b6867176216321965071a56352615260526042983275324251923152103210) = box27768_12_gram90_run0 :=
  box27768_12_gram90_run0_eq

def box27768_12_gram90 : Tree 12 := .close 19 0x63b996b8b39898b6867176216321965071a56352615260526042983275324251923152103210
private theorem box27768_12_gram90_checked : box27768_12_gram90.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram88_right = true :=
  Tree.checkToFrom_close_eq box27768_12_gram90_run (by decide +kernel)

def box27768_12_gram88 : Tree 12 := .split 16 0x9650964071549053915095409053615260526042753242514051954053105210 1 2 (82764511716694) box27768_12_gram89 box27768_12_gram90
private theorem box27768_12_gram88_checked : box27768_12_gram88.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram87_left = true :=
  Tree.checkToFrom_split_eq box27768_12_gram88_run box27768_12_gram88_left_eq box27768_12_gram88_right_eq box27768_12_gram89_checked box27768_12_gram90_checked

private def box27768_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram87_right.bind (run row27768Orientation.signs 32 0x6480846086b996b898b698a596a584a564a5a974a954975480a385736052753287a152a186718571a6217621a3217321a02184a09650a940954071a5a095a975a475a1759754905361526052a042604275328432803282a1a25142514051954053105210))).map Grid.toRows)
private def box27768_12_gram91_run0 : Option (Grid 12) := box27768_12_gram91_run0Rows.map Grid.ofRows
private theorem box27768_12_gram91_run0_eq : (box27768_12_gram87_right.bind (run row27768Orientation.signs 32 0x6480846086b996b898b698a596a584a564a5a974a954975480a385736052753287a152a186718571a6217621a3217321a02184a09650a940954071a5a095a975a475a1759754905361526052a042604275328432803282a1a25142514051954053105210)) = box27768_12_gram91_run0 := by decide +kernel

private def box27768_12_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram91_run0.bind (run row27768Orientation.signs 18 0x6480846086b996b898b698a596a584a564a5a974a954975480a385736052753287a152a1))).map Grid.toRows)
private def box27768_12_gram91_run32 : Option (Grid 12) := box27768_12_gram91_run32Rows.map Grid.ofRows
private theorem box27768_12_gram91_run32_eq : (box27768_12_gram91_run0.bind (run row27768Orientation.signs 18 0x6480846086b996b898b698a596a584a564a5a974a954975480a385736052753287a152a1)) = box27768_12_gram91_run32 := by decide +kernel

private theorem box27768_12_gram91_run : box27768_12_gram87_right.bind (run row27768Orientation.signs 50 0x6480846086b996b898b698a596a584a564a5a974a954975480a385736052753287a152a186718571a6217621a3217321a02184a09650a940954071a5a095a975a475a1759754905361526052a042604275328432803282a1a25142514051954053105210) = box27768_12_gram91_run32 :=
  run_from_eq row27768Orientation.signs 32 18 0x6480846086b996b898b698a596a584a564a5a974a954975480a385736052753287a152a186718571a6217621a3217321a02184a09650a940954071a5a095a975a475a1759754905361526052a042604275328432803282a1a25142514051954053105210 box27768_12_gram91_run0_eq (box27768_12_gram91_run32_eq)

def box27768_12_gram91 : Tree 12 := .close 50 0x6480846086b996b898b698a596a584a564a5a974a954975480a385736052753287a152a186718571a6217621a3217321a02184a09650a940954071a5a095a975a475a1759754905361526052a042604275328432803282a1a25142514051954053105210
private theorem box27768_12_gram91_checked : box27768_12_gram91.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram87_right = true :=
  Tree.checkToFrom_close_eq box27768_12_gram91_run (by decide +kernel)

def box27768_12_gram87 : Tree 12 := .split 20 0x7321a974715487a175a18271872182a18230a475715480a37532a321a03252a1a251732152103210 0 5 (130742704493633) box27768_12_gram88 box27768_12_gram91
private theorem box27768_12_gram87_checked : box27768_12_gram87.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram79_right = true :=
  Tree.checkToFrom_split_eq box27768_12_gram87_run box27768_12_gram87_left_eq box27768_12_gram87_right_eq box27768_12_gram88_checked box27768_12_gram91_checked

def box27768_12_gram79 : Tree 12 := .split 8 0x63207354a05490537532405143505310 1 2 (74739318826375) box27768_12_gram80 box27768_12_gram87
private theorem box27768_12_gram79_checked : box27768_12_gram79.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram78_left = true :=
  Tree.checkToFrom_split_eq box27768_12_gram79_run box27768_12_gram79_left_eq box27768_12_gram79_right_eq box27768_12_gram80_checked box27768_12_gram87_checked

private def box27768_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram78_right.bind (run row27768Orientation.signs 32 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a043909250954053104310a0955094a97490538043a9525341403184a04390925095405310431084a5a095509480a3905385a2a95282a15341403182a0439095404310a09550949754a35480a39043a952534192314031a02143909540a475a35491439043a0427532732143904310a475735490537532a032a2514251a05140514350954053105210))).map Grid.toRows)
private def box27768_12_gram92_run0 : Option (Grid 12) := box27768_12_gram92_run0Rows.map Grid.ofRows
private theorem box27768_12_gram92_run0_eq : (box27768_12_gram78_right.bind (run row27768Orientation.signs 32 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a043909250954053104310a0955094a97490538043a9525341403184a04390925095405310431084a5a095509480a3905385a2a95282a15341403182a0439095404310a09550949754a35480a39043a952534192314031a02143909540a475a35491439043a0427532732143904310a475735490537532a032a2514251a05140514350954053105210)) = box27768_12_gram92_run0 := by decide +kernel

private def box27768_12_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram92_run0.bind (run row27768Orientation.signs 32 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a043909250954053104310a0955094a97490538043a9525341403184a04390925095405310431084a5a095509480a3905385a2a95282a15341403182a0439095404310a09550949754))).map Grid.toRows)
private def box27768_12_gram92_run32 : Option (Grid 12) := box27768_12_gram92_run32Rows.map Grid.ofRows
private theorem box27768_12_gram92_run32_eq : (box27768_12_gram92_run0.bind (run row27768Orientation.signs 32 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a043909250954053104310a0955094a97490538043a9525341403184a04390925095405310431084a5a095509480a3905385a2a95282a15341403182a0439095404310a09550949754)) = box27768_12_gram92_run32 := by decide +kernel

private def box27768_12_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_12_gram92_run32.bind (run row27768Orientation.signs 23 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a04390925095405310))).map Grid.toRows)
private def box27768_12_gram92_run64 : Option (Grid 12) := box27768_12_gram92_run64Rows.map Grid.ofRows
private theorem box27768_12_gram92_run64_eq : (box27768_12_gram92_run32.bind (run row27768Orientation.signs 23 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a04390925095405310)) = box27768_12_gram92_run64 := by decide +kernel

private theorem box27768_12_gram92_run : box27768_12_gram78_right.bind (run row27768Orientation.signs 87 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a043909250954053104310a0955094a97490538043a9525341403184a04390925095405310431084a5a095509480a3905385a2a95282a15341403182a0439095404310a09550949754a35480a39043a952534192314031a02143909540a475a35491439043a0427532732143904310a475735490537532a032a2514251a05140514350954053105210) = box27768_12_gram92_run64 :=
  run_from_eq row27768Orientation.signs 32 55 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a043909250954053104310a0955094a97490538043a9525341403184a04390925095405310431084a5a095509480a3905385a2a95282a15341403182a0439095404310a09550949754a35480a39043a952534192314031a02143909540a475a35491439043a0427532732143904310a475735490537532a032a2514251a05140514350954053105210 box27768_12_gram92_run0_eq (run_from_eq row27768Orientation.signs 32 23 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a043909250954053104310a0955094a97490538043a9525341403184a04390925095405310431084a5a095509480a3905385a2a95282a15341403182a0439095404310a09550949754 box27768_12_gram92_run32_eq (box27768_12_gram92_run64_eq))

def box27768_12_gram92 : Tree 12 := .close 87 0x86b996b898b698a0965096408640a09550946084a95490538043a952605253418431403184a043909250954053104310a0955094a97490538043a9525341403184a04390925095405310431084a5a095509480a3905385a2a95282a15341403182a0439095404310a09550949754a35480a39043a952534192314031a02143909540a475a35491439043a0427532732143904310a475735490537532a032a2514251a05140514350954053105210
private theorem box27768_12_gram92_checked : box27768_12_gram92.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram78_right = true :=
  Tree.checkToFrom_close_eq box27768_12_gram92_run (by decide +kernel)

def box27768_12_gram78 : Tree 12 := .split 8 0x73a1a321764252a1a271a25152103210 0 5 (141863825270063) box27768_12_gram79 box27768_12_gram92
theorem box27768_12_gram78_checked : box27768_12_gram78.checkToFrom row27768Orientation.signs (fun _ => false) box27768_12_gram60_right = true :=
  Tree.checkToFrom_split_eq box27768_12_gram78_run box27768_12_gram78_left_eq box27768_12_gram78_right_eq box27768_12_gram79_checked box27768_12_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
