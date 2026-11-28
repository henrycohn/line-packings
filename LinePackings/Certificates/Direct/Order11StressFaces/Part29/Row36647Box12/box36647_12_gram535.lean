module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_12_gram535_run : box36647_12_gram485_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram485_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram485_right

private def box36647_12_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram485_right 0 0 4 6 (-174951694146126) false).map Grid.toRows)
private def box36647_12_gram535_left : Option (Grid 11) := box36647_12_gram535_leftRows.map Grid.ofRows
private theorem box36647_12_gram535_left_eq : splitChild? row36647Orientation.signs box36647_12_gram485_right 0 0 4 6 (-174951694146126) false = box36647_12_gram535_left := by decide +kernel

private def box36647_12_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram485_right 0 0 4 6 (-174951694146126) true).map Grid.toRows)
private def box36647_12_gram535_right : Option (Grid 11) := box36647_12_gram535_rightRows.map Grid.ofRows
private theorem box36647_12_gram535_right_eq : splitChild? row36647Orientation.signs box36647_12_gram485_right 0 0 4 6 (-174951694146126) true = box36647_12_gram535_right := by decide +kernel

private def box36647_12_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram535_left.bind (run row36647Orientation.signs 4 0xa96482a6a4968694))).map Grid.toRows)
private def box36647_12_gram536_run0 : Option (Grid 11) := box36647_12_gram536_run0Rows.map Grid.ofRows
private theorem box36647_12_gram536_run0_eq : (box36647_12_gram535_left.bind (run row36647Orientation.signs 4 0xa96482a6a4968694)) = box36647_12_gram536_run0 := by decide +kernel

private theorem box36647_12_gram536_run : box36647_12_gram535_left.bind (run row36647Orientation.signs 4 0xa96482a6a4968694) = box36647_12_gram536_run0 :=
  box36647_12_gram536_run0_eq

private def box36647_12_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram536_run0 0 0 4 5 (38253123114217) false).map Grid.toRows)
private def box36647_12_gram536_left : Option (Grid 11) := box36647_12_gram536_leftRows.map Grid.ofRows
private theorem box36647_12_gram536_left_eq : splitChild? row36647Orientation.signs box36647_12_gram536_run0 0 0 4 5 (38253123114217) false = box36647_12_gram536_left := by decide +kernel

private def box36647_12_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram536_run0 0 0 4 5 (38253123114217) true).map Grid.toRows)
private def box36647_12_gram536_right : Option (Grid 11) := box36647_12_gram536_rightRows.map Grid.ofRows
private theorem box36647_12_gram536_right_eq : splitChild? row36647Orientation.signs box36647_12_gram536_run0 0 0 4 5 (38253123114217) true = box36647_12_gram536_right := by decide +kernel

private def box36647_12_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram536_left.bind (run row36647Orientation.signs 2 0x90419154))).map Grid.toRows)
private def box36647_12_gram537_run0 : Option (Grid 11) := box36647_12_gram537_run0Rows.map Grid.ofRows
private theorem box36647_12_gram537_run0_eq : (box36647_12_gram536_left.bind (run row36647Orientation.signs 2 0x90419154)) = box36647_12_gram537_run0 := by decide +kernel

private theorem box36647_12_gram537_run : box36647_12_gram536_left.bind (run row36647Orientation.signs 2 0x90419154) = box36647_12_gram537_run0 :=
  box36647_12_gram537_run0_eq

private def box36647_12_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram537_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram537_left : Option (Grid 11) := box36647_12_gram537_leftRows.map Grid.ofRows
private theorem box36647_12_gram537_left_eq : splitChild? row36647Orientation.signs box36647_12_gram537_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram537_left := by decide +kernel

private def box36647_12_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram537_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram537_right : Option (Grid 11) := box36647_12_gram537_rightRows.map Grid.ofRows
private theorem box36647_12_gram537_right_eq : splitChild? row36647Orientation.signs box36647_12_gram537_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram537_right := by decide +kernel

private def box36647_12_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram537_left.bind (run row36647Orientation.signs 8 0x92a1425121a9a96161949154986495648654))).map Grid.toRows)
private def box36647_12_gram538_run0 : Option (Grid 11) := box36647_12_gram538_run0Rows.map Grid.ofRows
private theorem box36647_12_gram538_run0_eq : (box36647_12_gram537_left.bind (run row36647Orientation.signs 8 0x92a1425121a9a96161949154986495648654)) = box36647_12_gram538_run0 := by decide +kernel

private def box36647_12_gram538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram538_run0.bind (run row36647Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box36647_12_gram538_run8 : Option (Grid 11) := box36647_12_gram538_run8Rows.map Grid.ofRows
private theorem box36647_12_gram538_run8_eq : (box36647_12_gram538_run0.bind (run row36647Orientation.signs 1 0x92a1)) = box36647_12_gram538_run8 := by decide +kernel

private theorem box36647_12_gram538_run : box36647_12_gram537_left.bind (run row36647Orientation.signs 9 0x92a1425121a9a96161949154986495648654) = box36647_12_gram538_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x92a1425121a9a96161949154986495648654 box36647_12_gram538_run0_eq (box36647_12_gram538_run8_eq)

private def box36647_12_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram538_run8 0 0 5 6 (162524551325042) false).map Grid.toRows)
private def box36647_12_gram538_left : Option (Grid 11) := box36647_12_gram538_leftRows.map Grid.ofRows
private theorem box36647_12_gram538_left_eq : splitChild? row36647Orientation.signs box36647_12_gram538_run8 0 0 5 6 (162524551325042) false = box36647_12_gram538_left := by decide +kernel

private def box36647_12_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram538_run8 0 0 5 6 (162524551325042) true).map Grid.toRows)
private def box36647_12_gram538_right : Option (Grid 11) := box36647_12_gram538_rightRows.map Grid.ofRows
private theorem box36647_12_gram538_right_eq : splitChild? row36647Orientation.signs box36647_12_gram538_run8 0 0 5 6 (162524551325042) true = box36647_12_gram538_right := by decide +kernel

private def box36647_12_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram538_left.bind (run row36647Orientation.signs 8 0x85a64296925442969254a9614296a26521656154))).map Grid.toRows)
private def box36647_12_gram539_run0 : Option (Grid 11) := box36647_12_gram539_run0Rows.map Grid.ofRows
private theorem box36647_12_gram539_run0_eq : (box36647_12_gram538_left.bind (run row36647Orientation.signs 8 0x85a64296925442969254a9614296a26521656154)) = box36647_12_gram539_run0 := by decide +kernel

private def box36647_12_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram539_run0.bind (run row36647Orientation.signs 2 0x85a64296))).map Grid.toRows)
private def box36647_12_gram539_run8 : Option (Grid 11) := box36647_12_gram539_run8Rows.map Grid.ofRows
private theorem box36647_12_gram539_run8_eq : (box36647_12_gram539_run0.bind (run row36647Orientation.signs 2 0x85a64296)) = box36647_12_gram539_run8 := by decide +kernel

private theorem box36647_12_gram539_run : box36647_12_gram538_left.bind (run row36647Orientation.signs 10 0x85a64296925442969254a9614296a26521656154) = box36647_12_gram539_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a64296925442969254a9614296a26521656154 box36647_12_gram539_run0_eq (box36647_12_gram539_run8_eq)

private def box36647_12_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram539_run8 0 0 4 5 (32039551703676) false).map Grid.toRows)
private def box36647_12_gram539_left : Option (Grid 11) := box36647_12_gram539_leftRows.map Grid.ofRows
private theorem box36647_12_gram539_left_eq : splitChild? row36647Orientation.signs box36647_12_gram539_run8 0 0 4 5 (32039551703676) false = box36647_12_gram539_left := by decide +kernel

private def box36647_12_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram539_run8 0 0 4 5 (32039551703676) true).map Grid.toRows)
private def box36647_12_gram539_right : Option (Grid 11) := box36647_12_gram539_rightRows.map Grid.ofRows
private theorem box36647_12_gram539_right_eq : splitChild? row36647Orientation.signs box36647_12_gram539_run8 0 0 4 5 (32039551703676) true = box36647_12_gram539_right := by decide +kernel

private def box36647_12_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram539_left.bind (run row36647Orientation.signs 8 0x50845082405250424081854180418120821082a942965084985492548154408140518041502185a981542154a9614051502185a981a9429661949854925491542154a96185a942962165619495649254915461544251))).map Grid.toRows)
private def box36647_12_gram540_run0 : Option (Grid 11) := box36647_12_gram540_run0Rows.map Grid.ofRows
private theorem box36647_12_gram540_run0_eq : (box36647_12_gram539_left.bind (run row36647Orientation.signs 8 0x50845082405250424081854180418120821082a942965084985492548154408140518041502185a981542154a9614051502185a981a9429661949854925491542154a96185a942962165619495649254915461544251)) = box36647_12_gram540_run0 := by decide +kernel

private def box36647_12_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram540_run0.bind (run row36647Orientation.signs 8 0x50845082405250424081854180418120821082a942965084985492548154408140518041502185a981542154a9614051502185a981a9429661949854925491542154a96185a9))).map Grid.toRows)
private def box36647_12_gram540_run8 : Option (Grid 11) := box36647_12_gram540_run8Rows.map Grid.ofRows
private theorem box36647_12_gram540_run8_eq : (box36647_12_gram540_run0.bind (run row36647Orientation.signs 8 0x50845082405250424081854180418120821082a942965084985492548154408140518041502185a981542154a9614051502185a981a9429661949854925491542154a96185a9)) = box36647_12_gram540_run8 := by decide +kernel

private def box36647_12_gram540_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram540_run8.bind (run row36647Orientation.signs 8 0x50845082405250424081854180418120821082a942965084985492548154408140518041502185a981542154a9614051502185a981a9))).map Grid.toRows)
private def box36647_12_gram540_run16 : Option (Grid 11) := box36647_12_gram540_run16Rows.map Grid.ofRows
private theorem box36647_12_gram540_run16_eq : (box36647_12_gram540_run8.bind (run row36647Orientation.signs 8 0x50845082405250424081854180418120821082a942965084985492548154408140518041502185a981542154a9614051502185a981a9)) = box36647_12_gram540_run16 := by decide +kernel

private def box36647_12_gram540_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram540_run16.bind (run row36647Orientation.signs 8 0x50845082405250424081854180418120821082a9429650849854925481544081405180415021))).map Grid.toRows)
private def box36647_12_gram540_run24 : Option (Grid 11) := box36647_12_gram540_run24Rows.map Grid.ofRows
private theorem box36647_12_gram540_run24_eq : (box36647_12_gram540_run16.bind (run row36647Orientation.signs 8 0x50845082405250424081854180418120821082a9429650849854925481544081405180415021)) = box36647_12_gram540_run24 := by decide +kernel

private def box36647_12_gram540_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram540_run24.bind (run row36647Orientation.signs 8 0x50845082405250424081854180418120821082a94296))).map Grid.toRows)
private def box36647_12_gram540_run32 : Option (Grid 11) := box36647_12_gram540_run32Rows.map Grid.ofRows
private theorem box36647_12_gram540_run32_eq : (box36647_12_gram540_run24.bind (run row36647Orientation.signs 8 0x50845082405250424081854180418120821082a94296)) = box36647_12_gram540_run32 := by decide +kernel

private def box36647_12_gram540_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram540_run32.bind (run row36647Orientation.signs 3 0x508450824052))).map Grid.toRows)
private def box36647_12_gram540_run40 : Option (Grid 11) := box36647_12_gram540_run40Rows.map Grid.ofRows
private theorem box36647_12_gram540_run40_eq : (box36647_12_gram540_run32.bind (run row36647Orientation.signs 3 0x508450824052)) = box36647_12_gram540_run40 := by decide +kernel

private theorem box36647_12_gram540_run : box36647_12_gram539_left.bind (run row36647Orientation.signs 43 0x50845082405250424081854180418120821082a942965084985492548154408140518041502185a981542154a9614051502185a981a9429661949854925491542154a96185a942962165619495649254915461544251) = box36647_12_gram540_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x50845082405250424081854180418120821082a942965084985492548154408140518041502185a981542154a9614051502185a981a9429661949854925491542154a96185a942962165619495649254915461544251 box36647_12_gram540_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x50845082405250424081854180418120821082a942965084985492548154408140518041502185a981542154a9614051502185a981a9429661949854925491542154a96185a9 box36647_12_gram540_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x50845082405250424081854180418120821082a942965084985492548154408140518041502185a981542154a9614051502185a981a9 box36647_12_gram540_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x50845082405250424081854180418120821082a9429650849854925481544081405180415021 box36647_12_gram540_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x50845082405250424081854180418120821082a94296 box36647_12_gram540_run32_eq (box36647_12_gram540_run40_eq)))))

def box36647_12_gram540 : Tree 11 := .close 43 0x50845082405250424081854180418120821082a942965084985492548154408140518041502185a981542154a9614051502185a981a9429661949854925491542154a96185a942962165619495649254915461544251
private theorem box36647_12_gram540_checked : box36647_12_gram540.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram539_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram540_run (by decide +kernel)

private def box36647_12_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram539_right.bind (run row36647Orientation.signs 8 0x40a8a065a08450845082605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a94296619498549254915481542154a961405185a981a94296a465619495649854925491546154a4524251))).map Grid.toRows)
private def box36647_12_gram541_run0 : Option (Grid 11) := box36647_12_gram541_run0Rows.map Grid.ofRows
private theorem box36647_12_gram541_run0_eq : (box36647_12_gram539_right.bind (run row36647Orientation.signs 8 0x40a8a065a08450845082605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a94296619498549254915481542154a961405185a981a94296a465619495649854925491546154a4524251)) = box36647_12_gram541_run0 := by decide +kernel

private def box36647_12_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram541_run0.bind (run row36647Orientation.signs 8 0x40a8a065a08450845082605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a94296619498549254915481542154a961405185a981a94296a465))).map Grid.toRows)
private def box36647_12_gram541_run8 : Option (Grid 11) := box36647_12_gram541_run8Rows.map Grid.ofRows
private theorem box36647_12_gram541_run8_eq : (box36647_12_gram541_run0.bind (run row36647Orientation.signs 8 0x40a8a065a08450845082605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a94296619498549254915481542154a961405185a981a94296a465)) = box36647_12_gram541_run8 := by decide +kernel

private def box36647_12_gram541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram541_run8.bind (run row36647Orientation.signs 8 0x40a8a065a08450845082605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a942966194985492549154))).map Grid.toRows)
private def box36647_12_gram541_run16 : Option (Grid 11) := box36647_12_gram541_run16Rows.map Grid.ofRows
private theorem box36647_12_gram541_run16_eq : (box36647_12_gram541_run8.bind (run row36647Orientation.signs 8 0x40a8a065a08450845082605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a942966194985492549154)) = box36647_12_gram541_run16 := by decide +kernel

private def box36647_12_gram541_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram541_run16.bind (run row36647Orientation.signs 8 0x40a8a065a08450845082605250424081405150218120821085a982a9508498548154215480544081a9614051))).map Grid.toRows)
private def box36647_12_gram541_run24 : Option (Grid 11) := box36647_12_gram541_run24Rows.map Grid.ofRows
private theorem box36647_12_gram541_run24_eq : (box36647_12_gram541_run16.bind (run row36647Orientation.signs 8 0x40a8a065a08450845082605250424081405150218120821085a982a9508498548154215480544081a9614051)) = box36647_12_gram541_run24 := by decide +kernel

private def box36647_12_gram541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram541_run24.bind (run row36647Orientation.signs 8 0x40a8a065a08450845082605250424081405150218120821085a982a9))).map Grid.toRows)
private def box36647_12_gram541_run32 : Option (Grid 11) := box36647_12_gram541_run32Rows.map Grid.ofRows
private theorem box36647_12_gram541_run32_eq : (box36647_12_gram541_run24.bind (run row36647Orientation.signs 8 0x40a8a065a08450845082605250424081405150218120821085a982a9)) = box36647_12_gram541_run32 := by decide +kernel

private def box36647_12_gram541_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram541_run32.bind (run row36647Orientation.signs 6 0x40a8a065a084508450826052))).map Grid.toRows)
private def box36647_12_gram541_run40 : Option (Grid 11) := box36647_12_gram541_run40Rows.map Grid.ofRows
private theorem box36647_12_gram541_run40_eq : (box36647_12_gram541_run32.bind (run row36647Orientation.signs 6 0x40a8a065a084508450826052)) = box36647_12_gram541_run40 := by decide +kernel

private theorem box36647_12_gram541_run : box36647_12_gram539_right.bind (run row36647Orientation.signs 46 0x40a8a065a08450845082605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a94296619498549254915481542154a961405185a981a94296a465619495649854925491546154a4524251) = box36647_12_gram541_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x40a8a065a08450845082605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a94296619498549254915481542154a961405185a981a94296a465619495649854925491546154a4524251 box36647_12_gram541_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x40a8a065a08450845082605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a94296619498549254915481542154a961405185a981a94296a465 box36647_12_gram541_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x40a8a065a08450845082605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a942966194985492549154 box36647_12_gram541_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x40a8a065a08450845082605250424081405150218120821085a982a9508498548154215480544081a9614051 box36647_12_gram541_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x40a8a065a08450845082605250424081405150218120821085a982a9 box36647_12_gram541_run32_eq (box36647_12_gram541_run40_eq)))))

def box36647_12_gram541 : Tree 11 := .close 46 0x40a8a065a08450845082605250424081405150218120821085a982a9508498548154215480544081a96140518041502185a94296619498549254915481542154a961405185a981a94296a465619495649854925491546154a4524251
private theorem box36647_12_gram541_checked : box36647_12_gram541.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram539_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram541_run (by decide +kernel)

def box36647_12_gram539 : Tree 11 := .split 10 0x85a64296925442969254a9614296a26521656154 4 5 (32039551703676) box36647_12_gram540 box36647_12_gram541
private theorem box36647_12_gram539_checked : box36647_12_gram539.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram538_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram539_run box36647_12_gram539_left_eq box36647_12_gram539_right_eq box36647_12_gram540_checked box36647_12_gram541_checked

private def box36647_12_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram538_right.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154805450626052a96150614051804185a97496429681957694619498549254915450626052a9615061405185a985a6749642967465a26542659564615450626052))).map Grid.toRows)
private def box36647_12_gram542_run0 : Option (Grid 11) := box36647_12_gram542_run0Rows.map Grid.ofRows
private theorem box36647_12_gram542_run0_eq : (box36647_12_gram538_right.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154805450626052a96150614051804185a97496429681957694619498549254915450626052a9615061405185a985a6749642967465a26542659564615450626052)) = box36647_12_gram542_run0 := by decide +kernel

private def box36647_12_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram542_run0.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154805450626052a96150614051804185a97496429681957694619498549254915450626052a9615061405185a985a67496))).map Grid.toRows)
private def box36647_12_gram542_run8 : Option (Grid 11) := box36647_12_gram542_run8Rows.map Grid.ofRows
private theorem box36647_12_gram542_run8_eq : (box36647_12_gram542_run0.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154805450626052a96150614051804185a97496429681957694619498549254915450626052a9615061405185a985a67496)) = box36647_12_gram542_run8 := by decide +kernel

private def box36647_12_gram542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram542_run8.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154805450626052a96150614051804185a974964296819576946194985492549154))).map Grid.toRows)
private def box36647_12_gram542_run16 : Option (Grid 11) := box36647_12_gram542_run16Rows.map Grid.ofRows
private theorem box36647_12_gram542_run16_eq : (box36647_12_gram542_run8.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154805450626052a96150614051804185a974964296819576946194985492549154)) = box36647_12_gram542_run16 := by decide +kernel

private def box36647_12_gram542_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram542_run16.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154805450626052a96150614051804185a9))).map Grid.toRows)
private def box36647_12_gram542_run24 : Option (Grid 11) := box36647_12_gram542_run24Rows.map Grid.ofRows
private theorem box36647_12_gram542_run24_eq : (box36647_12_gram542_run16.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154805450626052a96150614051804185a9)) = box36647_12_gram542_run24 := by decide +kernel

private def box36647_12_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram542_run24.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154))).map Grid.toRows)
private def box36647_12_gram542_run32 : Option (Grid 11) := box36647_12_gram542_run32Rows.map Grid.ofRows
private theorem box36647_12_gram542_run32_eq : (box36647_12_gram542_run24.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154)) = box36647_12_gram542_run32 := by decide +kernel

private def box36647_12_gram542_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram542_run32.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a9))).map Grid.toRows)
private def box36647_12_gram542_run40 : Option (Grid 11) := box36647_12_gram542_run40Rows.map Grid.ofRows
private theorem box36647_12_gram542_run40_eq : (box36647_12_gram542_run32.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a9)) = box36647_12_gram542_run40 := by decide +kernel

private def box36647_12_gram542_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram542_run40.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a942969276769450849854))).map Grid.toRows)
private def box36647_12_gram542_run48 : Option (Grid 11) := box36647_12_gram542_run48Rows.map Grid.ofRows
private theorem box36647_12_gram542_run48_eq : (box36647_12_gram542_run40.bind (run row36647Orientation.signs 8 0x408280524052504240818120821082a942969276769450849854)) = box36647_12_gram542_run48 := by decide +kernel

private def box36647_12_gram542_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram542_run48.bind (run row36647Orientation.signs 5 0x40828052405250424081))).map Grid.toRows)
private def box36647_12_gram542_run56 : Option (Grid 11) := box36647_12_gram542_run56Rows.map Grid.ofRows
private theorem box36647_12_gram542_run56_eq : (box36647_12_gram542_run48.bind (run row36647Orientation.signs 5 0x40828052405250424081)) = box36647_12_gram542_run56 := by decide +kernel

private theorem box36647_12_gram542_run : box36647_12_gram538_right.bind (run row36647Orientation.signs 61 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154805450626052a96150614051804185a97496429681957694619498549254915450626052a9615061405185a985a6749642967465a26542659564615450626052) = box36647_12_gram542_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154805450626052a96150614051804185a97496429681957694619498549254915450626052a9615061405185a985a6749642967465a26542659564615450626052 box36647_12_gram542_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154805450626052a96150614051804185a97496429681957694619498549254915450626052a9615061405185a985a67496 box36647_12_gram542_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154805450626052a96150614051804185a974964296819576946194985492549154 box36647_12_gram542_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154805450626052a96150614051804185a9 box36647_12_gram542_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154 box36647_12_gram542_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a9 box36647_12_gram542_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x408280524052504240818120821082a942969276769450849854 box36647_12_gram542_run48_eq (box36647_12_gram542_run56_eq)))))))

def box36647_12_gram542 : Tree 11 := .close 61 0x408280524052504240818120821082a942969276769450849854925481548054408140518120821085a982a97496429692767694985492548154805450626052a96150614051804185a97496429681957694619498549254915450626052a9615061405185a985a6749642967465a26542659564615450626052
private theorem box36647_12_gram542_checked : box36647_12_gram542.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram538_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram542_run (by decide +kernel)

def box36647_12_gram538 : Tree 11 := .split 9 0x92a1425121a9a96161949154986495648654 5 6 (162524551325042) box36647_12_gram539 box36647_12_gram542
private theorem box36647_12_gram538_checked : box36647_12_gram538.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram537_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram538_run box36647_12_gram538_left_eq box36647_12_gram538_right_eq box36647_12_gram539_checked box36647_12_gram542_checked

private def box36647_12_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram537_right.bind (run row36647Orientation.signs 8 0x4296925442969254425142966194915492a6a96498649564))).map Grid.toRows)
private def box36647_12_gram543_run0 : Option (Grid 11) := box36647_12_gram543_run0Rows.map Grid.ofRows
private theorem box36647_12_gram543_run0_eq : (box36647_12_gram537_right.bind (run row36647Orientation.signs 8 0x4296925442969254425142966194915492a6a96498649564)) = box36647_12_gram543_run0 := by decide +kernel

private def box36647_12_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram543_run0.bind (run row36647Orientation.signs 4 0x4296925442969254))).map Grid.toRows)
private def box36647_12_gram543_run8 : Option (Grid 11) := box36647_12_gram543_run8Rows.map Grid.ofRows
private theorem box36647_12_gram543_run8_eq : (box36647_12_gram543_run0.bind (run row36647Orientation.signs 4 0x4296925442969254)) = box36647_12_gram543_run8 := by decide +kernel

private theorem box36647_12_gram543_run : box36647_12_gram537_right.bind (run row36647Orientation.signs 12 0x4296925442969254425142966194915492a6a96498649564) = box36647_12_gram543_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x4296925442969254425142966194915492a6a96498649564 box36647_12_gram543_run0_eq (box36647_12_gram543_run8_eq)

private def box36647_12_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram543_run8 0 0 5 6 (162524551325042) false).map Grid.toRows)
private def box36647_12_gram543_left : Option (Grid 11) := box36647_12_gram543_leftRows.map Grid.ofRows
private theorem box36647_12_gram543_left_eq : splitChild? row36647Orientation.signs box36647_12_gram543_run8 0 0 5 6 (162524551325042) false = box36647_12_gram543_left := by decide +kernel

private def box36647_12_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram543_run8 0 0 5 6 (162524551325042) true).map Grid.toRows)
private def box36647_12_gram543_right : Option (Grid 11) := box36647_12_gram543_rightRows.map Grid.ofRows
private theorem box36647_12_gram543_right_eq : splitChild? row36647Orientation.signs box36647_12_gram543_run8 0 0 5 6 (162524551325042) true = box36647_12_gram543_right := by decide +kernel

private def box36647_12_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram543_left.bind (run row36647Orientation.signs 8 0x82a998548054823085a998546052a9615061804185a981a998546152a9614051502185a99854215485a6216586a4a964a4526152a052425121a6a465a2654265))).map Grid.toRows)
private def box36647_12_gram544_run0 : Option (Grid 11) := box36647_12_gram544_run0Rows.map Grid.ofRows
private theorem box36647_12_gram544_run0_eq : (box36647_12_gram543_left.bind (run row36647Orientation.signs 8 0x82a998548054823085a998546052a9615061804185a981a998546152a9614051502185a99854215485a6216586a4a964a4526152a052425121a6a465a2654265)) = box36647_12_gram544_run0 := by decide +kernel

private def box36647_12_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram544_run0.bind (run row36647Orientation.signs 8 0x82a998548054823085a998546052a9615061804185a981a998546152a9614051502185a99854215485a6216586a4a964))).map Grid.toRows)
private def box36647_12_gram544_run8 : Option (Grid 11) := box36647_12_gram544_run8Rows.map Grid.ofRows
private theorem box36647_12_gram544_run8_eq : (box36647_12_gram544_run0.bind (run row36647Orientation.signs 8 0x82a998548054823085a998546052a9615061804185a981a998546152a9614051502185a99854215485a6216586a4a964)) = box36647_12_gram544_run8 := by decide +kernel

private def box36647_12_gram544_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram544_run8.bind (run row36647Orientation.signs 8 0x82a998548054823085a998546052a9615061804185a981a998546152a9614051))).map Grid.toRows)
private def box36647_12_gram544_run16 : Option (Grid 11) := box36647_12_gram544_run16Rows.map Grid.ofRows
private theorem box36647_12_gram544_run16_eq : (box36647_12_gram544_run8.bind (run row36647Orientation.signs 8 0x82a998548054823085a998546052a9615061804185a981a998546152a9614051)) = box36647_12_gram544_run16 := by decide +kernel

private def box36647_12_gram544_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram544_run16.bind (run row36647Orientation.signs 8 0x82a998548054823085a998546052a961))).map Grid.toRows)
private def box36647_12_gram544_run24 : Option (Grid 11) := box36647_12_gram544_run24Rows.map Grid.ofRows
private theorem box36647_12_gram544_run24_eq : (box36647_12_gram544_run16.bind (run row36647Orientation.signs 8 0x82a998548054823085a998546052a961)) = box36647_12_gram544_run24 := by decide +kernel

private theorem box36647_12_gram544_run : box36647_12_gram543_left.bind (run row36647Orientation.signs 32 0x82a998548054823085a998546052a9615061804185a981a998546152a9614051502185a99854215485a6216586a4a964a4526152a052425121a6a465a2654265) = box36647_12_gram544_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x82a998548054823085a998546052a9615061804185a981a998546152a9614051502185a99854215485a6216586a4a964a4526152a052425121a6a465a2654265 box36647_12_gram544_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x82a998548054823085a998546052a9615061804185a981a998546152a9614051502185a99854215485a6216586a4a964 box36647_12_gram544_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x82a998548054823085a998546052a9615061804185a981a998546152a9614051 box36647_12_gram544_run16_eq (box36647_12_gram544_run24_eq)))

private def box36647_12_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram544_run24 0 0 4 6 (-181165265556668) false).map Grid.toRows)
private def box36647_12_gram544_left : Option (Grid 11) := box36647_12_gram544_leftRows.map Grid.ofRows
private theorem box36647_12_gram544_left_eq : splitChild? row36647Orientation.signs box36647_12_gram544_run24 0 0 4 6 (-181165265556668) false = box36647_12_gram544_left := by decide +kernel

private def box36647_12_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram544_run24 0 0 4 6 (-181165265556668) true).map Grid.toRows)
private def box36647_12_gram544_right : Option (Grid 11) := box36647_12_gram544_rightRows.map Grid.ofRows
private theorem box36647_12_gram544_right_eq : splitChild? row36647Orientation.signs box36647_12_gram544_run24 0 0 4 6 (-181165265556668) true = box36647_12_gram544_right := by decide +kernel

private def box36647_12_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram544_left.bind (run row36647Orientation.signs 8 0x542040a8a49842964085508450424081a961a06140518041812085a982a99854925491546052a96150618041812085a981a9a16595646154))).map Grid.toRows)
private def box36647_12_gram545_run0 : Option (Grid 11) := box36647_12_gram545_run0Rows.map Grid.ofRows
private theorem box36647_12_gram545_run0_eq : (box36647_12_gram544_left.bind (run row36647Orientation.signs 8 0x542040a8a49842964085508450424081a961a06140518041812085a982a99854925491546052a96150618041812085a981a9a16595646154)) = box36647_12_gram545_run0 := by decide +kernel

private def box36647_12_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram545_run0.bind (run row36647Orientation.signs 8 0x542040a8a49842964085508450424081a961a06140518041812085a982a99854925491546052a961))).map Grid.toRows)
private def box36647_12_gram545_run8 : Option (Grid 11) := box36647_12_gram545_run8Rows.map Grid.ofRows
private theorem box36647_12_gram545_run8_eq : (box36647_12_gram545_run0.bind (run row36647Orientation.signs 8 0x542040a8a49842964085508450424081a961a06140518041812085a982a99854925491546052a961)) = box36647_12_gram545_run8 := by decide +kernel

private def box36647_12_gram545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram545_run8.bind (run row36647Orientation.signs 8 0x542040a8a49842964085508450424081a961a06140518041))).map Grid.toRows)
private def box36647_12_gram545_run16 : Option (Grid 11) := box36647_12_gram545_run16Rows.map Grid.ofRows
private theorem box36647_12_gram545_run16_eq : (box36647_12_gram545_run8.bind (run row36647Orientation.signs 8 0x542040a8a49842964085508450424081a961a06140518041)) = box36647_12_gram545_run16 := by decide +kernel

private def box36647_12_gram545_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram545_run16.bind (run row36647Orientation.signs 4 0x542040a8a4984296))).map Grid.toRows)
private def box36647_12_gram545_run24 : Option (Grid 11) := box36647_12_gram545_run24Rows.map Grid.ofRows
private theorem box36647_12_gram545_run24_eq : (box36647_12_gram545_run16.bind (run row36647Orientation.signs 4 0x542040a8a4984296)) = box36647_12_gram545_run24 := by decide +kernel

private theorem box36647_12_gram545_run : box36647_12_gram544_left.bind (run row36647Orientation.signs 28 0x542040a8a49842964085508450424081a961a06140518041812085a982a99854925491546052a96150618041812085a981a9a16595646154) = box36647_12_gram545_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x542040a8a49842964085508450424081a961a06140518041812085a982a99854925491546052a96150618041812085a981a9a16595646154 box36647_12_gram545_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x542040a8a49842964085508450424081a961a06140518041812085a982a99854925491546052a961 box36647_12_gram545_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x542040a8a49842964085508450424081a961a06140518041 box36647_12_gram545_run16_eq (box36647_12_gram545_run24_eq)))

def box36647_12_gram545 : Tree 11 := .close 28 0x542040a8a49842964085508450424081a961a06140518041812085a982a99854925491546052a96150618041812085a981a9a16595646154
private theorem box36647_12_gram545_checked : box36647_12_gram545.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram544_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram545_run (by decide +kernel)

private def box36647_12_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram544_right.bind (run row36647Orientation.signs 8 0x40a8408550424081a06140518041812082a9985480415021812085a981a94265a16521658065956486546154))).map Grid.toRows)
private def box36647_12_gram546_run0 : Option (Grid 11) := box36647_12_gram546_run0Rows.map Grid.ofRows
private theorem box36647_12_gram546_run0_eq : (box36647_12_gram544_right.bind (run row36647Orientation.signs 8 0x40a8408550424081a06140518041812082a9985480415021812085a981a94265a16521658065956486546154)) = box36647_12_gram546_run0 := by decide +kernel

private def box36647_12_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram546_run0.bind (run row36647Orientation.signs 8 0x40a8408550424081a06140518041812082a9985480415021812085a9))).map Grid.toRows)
private def box36647_12_gram546_run8 : Option (Grid 11) := box36647_12_gram546_run8Rows.map Grid.ofRows
private theorem box36647_12_gram546_run8_eq : (box36647_12_gram546_run0.bind (run row36647Orientation.signs 8 0x40a8408550424081a06140518041812082a9985480415021812085a9)) = box36647_12_gram546_run8 := by decide +kernel

private def box36647_12_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram546_run8.bind (run row36647Orientation.signs 6 0x40a8408550424081a0614051))).map Grid.toRows)
private def box36647_12_gram546_run16 : Option (Grid 11) := box36647_12_gram546_run16Rows.map Grid.ofRows
private theorem box36647_12_gram546_run16_eq : (box36647_12_gram546_run8.bind (run row36647Orientation.signs 6 0x40a8408550424081a0614051)) = box36647_12_gram546_run16 := by decide +kernel

private theorem box36647_12_gram546_run : box36647_12_gram544_right.bind (run row36647Orientation.signs 22 0x40a8408550424081a06140518041812082a9985480415021812085a981a94265a16521658065956486546154) = box36647_12_gram546_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x40a8408550424081a06140518041812082a9985480415021812085a981a94265a16521658065956486546154 box36647_12_gram546_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x40a8408550424081a06140518041812082a9985480415021812085a9 box36647_12_gram546_run8_eq (box36647_12_gram546_run16_eq))

def box36647_12_gram546 : Tree 11 := .close 22 0x40a8408550424081a06140518041812082a9985480415021812085a981a94265a16521658065956486546154
private theorem box36647_12_gram546_checked : box36647_12_gram546.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram544_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram546_run (by decide +kernel)

def box36647_12_gram544 : Tree 11 := .split 32 0x82a998548054823085a998546052a9615061804185a981a998546152a9614051502185a99854215485a6216586a4a964a4526152a052425121a6a465a2654265 4 6 (-181165265556668) box36647_12_gram545 box36647_12_gram546
private theorem box36647_12_gram544_checked : box36647_12_gram544.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram543_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram544_run box36647_12_gram544_left_eq box36647_12_gram544_right_eq box36647_12_gram545_checked box36647_12_gram546_checked

private def box36647_12_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram543_right.bind (run row36647Orientation.signs 8 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a9614051a0215021823085a921546152a96142962165985492546152a052425185a921a985a642966194a9649254915442514296927621a5a465a265956492547652))).map Grid.toRows)
private def box36647_12_gram547_run0 : Option (Grid 11) := box36647_12_gram547_run0Rows.map Grid.ofRows
private theorem box36647_12_gram547_run0_eq : (box36647_12_gram543_right.bind (run row36647Orientation.signs 8 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a9614051a0215021823085a921546152a96142962165985492546152a052425185a921a985a642966194a9649254915442514296927621a5a465a265956492547652)) = box36647_12_gram547_run0 := by decide +kernel

private def box36647_12_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram547_run0.bind (run row36647Orientation.signs 8 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a9614051a0215021823085a921546152a96142962165985492546152a052425185a921a985a642966194a964925491544251))).map Grid.toRows)
private def box36647_12_gram547_run8 : Option (Grid 11) := box36647_12_gram547_run8Rows.map Grid.ofRows
private theorem box36647_12_gram547_run8_eq : (box36647_12_gram547_run0.bind (run row36647Orientation.signs 8 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a9614051a0215021823085a921546152a96142962165985492546152a052425185a921a985a642966194a964925491544251)) = box36647_12_gram547_run8 := by decide +kernel

private def box36647_12_gram547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram547_run8.bind (run row36647Orientation.signs 8 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a9614051a0215021823085a921546152a96142962165985492546152a052425185a9))).map Grid.toRows)
private def box36647_12_gram547_run16 : Option (Grid 11) := box36647_12_gram547_run16Rows.map Grid.ofRows
private theorem box36647_12_gram547_run16_eq : (box36647_12_gram547_run8.bind (run row36647Orientation.signs 8 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a9614051a0215021823085a921546152a96142962165985492546152a052425185a9)) = box36647_12_gram547_run16 := by decide +kernel

private def box36647_12_gram547_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram547_run16.bind (run row36647Orientation.signs 8 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a9614051a0215021823085a921546152a961))).map Grid.toRows)
private def box36647_12_gram547_run24 : Option (Grid 11) := box36647_12_gram547_run24Rows.map Grid.ofRows
private theorem box36647_12_gram547_run24_eq : (box36647_12_gram547_run16.bind (run row36647Orientation.signs 8 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a9614051a0215021823085a921546152a961)) = box36647_12_gram547_run24 := by decide +kernel

private def box36647_12_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram547_run24.bind (run row36647Orientation.signs 8 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a961))).map Grid.toRows)
private def box36647_12_gram547_run32 : Option (Grid 11) := box36647_12_gram547_run32Rows.map Grid.ofRows
private theorem box36647_12_gram547_run32_eq : (box36647_12_gram547_run24.bind (run row36647Orientation.signs 8 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a961)) = box36647_12_gram547_run32 := by decide +kernel

private def box36647_12_gram547_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram547_run32.bind (run row36647Orientation.signs 8 0x40a8a065a0845084605250424081812085a982a9a96150618041))).map Grid.toRows)
private def box36647_12_gram547_run40 : Option (Grid 11) := box36647_12_gram547_run40Rows.map Grid.ofRows
private theorem box36647_12_gram547_run40_eq : (box36647_12_gram547_run32.bind (run row36647Orientation.signs 8 0x40a8a065a0845084605250424081812085a982a9a96150618041)) = box36647_12_gram547_run40 := by decide +kernel

private def box36647_12_gram547_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram547_run40.bind (run row36647Orientation.signs 5 0x40a8a065a08450846052))).map Grid.toRows)
private def box36647_12_gram547_run48 : Option (Grid 11) := box36647_12_gram547_run48Rows.map Grid.ofRows
private theorem box36647_12_gram547_run48_eq : (box36647_12_gram547_run40.bind (run row36647Orientation.signs 5 0x40a8a065a08450846052)) = box36647_12_gram547_run48 := by decide +kernel

private theorem box36647_12_gram547_run : box36647_12_gram543_right.bind (run row36647Orientation.signs 53 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a9614051a0215021823085a921546152a96142962165985492546152a052425185a921a985a642966194a9649254915442514296927621a5a465a265956492547652) = box36647_12_gram547_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a9614051a0215021823085a921546152a96142962165985492546152a052425185a921a985a642966194a9649254915442514296927621a5a465a265956492547652 box36647_12_gram547_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a9614051a0215021823085a921546152a96142962165985492546152a052425185a921a985a642966194a964925491544251 box36647_12_gram547_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a9614051a0215021823085a921546152a96142962165985492546152a052425185a9 box36647_12_gram547_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a9614051a0215021823085a921546152a961 box36647_12_gram547_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a961 box36647_12_gram547_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x40a8a065a0845084605250424081812085a982a9a96150618041 box36647_12_gram547_run40_eq (box36647_12_gram547_run48_eq))))))

def box36647_12_gram547 : Tree 11 := .close 53 0x40a8a065a0845084605250424081812085a982a9a96150618041812082a9819580959854615290a1a9614051a0215021823085a921546152a96142962165985492546152a052425185a921a985a642966194a9649254915442514296927621a5a465a265956492547652
private theorem box36647_12_gram547_checked : box36647_12_gram547.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram543_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram547_run (by decide +kernel)

def box36647_12_gram543 : Tree 11 := .split 12 0x4296925442969254425142966194915492a6a96498649564 5 6 (162524551325042) box36647_12_gram544 box36647_12_gram547
private theorem box36647_12_gram543_checked : box36647_12_gram543.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram537_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram543_run box36647_12_gram543_left_eq box36647_12_gram543_right_eq box36647_12_gram544_checked box36647_12_gram547_checked

def box36647_12_gram537 : Tree 11 := .split 2 0x90419154 4 6 (-187378836967209) box36647_12_gram538 box36647_12_gram543
private theorem box36647_12_gram537_checked : box36647_12_gram537.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram536_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram537_run box36647_12_gram537_left_eq box36647_12_gram537_right_eq box36647_12_gram538_checked box36647_12_gram543_checked

private def box36647_12_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram536_right.bind (run row36647Orientation.signs 8 0x429692544296925442969254429692544296925442969254429692a16194915495644251))).map Grid.toRows)
private def box36647_12_gram548_run0 : Option (Grid 11) := box36647_12_gram548_run0Rows.map Grid.ofRows
private theorem box36647_12_gram548_run0_eq : (box36647_12_gram536_right.bind (run row36647Orientation.signs 8 0x429692544296925442969254429692544296925442969254429692a16194915495644251)) = box36647_12_gram548_run0 := by decide +kernel

private def box36647_12_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram548_run0.bind (run row36647Orientation.signs 8 0x4296925442969254429692544296925442969254))).map Grid.toRows)
private def box36647_12_gram548_run8 : Option (Grid 11) := box36647_12_gram548_run8Rows.map Grid.ofRows
private theorem box36647_12_gram548_run8_eq : (box36647_12_gram548_run0.bind (run row36647Orientation.signs 8 0x4296925442969254429692544296925442969254)) = box36647_12_gram548_run8 := by decide +kernel

private def box36647_12_gram548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram548_run8.bind (run row36647Orientation.signs 2 0x42969254))).map Grid.toRows)
private def box36647_12_gram548_run16 : Option (Grid 11) := box36647_12_gram548_run16Rows.map Grid.ofRows
private theorem box36647_12_gram548_run16_eq : (box36647_12_gram548_run8.bind (run row36647Orientation.signs 2 0x42969254)) = box36647_12_gram548_run16 := by decide +kernel

private theorem box36647_12_gram548_run : box36647_12_gram536_right.bind (run row36647Orientation.signs 18 0x429692544296925442969254429692544296925442969254429692a16194915495644251) = box36647_12_gram548_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x429692544296925442969254429692544296925442969254429692a16194915495644251 box36647_12_gram548_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x4296925442969254429692544296925442969254 box36647_12_gram548_run8_eq (box36647_12_gram548_run16_eq))

private def box36647_12_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram548_run16 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram548_left : Option (Grid 11) := box36647_12_gram548_leftRows.map Grid.ofRows
private theorem box36647_12_gram548_left_eq : splitChild? row36647Orientation.signs box36647_12_gram548_run16 0 0 4 6 (-187378836967209) false = box36647_12_gram548_left := by decide +kernel

private def box36647_12_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram548_run16 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram548_right : Option (Grid 11) := box36647_12_gram548_rightRows.map Grid.ofRows
private theorem box36647_12_gram548_right_eq : splitChild? row36647Orientation.signs box36647_12_gram548_run16 0 0 4 6 (-187378836967209) true = box36647_12_gram548_right := by decide +kernel

private def box36647_12_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram548_left.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a4526152a96142969276769492542154615285a981a97496429692767694985492542154a961425121a97496429692549154a96185a6429674659564865492546154))).map Grid.toRows)
private def box36647_12_gram549_run0 : Option (Grid 11) := box36647_12_gram549_run0Rows.map Grid.ofRows
private theorem box36647_12_gram549_run0_eq : (box36647_12_gram548_left.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a4526152a96142969276769492542154615285a981a97496429692767694985492542154a961425121a97496429692549154a96185a6429674659564865492546154)) = box36647_12_gram549_run0 := by decide +kernel

private def box36647_12_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram549_run0.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a4526152a96142969276769492542154615285a981a97496429692767694985492542154a961425121a97496429692549154))).map Grid.toRows)
private def box36647_12_gram549_run8 : Option (Grid 11) := box36647_12_gram549_run8Rows.map Grid.ofRows
private theorem box36647_12_gram549_run8_eq : (box36647_12_gram549_run0.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a4526152a96142969276769492542154615285a981a97496429692767694985492542154a961425121a97496429692549154)) = box36647_12_gram549_run8 := by decide +kernel

private def box36647_12_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram549_run8.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a4526152a96142969276769492542154615285a981a9749642969276769498549254))).map Grid.toRows)
private def box36647_12_gram549_run16 : Option (Grid 11) := box36647_12_gram549_run16Rows.map Grid.ofRows
private theorem box36647_12_gram549_run16_eq : (box36647_12_gram549_run8.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a4526152a96142969276769492542154615285a981a9749642969276769498549254)) = box36647_12_gram549_run16 := by decide +kernel

private def box36647_12_gram549_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram549_run16.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a4526152a961429692767694925421546152))).map Grid.toRows)
private def box36647_12_gram549_run24 : Option (Grid 11) := box36647_12_gram549_run24Rows.map Grid.ofRows
private theorem box36647_12_gram549_run24_eq : (box36647_12_gram549_run16.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a4526152a961429692767694925421546152)) = box36647_12_gram549_run24 := by decide +kernel

private def box36647_12_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram549_run24.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a452))).map Grid.toRows)
private def box36647_12_gram549_run32 : Option (Grid 11) := box36647_12_gram549_run32Rows.map Grid.ofRows
private theorem box36647_12_gram549_run32_eq : (box36647_12_gram549_run24.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a452)) = box36647_12_gram549_run32 := by decide +kernel

private def box36647_12_gram549_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram549_run32.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051))).map Grid.toRows)
private def box36647_12_gram549_run40 : Option (Grid 11) := box36647_12_gram549_run40Rows.map Grid.ofRows
private theorem box36647_12_gram549_run40_eq : (box36647_12_gram549_run32.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051)) = box36647_12_gram549_run40 := by decide +kernel

private def box36647_12_gram549_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram549_run40.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a961405180415021))).map Grid.toRows)
private def box36647_12_gram549_run48 : Option (Grid 11) := box36647_12_gram549_run48Rows.map Grid.ofRows
private theorem box36647_12_gram549_run48_eq : (box36647_12_gram549_run40.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a961405180415021)) = box36647_12_gram549_run48 := by decide +kernel

private def box36647_12_gram549_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram549_run48.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a3425042504132404085438250424081804150418210))).map Grid.toRows)
private def box36647_12_gram549_run56 : Option (Grid 11) := box36647_12_gram549_run56Rows.map Grid.ofRows
private theorem box36647_12_gram549_run56_eq : (box36647_12_gram549_run48.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a3425042504132404085438250424081804150418210)) = box36647_12_gram549_run56 := by decide +kernel

private def box36647_12_gram549_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram549_run56.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a34250425041))).map Grid.toRows)
private def box36647_12_gram549_run64 : Option (Grid 11) := box36647_12_gram549_run64Rows.map Grid.ofRows
private theorem box36647_12_gram549_run64_eq : (box36647_12_gram549_run56.bind (run row36647Orientation.signs 8 0x542050a660a54085a065a0836052a34250425041)) = box36647_12_gram549_run64 := by decide +kernel

private def box36647_12_gram549_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram549_run64.bind (run row36647Orientation.signs 2 0x542050a6))).map Grid.toRows)
private def box36647_12_gram549_run72 : Option (Grid 11) := box36647_12_gram549_run72Rows.map Grid.ofRows
private theorem box36647_12_gram549_run72_eq : (box36647_12_gram549_run64.bind (run row36647Orientation.signs 2 0x542050a6)) = box36647_12_gram549_run72 := by decide +kernel

private theorem box36647_12_gram549_run : box36647_12_gram548_left.bind (run row36647Orientation.signs 74 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a4526152a96142969276769492542154615285a981a97496429692767694985492542154a961425121a97496429692549154a96185a6429674659564865492546154) = box36647_12_gram549_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a4526152a96142969276769492542154615285a981a97496429692767694985492542154a961425121a97496429692549154a96185a6429674659564865492546154 box36647_12_gram549_run0_eq (run_from_eq row36647Orientation.signs 8 58 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a4526152a96142969276769492542154615285a981a97496429692767694985492542154a961425121a97496429692549154 box36647_12_gram549_run8_eq (run_from_eq row36647Orientation.signs 8 50 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a4526152a96142969276769492542154615285a981a9749642969276769498549254 box36647_12_gram549_run16_eq (run_from_eq row36647Orientation.signs 8 42 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a4526152a961429692767694925421546152 box36647_12_gram549_run24_eq (run_from_eq row36647Orientation.signs 8 34 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a452 box36647_12_gram549_run32_eq (run_from_eq row36647Orientation.signs 8 26 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051 box36647_12_gram549_run40_eq (run_from_eq row36647Orientation.signs 8 18 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a961405180415021 box36647_12_gram549_run48_eq (run_from_eq row36647Orientation.signs 8 10 0x542050a660a54085a065a0836052a3425042504132404085438250424081804150418210 box36647_12_gram549_run56_eq (run_from_eq row36647Orientation.signs 8 2 0x542050a660a54085a065a0836052a34250425041 box36647_12_gram549_run64_eq (box36647_12_gram549_run72_eq)))))))))

def box36647_12_gram549 : Tree 11 := .close 74 0x542050a660a54085a065a0836052a342504250413240408543825042408180415041821085a982a981544081a96140518041502185a942969254815421546152a9614051502185a942969854925421544372a4526152a96142969276769492542154615285a981a97496429692767694985492542154a961425121a97496429692549154a96185a6429674659564865492546154
private theorem box36647_12_gram549_checked : box36647_12_gram549.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram548_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram549_run (by decide +kernel)

private def box36647_12_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram548_right.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152a96185a94296925421546152a96181a9429698549254825421546152425185a921a9429692548542a961425182a921a94296619492549154a964986495646154))).map Grid.toRows)
private def box36647_12_gram550_run0 : Option (Grid 11) := box36647_12_gram550_run0Rows.map Grid.ofRows
private theorem box36647_12_gram550_run0_eq : (box36647_12_gram548_right.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152a96185a94296925421546152a96181a9429698549254825421546152425185a921a9429692548542a961425182a921a94296619492549154a964986495646154)) = box36647_12_gram550_run0 := by decide +kernel

private def box36647_12_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram550_run0.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152a96185a94296925421546152a96181a9429698549254825421546152425185a921a9429692548542a961425182a921a9))).map Grid.toRows)
private def box36647_12_gram550_run8 : Option (Grid 11) := box36647_12_gram550_run8Rows.map Grid.ofRows
private theorem box36647_12_gram550_run8_eq : (box36647_12_gram550_run0.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152a96185a94296925421546152a96181a9429698549254825421546152425185a921a9429692548542a961425182a921a9)) = box36647_12_gram550_run8 := by decide +kernel

private def box36647_12_gram550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram550_run8.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152a96185a94296925421546152a96181a9429698549254825421546152425185a9))).map Grid.toRows)
private def box36647_12_gram550_run16 : Option (Grid 11) := box36647_12_gram550_run16Rows.map Grid.ofRows
private theorem box36647_12_gram550_run16_eq : (box36647_12_gram550_run8.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152a96185a94296925421546152a96181a9429698549254825421546152425185a9)) = box36647_12_gram550_run16 := by decide +kernel

private def box36647_12_gram550_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram550_run16.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152a96185a94296925421546152a96181a9))).map Grid.toRows)
private def box36647_12_gram550_run24 : Option (Grid 11) := box36647_12_gram550_run24Rows.map Grid.ofRows
private theorem box36647_12_gram550_run24_eq : (box36647_12_gram550_run16.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152a96185a94296925421546152a96181a9)) = box36647_12_gram550_run24 := by decide +kernel

private def box36647_12_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram550_run24.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152))).map Grid.toRows)
private def box36647_12_gram550_run32 : Option (Grid 11) := box36647_12_gram550_run32Rows.map Grid.ofRows
private theorem box36647_12_gram550_run32_eq : (box36647_12_gram550_run24.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152)) = box36647_12_gram550_run32 := by decide +kernel

private def box36647_12_gram550_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram550_run32.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a961))).map Grid.toRows)
private def box36647_12_gram550_run40 : Option (Grid 11) := box36647_12_gram550_run40Rows.map Grid.ofRows
private theorem box36647_12_gram550_run40_eq : (box36647_12_gram550_run32.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a961)) = box36647_12_gram550_run40 := by decide +kernel

private def box36647_12_gram550_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram550_run40.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a96180418120405180415021))).map Grid.toRows)
private def box36647_12_gram550_run48 : Option (Grid 11) := box36647_12_gram550_run48Rows.map Grid.ofRows
private theorem box36647_12_gram550_run48_eq : (box36647_12_gram550_run40.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a96180418120405180415021)) = box36647_12_gram550_run48 := by decide +kernel

private def box36647_12_gram550_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram550_run48.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a9))).map Grid.toRows)
private def box36647_12_gram550_run56 : Option (Grid 11) := box36647_12_gram550_run56Rows.map Grid.ofRows
private theorem box36647_12_gram550_run56_eq : (box36647_12_gram550_run48.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a9)) = box36647_12_gram550_run56 := by decide +kernel

private def box36647_12_gram550_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram550_run56.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042))).map Grid.toRows)
private def box36647_12_gram550_run64 : Option (Grid 11) := box36647_12_gram550_run64Rows.map Grid.ofRows
private theorem box36647_12_gram550_run64_eq : (box36647_12_gram550_run56.bind (run row36647Orientation.signs 8 0xa460a420a098a49590854085a065a08390626052a3425042)) = box36647_12_gram550_run64 := by decide +kernel

private def box36647_12_gram550_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram550_run64.bind (run row36647Orientation.signs 4 0xa460a420a098a495))).map Grid.toRows)
private def box36647_12_gram550_run72 : Option (Grid 11) := box36647_12_gram550_run72Rows.map Grid.ofRows
private theorem box36647_12_gram550_run72_eq : (box36647_12_gram550_run64.bind (run row36647Orientation.signs 4 0xa460a420a098a495)) = box36647_12_gram550_run72 := by decide +kernel

private theorem box36647_12_gram550_run : box36647_12_gram548_right.bind (run row36647Orientation.signs 76 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152a96185a94296925421546152a96181a9429698549254825421546152425185a921a9429692548542a961425182a921a94296619492549154a964986495646154) = box36647_12_gram550_run72 :=
  run_from_eq row36647Orientation.signs 8 68 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152a96185a94296925421546152a96181a9429698549254825421546152425185a921a9429692548542a961425182a921a94296619492549154a964986495646154 box36647_12_gram550_run0_eq (run_from_eq row36647Orientation.signs 8 60 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152a96185a94296925421546152a96181a9429698549254825421546152425185a921a9429692548542a961425182a921a9 box36647_12_gram550_run8_eq (run_from_eq row36647Orientation.signs 8 52 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152a96185a94296925421546152a96181a9429698549254825421546152425185a9 box36647_12_gram550_run16_eq (run_from_eq row36647Orientation.signs 8 44 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152a96185a94296925421546152a96181a9 box36647_12_gram550_run24_eq (run_from_eq row36647Orientation.signs 8 36 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152 box36647_12_gram550_run32_eq (run_from_eq row36647Orientation.signs 8 28 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a961 box36647_12_gram550_run40_eq (run_from_eq row36647Orientation.signs 8 20 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a96180418120405180415021 box36647_12_gram550_run48_eq (run_from_eq row36647Orientation.signs 8 12 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a9 box36647_12_gram550_run56_eq (run_from_eq row36647Orientation.signs 8 4 0xa460a420a098a49590854085a065a08390626052a3425042 box36647_12_gram550_run64_eq (box36647_12_gram550_run72_eq)))))))))

def box36647_12_gram550 : Tree 11 := .close 76 0xa460a420a098a49590854085a065a08390626052a3425042504143804085508440818041812085a982a99854a9618041812040518041502185a982a9985481542154a4526152a9614051502185a942969854925421546152a96185a94296925421546152a96181a9429698549254825421546152425185a921a9429692548542a961425182a921a94296619492549154a964986495646154
private theorem box36647_12_gram550_checked : box36647_12_gram550.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram548_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram550_run (by decide +kernel)

def box36647_12_gram548 : Tree 11 := .split 18 0x429692544296925442969254429692544296925442969254429692a16194915495644251 4 6 (-187378836967209) box36647_12_gram549 box36647_12_gram550
private theorem box36647_12_gram548_checked : box36647_12_gram548.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram536_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram548_run box36647_12_gram548_left_eq box36647_12_gram548_right_eq box36647_12_gram549_checked box36647_12_gram550_checked

def box36647_12_gram536 : Tree 11 := .split 4 0xa96482a6a4968694 4 5 (38253123114217) box36647_12_gram537 box36647_12_gram548
private theorem box36647_12_gram536_checked : box36647_12_gram536.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram535_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram536_run box36647_12_gram536_left_eq box36647_12_gram536_right_eq box36647_12_gram537_checked box36647_12_gram548_checked

private theorem box36647_12_gram551_run : box36647_12_gram535_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram535_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram535_right

private def box36647_12_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram535_right 0 0 4 5 (38253123114217) false).map Grid.toRows)
private def box36647_12_gram551_left : Option (Grid 11) := box36647_12_gram551_leftRows.map Grid.ofRows
private theorem box36647_12_gram551_left_eq : splitChild? row36647Orientation.signs box36647_12_gram535_right 0 0 4 5 (38253123114217) false = box36647_12_gram551_left := by decide +kernel

private def box36647_12_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram535_right 0 0 4 5 (38253123114217) true).map Grid.toRows)
private def box36647_12_gram551_right : Option (Grid 11) := box36647_12_gram551_rightRows.map Grid.ofRows
private theorem box36647_12_gram551_right_eq : splitChild? row36647Orientation.signs box36647_12_gram535_right 0 0 4 5 (38253123114217) true = box36647_12_gram551_right := by decide +kernel

private def box36647_12_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram551_left.bind (run row36647Orientation.signs 5 0x91549041956491544051))).map Grid.toRows)
private def box36647_12_gram552_run0 : Option (Grid 11) := box36647_12_gram552_run0Rows.map Grid.ofRows
private theorem box36647_12_gram552_run0_eq : (box36647_12_gram551_left.bind (run row36647Orientation.signs 5 0x91549041956491544051)) = box36647_12_gram552_run0 := by decide +kernel

private theorem box36647_12_gram552_run : box36647_12_gram551_left.bind (run row36647Orientation.signs 5 0x91549041956491544051) = box36647_12_gram552_run0 :=
  box36647_12_gram552_run0_eq

private def box36647_12_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram552_run0 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram552_left : Option (Grid 11) := box36647_12_gram552_leftRows.map Grid.ofRows
private theorem box36647_12_gram552_left_eq : splitChild? row36647Orientation.signs box36647_12_gram552_run0 0 0 4 6 (-162524551325044) false = box36647_12_gram552_left := by decide +kernel

private def box36647_12_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram552_run0 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram552_right : Option (Grid 11) := box36647_12_gram552_rightRows.map Grid.ofRows
private theorem box36647_12_gram552_right_eq : splitChild? row36647Orientation.signs box36647_12_gram552_run0 0 0 4 6 (-162524551325044) true = box36647_12_gram552_right := by decide +kernel

private def box36647_12_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram552_left.bind (run row36647Orientation.signs 8 0x615221a6a964615221a6a4656194915482a642a6a49698649564))).map Grid.toRows)
private def box36647_12_gram553_run0 : Option (Grid 11) := box36647_12_gram553_run0Rows.map Grid.ofRows
private theorem box36647_12_gram553_run0_eq : (box36647_12_gram552_left.bind (run row36647Orientation.signs 8 0x615221a6a964615221a6a4656194915482a642a6a49698649564)) = box36647_12_gram553_run0 := by decide +kernel

private def box36647_12_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram553_run0.bind (run row36647Orientation.signs 5 0x615221a6a964615221a6))).map Grid.toRows)
private def box36647_12_gram553_run8 : Option (Grid 11) := box36647_12_gram553_run8Rows.map Grid.ofRows
private theorem box36647_12_gram553_run8_eq : (box36647_12_gram553_run0.bind (run row36647Orientation.signs 5 0x615221a6a964615221a6)) = box36647_12_gram553_run8 := by decide +kernel

private theorem box36647_12_gram553_run : box36647_12_gram552_left.bind (run row36647Orientation.signs 13 0x615221a6a964615221a6a4656194915482a642a6a49698649564) = box36647_12_gram553_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x615221a6a964615221a6a4656194915482a642a6a49698649564 box36647_12_gram553_run0_eq (box36647_12_gram553_run8_eq)

private def box36647_12_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram553_run8 0 0 5 6 (162524551325042) false).map Grid.toRows)
private def box36647_12_gram553_left : Option (Grid 11) := box36647_12_gram553_leftRows.map Grid.ofRows
private theorem box36647_12_gram553_left_eq : splitChild? row36647Orientation.signs box36647_12_gram553_run8 0 0 5 6 (162524551325042) false = box36647_12_gram553_left := by decide +kernel

private def box36647_12_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram553_run8 0 0 5 6 (162524551325042) true).map Grid.toRows)
private def box36647_12_gram553_right : Option (Grid 11) := box36647_12_gram553_rightRows.map Grid.ofRows
private theorem box36647_12_gram553_right_eq : splitChild? row36647Orientation.signs box36647_12_gram553_run8 0 0 5 6 (162524551325042) true = box36647_12_gram553_right := by decide +kernel

private def box36647_12_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram553_left.bind (run row36647Orientation.signs 8 0x914090a840a8806586a49854a0836052a342a961506140518041a021502185a943a885a681a6a465a1658694956421549054a45264526152a9614251a2654265216595646154a0626152))).map Grid.toRows)
private def box36647_12_gram554_run0 : Option (Grid 11) := box36647_12_gram554_run0Rows.map Grid.ofRows
private theorem box36647_12_gram554_run0_eq : (box36647_12_gram553_left.bind (run row36647Orientation.signs 8 0x914090a840a8806586a49854a0836052a342a961506140518041a021502185a943a885a681a6a465a1658694956421549054a45264526152a9614251a2654265216595646154a0626152)) = box36647_12_gram554_run0 := by decide +kernel

private def box36647_12_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram554_run0.bind (run row36647Orientation.signs 8 0x914090a840a8806586a49854a0836052a342a961506140518041a021502185a943a885a681a6a465a1658694956421549054a45264526152a961))).map Grid.toRows)
private def box36647_12_gram554_run8 : Option (Grid 11) := box36647_12_gram554_run8Rows.map Grid.ofRows
private theorem box36647_12_gram554_run8_eq : (box36647_12_gram554_run0.bind (run row36647Orientation.signs 8 0x914090a840a8806586a49854a0836052a342a961506140518041a021502185a943a885a681a6a465a1658694956421549054a45264526152a961)) = box36647_12_gram554_run8 := by decide +kernel

private def box36647_12_gram554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram554_run8.bind (run row36647Orientation.signs 8 0x914090a840a8806586a49854a0836052a342a961506140518041a021502185a943a885a681a6a465a165))).map Grid.toRows)
private def box36647_12_gram554_run16 : Option (Grid 11) := box36647_12_gram554_run16Rows.map Grid.ofRows
private theorem box36647_12_gram554_run16_eq : (box36647_12_gram554_run8.bind (run row36647Orientation.signs 8 0x914090a840a8806586a49854a0836052a342a961506140518041a021502185a943a885a681a6a465a165)) = box36647_12_gram554_run16 := by decide +kernel

private def box36647_12_gram554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram554_run16.bind (run row36647Orientation.signs 8 0x914090a840a8806586a49854a0836052a342a961506140518041))).map Grid.toRows)
private def box36647_12_gram554_run24 : Option (Grid 11) := box36647_12_gram554_run24Rows.map Grid.ofRows
private theorem box36647_12_gram554_run24_eq : (box36647_12_gram554_run16.bind (run row36647Orientation.signs 8 0x914090a840a8806586a49854a0836052a342a961506140518041)) = box36647_12_gram554_run24 := by decide +kernel

private def box36647_12_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram554_run24.bind (run row36647Orientation.signs 5 0x914090a840a8806586a4))).map Grid.toRows)
private def box36647_12_gram554_run32 : Option (Grid 11) := box36647_12_gram554_run32Rows.map Grid.ofRows
private theorem box36647_12_gram554_run32_eq : (box36647_12_gram554_run24.bind (run row36647Orientation.signs 5 0x914090a840a8806586a4)) = box36647_12_gram554_run32 := by decide +kernel

private theorem box36647_12_gram554_run : box36647_12_gram553_left.bind (run row36647Orientation.signs 37 0x914090a840a8806586a49854a0836052a342a961506140518041a021502185a943a885a681a6a465a1658694956421549054a45264526152a9614251a2654265216595646154a0626152) = box36647_12_gram554_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x914090a840a8806586a49854a0836052a342a961506140518041a021502185a943a885a681a6a465a1658694956421549054a45264526152a9614251a2654265216595646154a0626152 box36647_12_gram554_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x914090a840a8806586a49854a0836052a342a961506140518041a021502185a943a885a681a6a465a1658694956421549054a45264526152a961 box36647_12_gram554_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x914090a840a8806586a49854a0836052a342a961506140518041a021502185a943a885a681a6a465a165 box36647_12_gram554_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x914090a840a8806586a49854a0836052a342a961506140518041 box36647_12_gram554_run24_eq (box36647_12_gram554_run32_eq))))

def box36647_12_gram554 : Tree 11 := .close 37 0x914090a840a8806586a49854a0836052a342a961506140518041a021502185a943a885a681a6a465a1658694956421549054a45264526152a9614251a2654265216595646154a0626152
private theorem box36647_12_gram554_checked : box36647_12_gram554.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram553_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram554_run (by decide +kernel)

private def box36647_12_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram553_right.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a96140518041502185a981a9985421546152a96185a942966194a964925491542154a45261528542425182a9a265426521659564))).map Grid.toRows)
private def box36647_12_gram555_run0 : Option (Grid 11) := box36647_12_gram555_run0Rows.map Grid.ofRows
private theorem box36647_12_gram555_run0_eq : (box36647_12_gram553_right.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a96140518041502185a981a9985421546152a96185a942966194a964925491542154a45261528542425182a9a265426521659564)) = box36647_12_gram555_run0 := by decide +kernel

private def box36647_12_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram555_run0.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a96140518041502185a981a9985421546152a96185a942966194a964925491542154a452))).map Grid.toRows)
private def box36647_12_gram555_run8 : Option (Grid 11) := box36647_12_gram555_run8Rows.map Grid.ofRows
private theorem box36647_12_gram555_run8_eq : (box36647_12_gram555_run0.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a96140518041502185a981a9985421546152a96185a942966194a964925491542154a452)) = box36647_12_gram555_run8 := by decide +kernel

private def box36647_12_gram555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram555_run8.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a96140518041502185a981a9985421546152a961))).map Grid.toRows)
private def box36647_12_gram555_run16 : Option (Grid 11) := box36647_12_gram555_run16Rows.map Grid.ofRows
private theorem box36647_12_gram555_run16_eq : (box36647_12_gram555_run8.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a96140518041502185a981a9985421546152a961)) = box36647_12_gram555_run16 := by decide +kernel

private def box36647_12_gram555_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram555_run16.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a9614051))).map Grid.toRows)
private def box36647_12_gram555_run24 : Option (Grid 11) := box36647_12_gram555_run24Rows.map Grid.ofRows
private theorem box36647_12_gram555_run24_eq : (box36647_12_gram555_run16.bind (run row36647Orientation.signs 8 0x4085504240818120821085a982a998548054a9614051)) = box36647_12_gram555_run24 := by decide +kernel

private def box36647_12_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram555_run24.bind (run row36647Orientation.signs 3 0x408550424081))).map Grid.toRows)
private def box36647_12_gram555_run32 : Option (Grid 11) := box36647_12_gram555_run32Rows.map Grid.ofRows
private theorem box36647_12_gram555_run32_eq : (box36647_12_gram555_run24.bind (run row36647Orientation.signs 3 0x408550424081)) = box36647_12_gram555_run32 := by decide +kernel

private theorem box36647_12_gram555_run : box36647_12_gram553_right.bind (run row36647Orientation.signs 35 0x4085504240818120821085a982a998548054a96140518041502185a981a9985421546152a96185a942966194a964925491542154a45261528542425182a9a265426521659564) = box36647_12_gram555_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x4085504240818120821085a982a998548054a96140518041502185a981a9985421546152a96185a942966194a964925491542154a45261528542425182a9a265426521659564 box36647_12_gram555_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x4085504240818120821085a982a998548054a96140518041502185a981a9985421546152a96185a942966194a964925491542154a452 box36647_12_gram555_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x4085504240818120821085a982a998548054a96140518041502185a981a9985421546152a961 box36647_12_gram555_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x4085504240818120821085a982a998548054a9614051 box36647_12_gram555_run24_eq (box36647_12_gram555_run32_eq))))

def box36647_12_gram555 : Tree 11 := .close 35 0x4085504240818120821085a982a998548054a96140518041502185a981a9985421546152a96185a942966194a964925491542154a45261528542425182a9a265426521659564
private theorem box36647_12_gram555_checked : box36647_12_gram555.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram553_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram555_run (by decide +kernel)

def box36647_12_gram553 : Tree 11 := .split 13 0x615221a6a964615221a6a4656194915482a642a6a49698649564 5 6 (162524551325042) box36647_12_gram554 box36647_12_gram555
private theorem box36647_12_gram553_checked : box36647_12_gram553.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram552_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram553_run box36647_12_gram553_left_eq box36647_12_gram553_right_eq box36647_12_gram554_checked box36647_12_gram555_checked

private def box36647_12_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram552_right.bind (run row36647Orientation.signs 7 0x526464524251426542a621a66194))).map Grid.toRows)
private def box36647_12_gram556_run0 : Option (Grid 11) := box36647_12_gram556_run0Rows.map Grid.ofRows
private theorem box36647_12_gram556_run0_eq : (box36647_12_gram552_right.bind (run row36647Orientation.signs 7 0x526464524251426542a621a66194)) = box36647_12_gram556_run0 := by decide +kernel

private theorem box36647_12_gram556_run : box36647_12_gram552_right.bind (run row36647Orientation.signs 7 0x526464524251426542a621a66194) = box36647_12_gram556_run0 :=
  box36647_12_gram556_run0_eq

def box36647_12_gram556 : Tree 11 := .close 7 0x526464524251426542a621a66194
private theorem box36647_12_gram556_checked : box36647_12_gram556.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram552_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram556_run (by decide +kernel)

def box36647_12_gram552 : Tree 11 := .split 5 0x91549041956491544051 4 6 (-162524551325044) box36647_12_gram553 box36647_12_gram556
private theorem box36647_12_gram552_checked : box36647_12_gram552.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram551_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram552_run box36647_12_gram552_left_eq box36647_12_gram552_right_eq box36647_12_gram553_checked box36647_12_gram556_checked

private def box36647_12_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram551_right.bind (run row36647Orientation.signs 6 0x615221a66152619491549564))).map Grid.toRows)
private def box36647_12_gram557_run0 : Option (Grid 11) := box36647_12_gram557_run0Rows.map Grid.ofRows
private theorem box36647_12_gram557_run0_eq : (box36647_12_gram551_right.bind (run row36647Orientation.signs 6 0x615221a66152619491549564)) = box36647_12_gram557_run0 := by decide +kernel

private theorem box36647_12_gram557_run : box36647_12_gram551_right.bind (run row36647Orientation.signs 6 0x615221a66152619491549564) = box36647_12_gram557_run0 :=
  box36647_12_gram557_run0_eq

private def box36647_12_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram557_run0 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram557_left : Option (Grid 11) := box36647_12_gram557_leftRows.map Grid.ofRows
private theorem box36647_12_gram557_left_eq : splitChild? row36647Orientation.signs box36647_12_gram557_run0 0 0 4 6 (-162524551325044) false = box36647_12_gram557_left := by decide +kernel

private def box36647_12_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram557_run0 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram557_right : Option (Grid 11) := box36647_12_gram557_rightRows.map Grid.ofRows
private theorem box36647_12_gram557_right_eq : splitChild? row36647Orientation.signs box36647_12_gram557_run0 0 0 4 6 (-162524551325044) true = box36647_12_gram557_right := by decide +kernel

private def box36647_12_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram557_left.bind (run row36647Orientation.signs 8 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152a961405185a9429692649854925421546152a96185a942969254215461528542a961425182a921a94296615292a1a96121a66194a9649864915482a695648654))).map Grid.toRows)
private def box36647_12_gram558_run0 : Option (Grid 11) := box36647_12_gram558_run0Rows.map Grid.ofRows
private theorem box36647_12_gram558_run0_eq : (box36647_12_gram557_left.bind (run row36647Orientation.signs 8 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152a961405185a9429692649854925421546152a96185a942969254215461528542a961425182a921a94296615292a1a96121a66194a9649864915482a695648654)) = box36647_12_gram558_run0 := by decide +kernel

private def box36647_12_gram558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram558_run0.bind (run row36647Orientation.signs 8 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152a961405185a9429692649854925421546152a96185a942969254215461528542a961425182a921a94296615292a1a961))).map Grid.toRows)
private def box36647_12_gram558_run8 : Option (Grid 11) := box36647_12_gram558_run8Rows.map Grid.ofRows
private theorem box36647_12_gram558_run8_eq : (box36647_12_gram558_run0.bind (run row36647Orientation.signs 8 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152a961405185a9429692649854925421546152a96185a942969254215461528542a961425182a921a94296615292a1a961)) = box36647_12_gram558_run8 := by decide +kernel

private def box36647_12_gram558_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram558_run8.bind (run row36647Orientation.signs 8 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152a961405185a9429692649854925421546152a96185a942969254215461528542))).map Grid.toRows)
private def box36647_12_gram558_run16 : Option (Grid 11) := box36647_12_gram558_run16Rows.map Grid.ofRows
private theorem box36647_12_gram558_run16_eq : (box36647_12_gram558_run8.bind (run row36647Orientation.signs 8 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152a961405185a9429692649854925421546152a96185a942969254215461528542)) = box36647_12_gram558_run16 := by decide +kernel

private def box36647_12_gram558_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram558_run16.bind (run row36647Orientation.signs 8 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152a961405185a942969264985492542154))).map Grid.toRows)
private def box36647_12_gram558_run24 : Option (Grid 11) := box36647_12_gram558_run24Rows.map Grid.ofRows
private theorem box36647_12_gram558_run24_eq : (box36647_12_gram558_run16.bind (run row36647Orientation.signs 8 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152a961405185a942969264985492542154)) = box36647_12_gram558_run24 := by decide +kernel

private def box36647_12_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram558_run24.bind (run row36647Orientation.signs 8 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152))).map Grid.toRows)
private def box36647_12_gram558_run32 : Option (Grid 11) := box36647_12_gram558_run32Rows.map Grid.ofRows
private theorem box36647_12_gram558_run32_eq : (box36647_12_gram558_run24.bind (run row36647Orientation.signs 8 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152)) = box36647_12_gram558_run32 := by decide +kernel

private def box36647_12_gram558_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram558_run32.bind (run row36647Orientation.signs 8 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a9))).map Grid.toRows)
private def box36647_12_gram558_run40 : Option (Grid 11) := box36647_12_gram558_run40Rows.map Grid.ofRows
private theorem box36647_12_gram558_run40_eq : (box36647_12_gram558_run32.bind (run row36647Orientation.signs 8 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a9)) = box36647_12_gram558_run40 := by decide +kernel

private def box36647_12_gram558_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram558_run40.bind (run row36647Orientation.signs 8 0x421040a84296a495a065a084508492648054))).map Grid.toRows)
private def box36647_12_gram558_run48 : Option (Grid 11) := box36647_12_gram558_run48Rows.map Grid.ofRows
private theorem box36647_12_gram558_run48_eq : (box36647_12_gram558_run40.bind (run row36647Orientation.signs 8 0x421040a84296a495a065a084508492648054)) = box36647_12_gram558_run48 := by decide +kernel

private def box36647_12_gram558_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram558_run48.bind (run row36647Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36647_12_gram558_run56 : Option (Grid 11) := box36647_12_gram558_run56Rows.map Grid.ofRows
private theorem box36647_12_gram558_run56_eq : (box36647_12_gram558_run48.bind (run row36647Orientation.signs 1 0x4210)) = box36647_12_gram558_run56 := by decide +kernel

private theorem box36647_12_gram558_run : box36647_12_gram557_left.bind (run row36647Orientation.signs 57 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152a961405185a9429692649854925421546152a96185a942969254215461528542a961425182a921a94296615292a1a96121a66194a9649864915482a695648654) = box36647_12_gram558_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152a961405185a9429692649854925421546152a96185a942969254215461528542a961425182a921a94296615292a1a96121a66194a9649864915482a695648654 box36647_12_gram558_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152a961405185a9429692649854925421546152a96185a942969254215461528542a961425182a921a94296615292a1a961 box36647_12_gram558_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152a961405185a9429692649854925421546152a96185a942969254215461528542 box36647_12_gram558_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152a961405185a942969264985492542154 box36647_12_gram558_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152 box36647_12_gram558_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a9 box36647_12_gram558_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x421040a84296a495a065a084508492648054 box36647_12_gram558_run48_eq (box36647_12_gram558_run56_eq)))))))

def box36647_12_gram558 : Tree 11 := .close 57 0x421040a84296a495a065a08450849264805495626052a96140518041502185a981a942966194926498549154215495626152a961405185a9429692649854925421546152a96185a942969254215461528542a961425182a921a94296615292a1a96121a66194a9649864915482a695648654
private theorem box36647_12_gram558_checked : box36647_12_gram558.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram557_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram558_run (by decide +kernel)

private def box36647_12_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram557_right.bind (run row36647Orientation.signs 7 0x52644265425142a621a6a4656194))).map Grid.toRows)
private def box36647_12_gram559_run0 : Option (Grid 11) := box36647_12_gram559_run0Rows.map Grid.ofRows
private theorem box36647_12_gram559_run0_eq : (box36647_12_gram557_right.bind (run row36647Orientation.signs 7 0x52644265425142a621a6a4656194)) = box36647_12_gram559_run0 := by decide +kernel

private theorem box36647_12_gram559_run : box36647_12_gram557_right.bind (run row36647Orientation.signs 7 0x52644265425142a621a6a4656194) = box36647_12_gram559_run0 :=
  box36647_12_gram559_run0_eq

def box36647_12_gram559 : Tree 11 := .close 7 0x52644265425142a621a6a4656194
private theorem box36647_12_gram559_checked : box36647_12_gram559.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram557_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram559_run (by decide +kernel)

def box36647_12_gram557 : Tree 11 := .split 6 0x615221a66152619491549564 4 6 (-162524551325044) box36647_12_gram558 box36647_12_gram559
private theorem box36647_12_gram557_checked : box36647_12_gram557.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram551_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram557_run box36647_12_gram557_left_eq box36647_12_gram557_right_eq box36647_12_gram558_checked box36647_12_gram559_checked

def box36647_12_gram551 : Tree 11 := .split 0 0x0 4 5 (38253123114217) box36647_12_gram552 box36647_12_gram557
private theorem box36647_12_gram551_checked : box36647_12_gram551.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram535_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram551_run box36647_12_gram551_left_eq box36647_12_gram551_right_eq box36647_12_gram552_checked box36647_12_gram557_checked

def box36647_12_gram535 : Tree 11 := .split 0 0x0 4 6 (-174951694146126) box36647_12_gram536 box36647_12_gram551
theorem box36647_12_gram535_checked : box36647_12_gram535.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram485_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram535_run box36647_12_gram535_left_eq box36647_12_gram535_right_eq box36647_12_gram536_checked box36647_12_gram551_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
