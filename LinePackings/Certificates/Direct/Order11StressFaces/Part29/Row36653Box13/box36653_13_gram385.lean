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
private theorem box36653_13_gram385_run : box36653_13_gram384_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram384_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram384_left

private def box36653_13_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram384_left 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram385_left : Option (Grid 11) := box36653_13_gram385_leftRows.map Grid.ofRows
private theorem box36653_13_gram385_left_eq : splitChild? row36653Orientation.signs box36653_13_gram384_left 0 0 0 8 (76457783358413) false = box36653_13_gram385_left := by decide +kernel

private def box36653_13_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram384_left 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram385_right : Option (Grid 11) := box36653_13_gram385_rightRows.map Grid.ofRows
private theorem box36653_13_gram385_right_eq : splitChild? row36653Orientation.signs box36653_13_gram384_left 0 0 0 8 (76457783358413) true = box36653_13_gram385_right := by decide +kernel

private def box36653_13_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram385_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_13_gram386_run0 : Option (Grid 11) := box36653_13_gram386_run0Rows.map Grid.ofRows
private theorem box36653_13_gram386_run0_eq : (box36653_13_gram385_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_13_gram386_run0 := by decide +kernel

private theorem box36653_13_gram386_run : box36653_13_gram385_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_13_gram386_run0 :=
  box36653_13_gram386_run0_eq

private def box36653_13_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram386_run0 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram386_left : Option (Grid 11) := box36653_13_gram386_leftRows.map Grid.ofRows
private theorem box36653_13_gram386_left_eq : splitChild? row36653Orientation.signs box36653_13_gram386_run0 0 0 5 8 (-76457783358415) false = box36653_13_gram386_left := by decide +kernel

private def box36653_13_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram386_run0 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram386_right : Option (Grid 11) := box36653_13_gram386_rightRows.map Grid.ofRows
private theorem box36653_13_gram386_right_eq : splitChild? row36653Orientation.signs box36653_13_gram386_run0 0 0 5 8 (-76457783358415) true = box36653_13_gram386_right := by decide +kernel

private theorem box36653_13_gram387_run : box36653_13_gram386_left.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram386_left :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram386_left

private def box36653_13_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram386_left 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram387_left : Option (Grid 11) := box36653_13_gram387_leftRows.map Grid.ofRows
private theorem box36653_13_gram387_left_eq : splitChild? row36653Orientation.signs box36653_13_gram386_left 0 0 0 5 (163102426405524) false = box36653_13_gram387_left := by decide +kernel

private def box36653_13_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram386_left 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram387_right : Option (Grid 11) := box36653_13_gram387_rightRows.map Grid.ofRows
private theorem box36653_13_gram387_right_eq : splitChild? row36653Orientation.signs box36653_13_gram386_left 0 0 0 5 (163102426405524) true = box36653_13_gram387_right := by decide +kernel

private def box36653_13_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram387_left.bind (run row36653Orientation.signs 8 0x6184645365326132325081503150853053a8a365438061203210a685658253803180825081502150))).map Grid.toRows)
private def box36653_13_gram388_run0 : Option (Grid 11) := box36653_13_gram388_run0Rows.map Grid.ofRows
private theorem box36653_13_gram388_run0_eq : (box36653_13_gram387_left.bind (run row36653Orientation.signs 8 0x6184645365326132325081503150853053a8a365438061203210a685658253803180825081502150)) = box36653_13_gram388_run0 := by decide +kernel

private def box36653_13_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram388_run0.bind (run row36653Orientation.signs 8 0x6184645365326132325081503150853053a8a36543806120))).map Grid.toRows)
private def box36653_13_gram388_run8 : Option (Grid 11) := box36653_13_gram388_run8Rows.map Grid.ofRows
private theorem box36653_13_gram388_run8_eq : (box36653_13_gram388_run0.bind (run row36653Orientation.signs 8 0x6184645365326132325081503150853053a8a36543806120)) = box36653_13_gram388_run8 := by decide +kernel

private def box36653_13_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram388_run8.bind (run row36653Orientation.signs 4 0x6184645365326132))).map Grid.toRows)
private def box36653_13_gram388_run16 : Option (Grid 11) := box36653_13_gram388_run16Rows.map Grid.ofRows
private theorem box36653_13_gram388_run16_eq : (box36653_13_gram388_run8.bind (run row36653Orientation.signs 4 0x6184645365326132)) = box36653_13_gram388_run16 := by decide +kernel

private theorem box36653_13_gram388_run : box36653_13_gram387_left.bind (run row36653Orientation.signs 20 0x6184645365326132325081503150853053a8a365438061203210a685658253803180825081502150) = box36653_13_gram388_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x6184645365326132325081503150853053a8a365438061203210a685658253803180825081502150 box36653_13_gram388_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x6184645365326132325081503150853053a8a36543806120 box36653_13_gram388_run8_eq (box36653_13_gram388_run16_eq))

def box36653_13_gram388 : Tree 11 := .close 20 0x6184645365326132325081503150853053a8a365438061203210a685658253803180825081502150
private theorem box36653_13_gram388_checked : box36653_13_gram388.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram387_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram388_run (by decide +kernel)

private def box36653_13_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram387_right.bind (run row36653Orientation.signs 4 0x6120408181502150))).map Grid.toRows)
private def box36653_13_gram389_run0 : Option (Grid 11) := box36653_13_gram389_run0Rows.map Grid.ofRows
private theorem box36653_13_gram389_run0_eq : (box36653_13_gram387_right.bind (run row36653Orientation.signs 4 0x6120408181502150)) = box36653_13_gram389_run0 := by decide +kernel

private theorem box36653_13_gram389_run : box36653_13_gram387_right.bind (run row36653Orientation.signs 4 0x6120408181502150) = box36653_13_gram389_run0 :=
  box36653_13_gram389_run0_eq

private def box36653_13_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram389_run0 0 0 0 8 (64079977208826) false).map Grid.toRows)
private def box36653_13_gram389_left : Option (Grid 11) := box36653_13_gram389_leftRows.map Grid.ofRows
private theorem box36653_13_gram389_left_eq : splitChild? row36653Orientation.signs box36653_13_gram389_run0 0 0 0 8 (64079977208826) false = box36653_13_gram389_left := by decide +kernel

private def box36653_13_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram389_run0 0 0 0 8 (64079977208826) true).map Grid.toRows)
private def box36653_13_gram389_right : Option (Grid 11) := box36653_13_gram389_rightRows.map Grid.ofRows
private theorem box36653_13_gram389_right_eq : splitChild? row36653Orientation.signs box36653_13_gram389_run0 0 0 0 8 (64079977208826) true = box36653_13_gram389_right := by decide +kernel

private def box36653_13_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram389_left.bind (run row36653Orientation.signs 8 0x316261323261321061846453658253804380318082508150))).map Grid.toRows)
private def box36653_13_gram390_run0 : Option (Grid 11) := box36653_13_gram390_run0Rows.map Grid.ofRows
private theorem box36653_13_gram390_run0_eq : (box36653_13_gram389_left.bind (run row36653Orientation.signs 8 0x316261323261321061846453658253804380318082508150)) = box36653_13_gram390_run0 := by decide +kernel

private def box36653_13_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram390_run0.bind (run row36653Orientation.signs 4 0x3162613232613210))).map Grid.toRows)
private def box36653_13_gram390_run8 : Option (Grid 11) := box36653_13_gram390_run8Rows.map Grid.ofRows
private theorem box36653_13_gram390_run8_eq : (box36653_13_gram390_run0.bind (run row36653Orientation.signs 4 0x3162613232613210)) = box36653_13_gram390_run8 := by decide +kernel

private theorem box36653_13_gram390_run : box36653_13_gram389_left.bind (run row36653Orientation.signs 12 0x316261323261321061846453658253804380318082508150) = box36653_13_gram390_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x316261323261321061846453658253804380318082508150 box36653_13_gram390_run0_eq (box36653_13_gram390_run8_eq)

def box36653_13_gram390 : Tree 11 := .close 12 0x316261323261321061846453658253804380318082508150
private theorem box36653_13_gram390_checked : box36653_13_gram390.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram389_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram390_run (by decide +kernel)

private def box36653_13_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram389_right.bind (run row36653Orientation.signs 8 0x316261323261321061846453658253804380318082508150))).map Grid.toRows)
private def box36653_13_gram391_run0 : Option (Grid 11) := box36653_13_gram391_run0Rows.map Grid.ofRows
private theorem box36653_13_gram391_run0_eq : (box36653_13_gram389_right.bind (run row36653Orientation.signs 8 0x316261323261321061846453658253804380318082508150)) = box36653_13_gram391_run0 := by decide +kernel

private def box36653_13_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram391_run0.bind (run row36653Orientation.signs 4 0x3162613232613210))).map Grid.toRows)
private def box36653_13_gram391_run8 : Option (Grid 11) := box36653_13_gram391_run8Rows.map Grid.ofRows
private theorem box36653_13_gram391_run8_eq : (box36653_13_gram391_run0.bind (run row36653Orientation.signs 4 0x3162613232613210)) = box36653_13_gram391_run8 := by decide +kernel

private theorem box36653_13_gram391_run : box36653_13_gram389_right.bind (run row36653Orientation.signs 12 0x316261323261321061846453658253804380318082508150) = box36653_13_gram391_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x316261323261321061846453658253804380318082508150 box36653_13_gram391_run0_eq (box36653_13_gram391_run8_eq)

def box36653_13_gram391 : Tree 11 := .close 12 0x316261323261321061846453658253804380318082508150
private theorem box36653_13_gram391_checked : box36653_13_gram391.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram389_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram391_run (by decide +kernel)

def box36653_13_gram389 : Tree 11 := .split 4 0x6120408181502150 0 8 (64079977208826) box36653_13_gram390 box36653_13_gram391
private theorem box36653_13_gram389_checked : box36653_13_gram389.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram387_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram389_run box36653_13_gram389_left_eq box36653_13_gram389_right_eq box36653_13_gram390_checked box36653_13_gram391_checked

def box36653_13_gram387 : Tree 11 := .split 0 0x0 0 5 (163102426405524) box36653_13_gram388 box36653_13_gram389
private theorem box36653_13_gram387_checked : box36653_13_gram387.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram386_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram387_run box36653_13_gram387_left_eq box36653_13_gram387_right_eq box36653_13_gram388_checked box36653_13_gram389_checked

private def box36653_13_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram386_right.bind (run row36653Orientation.signs 8 0x408660846453605243806520608464536543652053a8604354a1405154804380a180a340a085a052405154804380a28540515480538082508150))).map Grid.toRows)
private def box36653_13_gram392_run0 : Option (Grid 11) := box36653_13_gram392_run0Rows.map Grid.ofRows
private theorem box36653_13_gram392_run0_eq : (box36653_13_gram386_right.bind (run row36653Orientation.signs 8 0x408660846453605243806520608464536543652053a8604354a1405154804380a180a340a085a052405154804380a28540515480538082508150)) = box36653_13_gram392_run0 := by decide +kernel

private def box36653_13_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram392_run0.bind (run row36653Orientation.signs 8 0x408660846453605243806520608464536543652053a8604354a1405154804380a180a340a085a0524051))).map Grid.toRows)
private def box36653_13_gram392_run8 : Option (Grid 11) := box36653_13_gram392_run8Rows.map Grid.ofRows
private theorem box36653_13_gram392_run8_eq : (box36653_13_gram392_run0.bind (run row36653Orientation.signs 8 0x408660846453605243806520608464536543652053a8604354a1405154804380a180a340a085a0524051)) = box36653_13_gram392_run8 := by decide +kernel

private def box36653_13_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram392_run8.bind (run row36653Orientation.signs 8 0x408660846453605243806520608464536543652053a8604354a1))).map Grid.toRows)
private def box36653_13_gram392_run16 : Option (Grid 11) := box36653_13_gram392_run16Rows.map Grid.ofRows
private theorem box36653_13_gram392_run16_eq : (box36653_13_gram392_run8.bind (run row36653Orientation.signs 8 0x408660846453605243806520608464536543652053a8604354a1)) = box36653_13_gram392_run16 := by decide +kernel

private def box36653_13_gram392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram392_run16.bind (run row36653Orientation.signs 5 0x40866084645360524380))).map Grid.toRows)
private def box36653_13_gram392_run24 : Option (Grid 11) := box36653_13_gram392_run24Rows.map Grid.ofRows
private theorem box36653_13_gram392_run24_eq : (box36653_13_gram392_run16.bind (run row36653Orientation.signs 5 0x40866084645360524380)) = box36653_13_gram392_run24 := by decide +kernel

private theorem box36653_13_gram392_run : box36653_13_gram386_right.bind (run row36653Orientation.signs 29 0x408660846453605243806520608464536543652053a8604354a1405154804380a180a340a085a052405154804380a28540515480538082508150) = box36653_13_gram392_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x408660846453605243806520608464536543652053a8604354a1405154804380a180a340a085a052405154804380a28540515480538082508150 box36653_13_gram392_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x408660846453605243806520608464536543652053a8604354a1405154804380a180a340a085a0524051 box36653_13_gram392_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x408660846453605243806520608464536543652053a8604354a1 box36653_13_gram392_run16_eq (box36653_13_gram392_run24_eq)))

def box36653_13_gram392 : Tree 11 := .close 29 0x408660846453605243806520608464536543652053a8604354a1405154804380a180a340a085a052405154804380a28540515480538082508150
private theorem box36653_13_gram392_checked : box36653_13_gram392.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram386_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram392_run (by decide +kernel)

def box36653_13_gram386 : Tree 11 := .split 3 0x531031808150 5 8 (-76457783358415) box36653_13_gram387 box36653_13_gram392
private theorem box36653_13_gram386_checked : box36653_13_gram386.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram385_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram386_run box36653_13_gram386_left_eq box36653_13_gram386_right_eq box36653_13_gram387_checked box36653_13_gram392_checked

private theorem box36653_13_gram393_run : box36653_13_gram385_right.bind (run row36653Orientation.signs 0 0x0) = box36653_13_gram385_right :=
  run_from_zero row36653Orientation.signs 0 box36653_13_gram385_right

private def box36653_13_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram385_right 0 0 5 8 (-76457783358415) false).map Grid.toRows)
private def box36653_13_gram393_left : Option (Grid 11) := box36653_13_gram393_leftRows.map Grid.ofRows
private theorem box36653_13_gram393_left_eq : splitChild? row36653Orientation.signs box36653_13_gram385_right 0 0 5 8 (-76457783358415) false = box36653_13_gram393_left := by decide +kernel

private def box36653_13_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram385_right 0 0 5 8 (-76457783358415) true).map Grid.toRows)
private def box36653_13_gram393_right : Option (Grid 11) := box36653_13_gram393_rightRows.map Grid.ofRows
private theorem box36653_13_gram393_right_eq : splitChild? row36653Orientation.signs box36653_13_gram385_right 0 0 5 8 (-76457783358415) true = box36653_13_gram393_right := by decide +kernel

private def box36653_13_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram393_left.bind (run row36653Orientation.signs 2 0x31808150))).map Grid.toRows)
private def box36653_13_gram394_run0 : Option (Grid 11) := box36653_13_gram394_run0Rows.map Grid.ofRows
private theorem box36653_13_gram394_run0_eq : (box36653_13_gram393_left.bind (run row36653Orientation.signs 2 0x31808150)) = box36653_13_gram394_run0 := by decide +kernel

private theorem box36653_13_gram394_run : box36653_13_gram393_left.bind (run row36653Orientation.signs 2 0x31808150) = box36653_13_gram394_run0 :=
  box36653_13_gram394_run0_eq

private def box36653_13_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram394_run0 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram394_left : Option (Grid 11) := box36653_13_gram394_leftRows.map Grid.ofRows
private theorem box36653_13_gram394_left_eq : splitChild? row36653Orientation.signs box36653_13_gram394_run0 0 0 0 5 (163102426405524) false = box36653_13_gram394_left := by decide +kernel

private def box36653_13_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram394_run0 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram394_right : Option (Grid 11) := box36653_13_gram394_rightRows.map Grid.ofRows
private theorem box36653_13_gram394_right_eq : splitChild? row36653Orientation.signs box36653_13_gram394_run0 0 0 0 5 (163102426405524) true = box36653_13_gram394_right := by decide +kernel

private def box36653_13_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram394_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a083a350a085a0524380a285538082505310))).map Grid.toRows)
private def box36653_13_gram395_run0 : Option (Grid 11) := box36653_13_gram395_run0Rows.map Grid.ofRows
private theorem box36653_13_gram395_run0_eq : (box36653_13_gram394_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a083a350a085a0524380a285538082505310)) = box36653_13_gram395_run0 := by decide +kernel

private def box36653_13_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram395_run0.bind (run row36653Orientation.signs 4 0x80a5a083a340a083))).map Grid.toRows)
private def box36653_13_gram395_run8 : Option (Grid 11) := box36653_13_gram395_run8Rows.map Grid.ofRows
private theorem box36653_13_gram395_run8_eq : (box36653_13_gram395_run0.bind (run row36653Orientation.signs 4 0x80a5a083a340a083)) = box36653_13_gram395_run8 := by decide +kernel

private theorem box36653_13_gram395_run : box36653_13_gram394_left.bind (run row36653Orientation.signs 12 0x80a5a083a340a083a350a085a0524380a285538082505310) = box36653_13_gram395_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x80a5a083a340a083a350a085a0524380a285538082505310 box36653_13_gram395_run0_eq (box36653_13_gram395_run8_eq)

def box36653_13_gram395 : Tree 11 := .close 12 0x80a5a083a340a083a350a085a0524380a285538082505310
private theorem box36653_13_gram395_checked : box36653_13_gram395.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram394_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram395_run (by decide +kernel)

private def box36653_13_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram394_right.bind (run row36653Orientation.signs 6 0xa052a2854251825021505310))).map Grid.toRows)
private def box36653_13_gram396_run0 : Option (Grid 11) := box36653_13_gram396_run0Rows.map Grid.ofRows
private theorem box36653_13_gram396_run0_eq : (box36653_13_gram394_right.bind (run row36653Orientation.signs 6 0xa052a2854251825021505310)) = box36653_13_gram396_run0 := by decide +kernel

private theorem box36653_13_gram396_run : box36653_13_gram394_right.bind (run row36653Orientation.signs 6 0xa052a2854251825021505310) = box36653_13_gram396_run0 :=
  box36653_13_gram396_run0_eq

private def box36653_13_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram396_run0 0 0 0 8 (88835589508000) false).map Grid.toRows)
private def box36653_13_gram396_left : Option (Grid 11) := box36653_13_gram396_leftRows.map Grid.ofRows
private theorem box36653_13_gram396_left_eq : splitChild? row36653Orientation.signs box36653_13_gram396_run0 0 0 0 8 (88835589508000) false = box36653_13_gram396_left := by decide +kernel

private def box36653_13_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram396_run0 0 0 0 8 (88835589508000) true).map Grid.toRows)
private def box36653_13_gram396_right : Option (Grid 11) := box36653_13_gram396_rightRows.map Grid.ofRows
private theorem box36653_13_gram396_right_eq : splitChild? row36653Orientation.signs box36653_13_gram396_run0 0 0 0 8 (88835589508000) true = box36653_13_gram396_right := by decide +kernel

private def box36653_13_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram396_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085408143808150))).map Grid.toRows)
private def box36653_13_gram397_run0 : Option (Grid 11) := box36653_13_gram397_run0Rows.map Grid.ofRows
private theorem box36653_13_gram397_run0_eq : (box36653_13_gram396_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085408143808150)) = box36653_13_gram397_run0 := by decide +kernel

private theorem box36653_13_gram397_run : box36653_13_gram396_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085408143808150) = box36653_13_gram397_run0 :=
  box36653_13_gram397_run0_eq

def box36653_13_gram397 : Tree 11 := .close 7 0x80a5a083a340a085408143808150
private theorem box36653_13_gram397_checked : box36653_13_gram397.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram396_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram397_run (by decide +kernel)

private def box36653_13_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram396_right.bind (run row36653Orientation.signs 8 0x318431646453615365828162615231428241653154314321612053a84286618464a2a3424231438032104286a685a28564536582408153804380318082508150))).map Grid.toRows)
private def box36653_13_gram398_run0 : Option (Grid 11) := box36653_13_gram398_run0Rows.map Grid.ofRows
private theorem box36653_13_gram398_run0_eq : (box36653_13_gram396_right.bind (run row36653Orientation.signs 8 0x318431646453615365828162615231428241653154314321612053a84286618464a2a3424231438032104286a685a28564536582408153804380318082508150)) = box36653_13_gram398_run0 := by decide +kernel

private def box36653_13_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram398_run0.bind (run row36653Orientation.signs 8 0x318431646453615365828162615231428241653154314321612053a84286618464a2a3424231438032104286a685a285))).map Grid.toRows)
private def box36653_13_gram398_run8 : Option (Grid 11) := box36653_13_gram398_run8Rows.map Grid.ofRows
private theorem box36653_13_gram398_run8_eq : (box36653_13_gram398_run0.bind (run row36653Orientation.signs 8 0x318431646453615365828162615231428241653154314321612053a84286618464a2a3424231438032104286a685a285)) = box36653_13_gram398_run8 := by decide +kernel

private def box36653_13_gram398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram398_run8.bind (run row36653Orientation.signs 8 0x318431646453615365828162615231428241653154314321612053a842866184))).map Grid.toRows)
private def box36653_13_gram398_run16 : Option (Grid 11) := box36653_13_gram398_run16Rows.map Grid.ofRows
private theorem box36653_13_gram398_run16_eq : (box36653_13_gram398_run8.bind (run row36653Orientation.signs 8 0x318431646453615365828162615231428241653154314321612053a842866184)) = box36653_13_gram398_run16 := by decide +kernel

private def box36653_13_gram398_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram398_run16.bind (run row36653Orientation.signs 8 0x31843164645361536582816261523142))).map Grid.toRows)
private def box36653_13_gram398_run24 : Option (Grid 11) := box36653_13_gram398_run24Rows.map Grid.ofRows
private theorem box36653_13_gram398_run24_eq : (box36653_13_gram398_run16.bind (run row36653Orientation.signs 8 0x31843164645361536582816261523142)) = box36653_13_gram398_run24 := by decide +kernel

private theorem box36653_13_gram398_run : box36653_13_gram396_right.bind (run row36653Orientation.signs 32 0x318431646453615365828162615231428241653154314321612053a84286618464a2a3424231438032104286a685a28564536582408153804380318082508150) = box36653_13_gram398_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x318431646453615365828162615231428241653154314321612053a84286618464a2a3424231438032104286a685a28564536582408153804380318082508150 box36653_13_gram398_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x318431646453615365828162615231428241653154314321612053a84286618464a2a3424231438032104286a685a285 box36653_13_gram398_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x318431646453615365828162615231428241653154314321612053a842866184 box36653_13_gram398_run16_eq (box36653_13_gram398_run24_eq)))

def box36653_13_gram398 : Tree 11 := .close 32 0x318431646453615365828162615231428241653154314321612053a84286618464a2a3424231438032104286a685a28564536582408153804380318082508150
private theorem box36653_13_gram398_checked : box36653_13_gram398.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram396_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram398_run (by decide +kernel)

def box36653_13_gram396 : Tree 11 := .split 6 0xa052a2854251825021505310 0 8 (88835589508000) box36653_13_gram397 box36653_13_gram398
private theorem box36653_13_gram396_checked : box36653_13_gram396.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram394_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram396_run box36653_13_gram396_left_eq box36653_13_gram396_right_eq box36653_13_gram397_checked box36653_13_gram398_checked

def box36653_13_gram394 : Tree 11 := .split 2 0x31808150 0 5 (163102426405524) box36653_13_gram395 box36653_13_gram396
private theorem box36653_13_gram394_checked : box36653_13_gram394.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram393_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram394_run box36653_13_gram394_left_eq box36653_13_gram394_right_eq box36653_13_gram395_checked box36653_13_gram396_checked

private def box36653_13_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram393_right.bind (run row36653Orientation.signs 3 0x4380a2858250))).map Grid.toRows)
private def box36653_13_gram399_run0 : Option (Grid 11) := box36653_13_gram399_run0Rows.map Grid.ofRows
private theorem box36653_13_gram399_run0_eq : (box36653_13_gram393_right.bind (run row36653Orientation.signs 3 0x4380a2858250)) = box36653_13_gram399_run0 := by decide +kernel

private theorem box36653_13_gram399_run : box36653_13_gram393_right.bind (run row36653Orientation.signs 3 0x4380a2858250) = box36653_13_gram399_run0 :=
  box36653_13_gram399_run0_eq

private def box36653_13_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram399_run0 0 0 0 5 (163102426405524) false).map Grid.toRows)
private def box36653_13_gram399_left : Option (Grid 11) := box36653_13_gram399_leftRows.map Grid.ofRows
private theorem box36653_13_gram399_left_eq : splitChild? row36653Orientation.signs box36653_13_gram399_run0 0 0 0 5 (163102426405524) false = box36653_13_gram399_left := by decide +kernel

private def box36653_13_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram399_run0 0 0 0 5 (163102426405524) true).map Grid.toRows)
private def box36653_13_gram399_right : Option (Grid 11) := box36653_13_gram399_rightRows.map Grid.ofRows
private theorem box36653_13_gram399_right_eq : splitChild? row36653Orientation.signs box36653_13_gram399_run0 0 0 0 5 (163102426405524) true = box36653_13_gram399_right := by decide +kernel

private def box36653_13_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram399_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a05240818150))).map Grid.toRows)
private def box36653_13_gram400_run0 : Option (Grid 11) := box36653_13_gram400_run0Rows.map Grid.ofRows
private theorem box36653_13_gram400_run0_eq : (box36653_13_gram399_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a05240818150)) = box36653_13_gram400_run0 := by decide +kernel

private theorem box36653_13_gram400_run : box36653_13_gram399_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085a05240818150) = box36653_13_gram400_run0 :=
  box36653_13_gram400_run0_eq

def box36653_13_gram400 : Tree 11 := .close 7 0x80a5a083a340a085a05240818150
private theorem box36653_13_gram400_checked : box36653_13_gram400.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram399_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram400_run (by decide +kernel)

private def box36653_13_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram399_right.bind (run row36653Orientation.signs 8 0x80a5a08380a5a083a380a340a083a340a085a0524380a285408182508150))).map Grid.toRows)
private def box36653_13_gram401_run0 : Option (Grid 11) := box36653_13_gram401_run0Rows.map Grid.ofRows
private theorem box36653_13_gram401_run0_eq : (box36653_13_gram399_right.bind (run row36653Orientation.signs 8 0x80a5a08380a5a083a380a340a083a340a085a0524380a285408182508150)) = box36653_13_gram401_run0 := by decide +kernel

private def box36653_13_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram401_run0.bind (run row36653Orientation.signs 7 0x80a5a08380a5a083a380a340a083))).map Grid.toRows)
private def box36653_13_gram401_run8 : Option (Grid 11) := box36653_13_gram401_run8Rows.map Grid.ofRows
private theorem box36653_13_gram401_run8_eq : (box36653_13_gram401_run0.bind (run row36653Orientation.signs 7 0x80a5a08380a5a083a380a340a083)) = box36653_13_gram401_run8 := by decide +kernel

private theorem box36653_13_gram401_run : box36653_13_gram399_right.bind (run row36653Orientation.signs 15 0x80a5a08380a5a083a380a340a083a340a085a0524380a285408182508150) = box36653_13_gram401_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x80a5a08380a5a083a380a340a083a340a085a0524380a285408182508150 box36653_13_gram401_run0_eq (box36653_13_gram401_run8_eq)

def box36653_13_gram401 : Tree 11 := .close 15 0x80a5a08380a5a083a380a340a083a340a085a0524380a285408182508150
private theorem box36653_13_gram401_checked : box36653_13_gram401.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram399_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram401_run (by decide +kernel)

def box36653_13_gram399 : Tree 11 := .split 3 0x4380a2858250 0 5 (163102426405524) box36653_13_gram400 box36653_13_gram401
private theorem box36653_13_gram399_checked : box36653_13_gram399.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram393_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram399_run box36653_13_gram399_left_eq box36653_13_gram399_right_eq box36653_13_gram400_checked box36653_13_gram401_checked

def box36653_13_gram393 : Tree 11 := .split 0 0x0 5 8 (-76457783358415) box36653_13_gram394 box36653_13_gram399
private theorem box36653_13_gram393_checked : box36653_13_gram393.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram385_right = true :=
  Tree.checkToFrom_split_eq box36653_13_gram393_run box36653_13_gram393_left_eq box36653_13_gram393_right_eq box36653_13_gram394_checked box36653_13_gram399_checked

def box36653_13_gram385 : Tree 11 := .split 0 0x0 0 8 (76457783358413) box36653_13_gram386 box36653_13_gram393
theorem box36653_13_gram385_checked : box36653_13_gram385.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram384_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram385_run box36653_13_gram385_left_eq box36653_13_gram385_right_eq box36653_13_gram386_checked box36653_13_gram393_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
