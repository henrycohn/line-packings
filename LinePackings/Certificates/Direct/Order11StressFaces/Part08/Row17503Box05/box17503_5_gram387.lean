module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram386_left.bind (run row17503Orientation.signs 8 0x91a482a5a285a98082a5a2859041408184a582a5a28591a4a983))).map Grid.toRows)
private def box17503_5_gram387_run0 : Option (Grid 11) := box17503_5_gram387_run0Rows.map Grid.ofRows
private theorem box17503_5_gram387_run0_eq : (box17503_5_gram386_left.bind (run row17503Orientation.signs 8 0x91a482a5a285a98082a5a2859041408184a582a5a28591a4a983)) = box17503_5_gram387_run0 := by decide +kernel

private def box17503_5_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram387_run0.bind (run row17503Orientation.signs 5 0x91a482a5a285a98082a5))).map Grid.toRows)
private def box17503_5_gram387_run8 : Option (Grid 11) := box17503_5_gram387_run8Rows.map Grid.ofRows
private theorem box17503_5_gram387_run8_eq : (box17503_5_gram387_run0.bind (run row17503Orientation.signs 5 0x91a482a5a285a98082a5)) = box17503_5_gram387_run8 := by decide +kernel

private theorem box17503_5_gram387_run : box17503_5_gram386_left.bind (run row17503Orientation.signs 13 0x91a482a5a285a98082a5a2859041408184a582a5a28591a4a983) = box17503_5_gram387_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91a482a5a285a98082a5a2859041408184a582a5a28591a4a983 box17503_5_gram387_run0_eq (box17503_5_gram387_run8_eq)

private def box17503_5_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram387_run8 0 0 1 8 (48432248166740) false).map Grid.toRows)
private def box17503_5_gram387_left : Option (Grid 11) := box17503_5_gram387_leftRows.map Grid.ofRows
private theorem box17503_5_gram387_left_eq : splitChild? row17503Orientation.signs box17503_5_gram387_run8 0 0 1 8 (48432248166740) false = box17503_5_gram387_left := by decide +kernel

private def box17503_5_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram387_run8 0 0 1 8 (48432248166740) true).map Grid.toRows)
private def box17503_5_gram387_right : Option (Grid 11) := box17503_5_gram387_rightRows.map Grid.ofRows
private theorem box17503_5_gram387_right_eq : splitChild? row17503Orientation.signs box17503_5_gram387_run8 0 0 1 8 (48432248166740) true = box17503_5_gram387_right := by decide +kernel

private def box17503_5_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram387_left.bind (run row17503Orientation.signs 7 0x6120321043817081904187312180))).map Grid.toRows)
private def box17503_5_gram388_run0 : Option (Grid 11) := box17503_5_gram388_run0Rows.map Grid.ofRows
private theorem box17503_5_gram388_run0_eq : (box17503_5_gram387_left.bind (run row17503Orientation.signs 7 0x6120321043817081904187312180)) = box17503_5_gram388_run0 := by decide +kernel

private theorem box17503_5_gram388_run : box17503_5_gram387_left.bind (run row17503Orientation.signs 7 0x6120321043817081904187312180) = box17503_5_gram388_run0 :=
  box17503_5_gram388_run0_eq

private def box17503_5_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram388_run0 0 0 1 10 (171261116067000) false).map Grid.toRows)
private def box17503_5_gram388_left : Option (Grid 11) := box17503_5_gram388_leftRows.map Grid.ofRows
private theorem box17503_5_gram388_left_eq : splitChild? row17503Orientation.signs box17503_5_gram388_run0 0 0 1 10 (171261116067000) false = box17503_5_gram388_left := by decide +kernel

private def box17503_5_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram388_run0 0 0 1 10 (171261116067000) true).map Grid.toRows)
private def box17503_5_gram388_right : Option (Grid 11) := box17503_5_gram388_rightRows.map Grid.ofRows
private theorem box17503_5_gram388_right_eq : splitChild? row17503Orientation.signs box17503_5_gram388_run0 0 0 1 10 (171261116067000) true = box17503_5_gram388_right := by decide +kernel

private def box17503_5_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram388_left.bind (run row17503Orientation.signs 8 0x4081843143104081843143104081843143104081843143104081843143104081843143104081a071))).map Grid.toRows)
private def box17503_5_gram389_run0 : Option (Grid 11) := box17503_5_gram389_run0Rows.map Grid.ofRows
private theorem box17503_5_gram389_run0_eq : (box17503_5_gram388_left.bind (run row17503Orientation.signs 8 0x4081843143104081843143104081843143104081843143104081843143104081843143104081a071)) = box17503_5_gram389_run0 := by decide +kernel

private def box17503_5_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram389_run0.bind (run row17503Orientation.signs 8 0x408184314310408184314310408184314310408184314310))).map Grid.toRows)
private def box17503_5_gram389_run8 : Option (Grid 11) := box17503_5_gram389_run8Rows.map Grid.ofRows
private theorem box17503_5_gram389_run8_eq : (box17503_5_gram389_run0.bind (run row17503Orientation.signs 8 0x408184314310408184314310408184314310408184314310)) = box17503_5_gram389_run8 := by decide +kernel

private def box17503_5_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram389_run8.bind (run row17503Orientation.signs 4 0x4081843143104081))).map Grid.toRows)
private def box17503_5_gram389_run16 : Option (Grid 11) := box17503_5_gram389_run16Rows.map Grid.ofRows
private theorem box17503_5_gram389_run16_eq : (box17503_5_gram389_run8.bind (run row17503Orientation.signs 4 0x4081843143104081)) = box17503_5_gram389_run16 := by decide +kernel

private theorem box17503_5_gram389_run : box17503_5_gram388_left.bind (run row17503Orientation.signs 20 0x4081843143104081843143104081843143104081843143104081843143104081843143104081a071) = box17503_5_gram389_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x4081843143104081843143104081843143104081843143104081843143104081843143104081a071 box17503_5_gram389_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x408184314310408184314310408184314310408184314310 box17503_5_gram389_run8_eq (box17503_5_gram389_run16_eq))

private def box17503_5_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram389_run16 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram389_left : Option (Grid 11) := box17503_5_gram389_leftRows.map Grid.ofRows
private theorem box17503_5_gram389_left_eq : splitChild? row17503Orientation.signs box17503_5_gram389_run16 0 0 8 10 (-171261116067001) false = box17503_5_gram389_left := by decide +kernel

private def box17503_5_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram389_run16 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram389_right : Option (Grid 11) := box17503_5_gram389_rightRows.map Grid.ofRows
private theorem box17503_5_gram389_right_eq : splitChild? row17503Orientation.signs box17503_5_gram389_run16 0 0 8 10 (-171261116067001) true = box17503_5_gram389_right := by decide +kernel

private def box17503_5_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram389_left.bind (run row17503Orientation.signs 8 0x428682a5a285869264829281428082408420429692a491a4408184a0a98064804280a0434081904184a064204310a385a0434081867184a04280431053a8a38561944281408184a0421053a8a38591a44081a34184a0a980))).map Grid.toRows)
private def box17503_5_gram390_run0 : Option (Grid 11) := box17503_5_gram390_run0Rows.map Grid.ofRows
private theorem box17503_5_gram390_run0_eq : (box17503_5_gram389_left.bind (run row17503Orientation.signs 8 0x428682a5a285869264829281428082408420429692a491a4408184a0a98064804280a0434081904184a064204310a385a0434081867184a04280431053a8a38561944281408184a0421053a8a38591a44081a34184a0a980)) = box17503_5_gram390_run0 := by decide +kernel

private def box17503_5_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram390_run0.bind (run row17503Orientation.signs 8 0x428682a5a285869264829281428082408420429692a491a4408184a0a98064804280a0434081904184a064204310a385a0434081867184a04280431053a8a38561944281408184a0))).map Grid.toRows)
private def box17503_5_gram390_run8 : Option (Grid 11) := box17503_5_gram390_run8Rows.map Grid.ofRows
private theorem box17503_5_gram390_run8_eq : (box17503_5_gram390_run0.bind (run row17503Orientation.signs 8 0x428682a5a285869264829281428082408420429692a491a4408184a0a98064804280a0434081904184a064204310a385a0434081867184a04280431053a8a38561944281408184a0)) = box17503_5_gram390_run8 := by decide +kernel

private def box17503_5_gram390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram390_run8.bind (run row17503Orientation.signs 8 0x428682a5a285869264829281428082408420429692a491a4408184a0a98064804280a0434081904184a064204310a385a0434081867184a0))).map Grid.toRows)
private def box17503_5_gram390_run16 : Option (Grid 11) := box17503_5_gram390_run16Rows.map Grid.ofRows
private theorem box17503_5_gram390_run16_eq : (box17503_5_gram390_run8.bind (run row17503Orientation.signs 8 0x428682a5a285869264829281428082408420429692a491a4408184a0a98064804280a0434081904184a064204310a385a0434081867184a0)) = box17503_5_gram390_run16 := by decide +kernel

private def box17503_5_gram390_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram390_run16.bind (run row17503Orientation.signs 8 0x428682a5a285869264829281428082408420429692a491a4408184a0a98064804280a04340819041))).map Grid.toRows)
private def box17503_5_gram390_run24 : Option (Grid 11) := box17503_5_gram390_run24Rows.map Grid.ofRows
private theorem box17503_5_gram390_run24_eq : (box17503_5_gram390_run16.bind (run row17503Orientation.signs 8 0x428682a5a285869264829281428082408420429692a491a4408184a0a98064804280a04340819041)) = box17503_5_gram390_run24 := by decide +kernel

private def box17503_5_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram390_run24.bind (run row17503Orientation.signs 8 0x428682a5a285869264829281428082408420429692a491a4))).map Grid.toRows)
private def box17503_5_gram390_run32 : Option (Grid 11) := box17503_5_gram390_run32Rows.map Grid.ofRows
private theorem box17503_5_gram390_run32_eq : (box17503_5_gram390_run24.bind (run row17503Orientation.signs 8 0x428682a5a285869264829281428082408420429692a491a4)) = box17503_5_gram390_run32 := by decide +kernel

private def box17503_5_gram390_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram390_run32.bind (run row17503Orientation.signs 4 0x428682a5a2858692))).map Grid.toRows)
private def box17503_5_gram390_run40 : Option (Grid 11) := box17503_5_gram390_run40Rows.map Grid.ofRows
private theorem box17503_5_gram390_run40_eq : (box17503_5_gram390_run32.bind (run row17503Orientation.signs 4 0x428682a5a2858692)) = box17503_5_gram390_run40 := by decide +kernel

private theorem box17503_5_gram390_run : box17503_5_gram389_left.bind (run row17503Orientation.signs 44 0x428682a5a285869264829281428082408420429692a491a4408184a0a98064804280a0434081904184a064204310a385a0434081867184a04280431053a8a38561944281408184a0421053a8a38591a44081a34184a0a980) = box17503_5_gram390_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x428682a5a285869264829281428082408420429692a491a4408184a0a98064804280a0434081904184a064204310a385a0434081867184a04280431053a8a38561944281408184a0421053a8a38591a44081a34184a0a980 box17503_5_gram390_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x428682a5a285869264829281428082408420429692a491a4408184a0a98064804280a0434081904184a064204310a385a0434081867184a04280431053a8a38561944281408184a0 box17503_5_gram390_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x428682a5a285869264829281428082408420429692a491a4408184a0a98064804280a0434081904184a064204310a385a0434081867184a0 box17503_5_gram390_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x428682a5a285869264829281428082408420429692a491a4408184a0a98064804280a04340819041 box17503_5_gram390_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x428682a5a285869264829281428082408420429692a491a4 box17503_5_gram390_run32_eq (box17503_5_gram390_run40_eq)))))

def box17503_5_gram390 : Tree 11 := .close 44 0x428682a5a285869264829281428082408420429692a491a4408184a0a98064804280a0434081904184a064204310a385a0434081867184a04280431053a8a38561944281408184a0421053a8a38591a44081a34184a0a980
private theorem box17503_5_gram390_checked : box17503_5_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram389_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram390_run (by decide +kernel)

private def box17503_5_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram389_right.bind (run row17503Orientation.signs 8 0x4310408184314310619440818431431091a48671a98061949081))).map Grid.toRows)
private def box17503_5_gram391_run0 : Option (Grid 11) := box17503_5_gram391_run0Rows.map Grid.ofRows
private theorem box17503_5_gram391_run0_eq : (box17503_5_gram389_right.bind (run row17503Orientation.signs 8 0x4310408184314310619440818431431091a48671a98061949081)) = box17503_5_gram391_run0 := by decide +kernel

private def box17503_5_gram391_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram391_run0.bind (run row17503Orientation.signs 5 0x43104081843143106194))).map Grid.toRows)
private def box17503_5_gram391_run8 : Option (Grid 11) := box17503_5_gram391_run8Rows.map Grid.ofRows
private theorem box17503_5_gram391_run8_eq : (box17503_5_gram391_run0.bind (run row17503Orientation.signs 5 0x43104081843143106194)) = box17503_5_gram391_run8 := by decide +kernel

private theorem box17503_5_gram391_run : box17503_5_gram389_right.bind (run row17503Orientation.signs 13 0x4310408184314310619440818431431091a48671a98061949081) = box17503_5_gram391_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x4310408184314310619440818431431091a48671a98061949081 box17503_5_gram391_run0_eq (box17503_5_gram391_run8_eq)

private def box17503_5_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram391_run8 0 0 1 8 (23704802140143) false).map Grid.toRows)
private def box17503_5_gram391_left : Option (Grid 11) := box17503_5_gram391_leftRows.map Grid.ofRows
private theorem box17503_5_gram391_left_eq : splitChild? row17503Orientation.signs box17503_5_gram391_run8 0 0 1 8 (23704802140143) false = box17503_5_gram391_left := by decide +kernel

private def box17503_5_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram391_run8 0 0 1 8 (23704802140143) true).map Grid.toRows)
private def box17503_5_gram391_right : Option (Grid 11) := box17503_5_gram391_rightRows.map Grid.ofRows
private theorem box17503_5_gram391_right_eq : splitChild? row17503Orientation.signs box17503_5_gram391_run8 0 0 1 8 (23704802140143) true = box17503_5_gram391_right := by decide +kernel

private def box17503_5_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram391_left.bind (run row17503Orientation.signs 8 0xa84184214280218082404210429664819281408186718041873184312180))).map Grid.toRows)
private def box17503_5_gram392_run0 : Option (Grid 11) := box17503_5_gram392_run0Rows.map Grid.ofRows
private theorem box17503_5_gram392_run0_eq : (box17503_5_gram391_left.bind (run row17503Orientation.signs 8 0xa84184214280218082404210429664819281408186718041873184312180)) = box17503_5_gram392_run0 := by decide +kernel

private def box17503_5_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram392_run0.bind (run row17503Orientation.signs 7 0xa841842142802180824042104296))).map Grid.toRows)
private def box17503_5_gram392_run8 : Option (Grid 11) := box17503_5_gram392_run8Rows.map Grid.ofRows
private theorem box17503_5_gram392_run8_eq : (box17503_5_gram392_run0.bind (run row17503Orientation.signs 7 0xa841842142802180824042104296)) = box17503_5_gram392_run8 := by decide +kernel

private theorem box17503_5_gram392_run : box17503_5_gram391_left.bind (run row17503Orientation.signs 15 0xa84184214280218082404210429664819281408186718041873184312180) = box17503_5_gram392_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa84184214280218082404210429664819281408186718041873184312180 box17503_5_gram392_run0_eq (box17503_5_gram392_run8_eq)

def box17503_5_gram392 : Tree 11 := .close 15 0xa84184214280218082404210429664819281408186718041873184312180
private theorem box17503_5_gram392_checked : box17503_5_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram391_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram392_run (by decide +kernel)

private def box17503_5_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram391_right.bind (run row17503Orientation.signs 8 0x2176619472816480918061209062928140818671849021806084906284a192816081408180312180))).map Grid.toRows)
private def box17503_5_gram393_run0 : Option (Grid 11) := box17503_5_gram393_run0Rows.map Grid.ofRows
private theorem box17503_5_gram393_run0_eq : (box17503_5_gram391_right.bind (run row17503Orientation.signs 8 0x2176619472816480918061209062928140818671849021806084906284a192816081408180312180)) = box17503_5_gram393_run0 := by decide +kernel

private def box17503_5_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram393_run0.bind (run row17503Orientation.signs 8 0x217661947281648091806120906292814081867184902180))).map Grid.toRows)
private def box17503_5_gram393_run8 : Option (Grid 11) := box17503_5_gram393_run8Rows.map Grid.ofRows
private theorem box17503_5_gram393_run8_eq : (box17503_5_gram393_run0.bind (run row17503Orientation.signs 8 0x217661947281648091806120906292814081867184902180)) = box17503_5_gram393_run8 := by decide +kernel

private def box17503_5_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram393_run8.bind (run row17503Orientation.signs 4 0x2176619472816480))).map Grid.toRows)
private def box17503_5_gram393_run16 : Option (Grid 11) := box17503_5_gram393_run16Rows.map Grid.ofRows
private theorem box17503_5_gram393_run16_eq : (box17503_5_gram393_run8.bind (run row17503Orientation.signs 4 0x2176619472816480)) = box17503_5_gram393_run16 := by decide +kernel

private theorem box17503_5_gram393_run : box17503_5_gram391_right.bind (run row17503Orientation.signs 20 0x2176619472816480918061209062928140818671849021806084906284a192816081408180312180) = box17503_5_gram393_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x2176619472816480918061209062928140818671849021806084906284a192816081408180312180 box17503_5_gram393_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x217661947281648091806120906292814081867184902180 box17503_5_gram393_run8_eq (box17503_5_gram393_run16_eq))

def box17503_5_gram393 : Tree 11 := .close 20 0x2176619472816480918061209062928140818671849021806084906284a192816081408180312180
private theorem box17503_5_gram393_checked : box17503_5_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram391_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram393_run (by decide +kernel)

def box17503_5_gram391 : Tree 11 := .split 13 0x4310408184314310619440818431431091a48671a98061949081 1 8 (23704802140143) box17503_5_gram392 box17503_5_gram393
private theorem box17503_5_gram391_checked : box17503_5_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram389_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram391_run box17503_5_gram391_left_eq box17503_5_gram391_right_eq box17503_5_gram392_checked box17503_5_gram393_checked

def box17503_5_gram389 : Tree 11 := .split 20 0x4081843143104081843143104081843143104081843143104081843143104081843143104081a071 8 10 (-171261116067001) box17503_5_gram390 box17503_5_gram391
private theorem box17503_5_gram389_checked : box17503_5_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram388_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram389_run box17503_5_gram389_left_eq box17503_5_gram389_right_eq box17503_5_gram390_checked box17503_5_gram391_checked

private def box17503_5_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram388_right.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a980431097819081408184314310a38591a440818431a980431053a8a385908140818431431053a8a38591a440818431a980431090814081a341843143104081a071a041))).map Grid.toRows)
private def box17503_5_gram394_run0 : Option (Grid 11) := box17503_5_gram394_run0Rows.map Grid.ofRows
private theorem box17503_5_gram394_run0_eq : (box17503_5_gram388_right.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a980431097819081408184314310a38591a440818431a980431053a8a385908140818431431053a8a38591a440818431a980431090814081a341843143104081a071a041)) = box17503_5_gram394_run0 := by decide +kernel

private def box17503_5_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram394_run0.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a980431097819081408184314310a38591a440818431a980431053a8a385908140818431431053a8a38591a440818431a9804310))).map Grid.toRows)
private def box17503_5_gram394_run8 : Option (Grid 11) := box17503_5_gram394_run8Rows.map Grid.ofRows
private theorem box17503_5_gram394_run8_eq : (box17503_5_gram394_run0.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a980431097819081408184314310a38591a440818431a980431053a8a385908140818431431053a8a38591a440818431a9804310)) = box17503_5_gram394_run8 := by decide +kernel

private def box17503_5_gram394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram394_run8.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a980431097819081408184314310a38591a440818431a980431053a8a385908140818431))).map Grid.toRows)
private def box17503_5_gram394_run16 : Option (Grid 11) := box17503_5_gram394_run16Rows.map Grid.ofRows
private theorem box17503_5_gram394_run16_eq : (box17503_5_gram394_run8.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a980431097819081408184314310a38591a440818431a980431053a8a385908140818431)) = box17503_5_gram394_run16 := by decide +kernel

private def box17503_5_gram394_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram394_run16.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a980431097819081408184314310a38591a44081))).map Grid.toRows)
private def box17503_5_gram394_run24 : Option (Grid 11) := box17503_5_gram394_run24Rows.map Grid.ofRows
private theorem box17503_5_gram394_run24_eq : (box17503_5_gram394_run16.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a980431097819081408184314310a38591a44081)) = box17503_5_gram394_run24 := by decide +kernel

private def box17503_5_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram394_run24.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a9804310))).map Grid.toRows)
private def box17503_5_gram394_run32 : Option (Grid 11) := box17503_5_gram394_run32Rows.map Grid.ofRows
private theorem box17503_5_gram394_run32_eq : (box17503_5_gram394_run24.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a9804310)) = box17503_5_gram394_run32 := by decide +kernel

private def box17503_5_gram394_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram394_run32.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a385619490629081608140818671927184314310))).map Grid.toRows)
private def box17503_5_gram394_run40 : Option (Grid 11) := box17503_5_gram394_run40Rows.map Grid.ofRows
private theorem box17503_5_gram394_run40_eq : (box17503_5_gram394_run32.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a385619490629081608140818671927184314310)) = box17503_5_gram394_run40 := by decide +kernel

private def box17503_5_gram394_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram394_run40.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a3856194))).map Grid.toRows)
private def box17503_5_gram394_run48 : Option (Grid 11) := box17503_5_gram394_run48Rows.map Grid.ofRows
private theorem box17503_5_gram394_run48_eq : (box17503_5_gram394_run40.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a3856194)) = box17503_5_gram394_run48 := by decide +kernel

private def box17503_5_gram394_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram394_run48.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431))).map Grid.toRows)
private def box17503_5_gram394_run56 : Option (Grid 11) := box17503_5_gram394_run56Rows.map Grid.ofRows
private theorem box17503_5_gram394_run56_eq : (box17503_5_gram394_run48.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431)) = box17503_5_gram394_run56 := by decide +kernel

private def box17503_5_gram394_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram394_run56.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a980))).map Grid.toRows)
private def box17503_5_gram394_run64 : Option (Grid 11) := box17503_5_gram394_run64Rows.map Grid.ofRows
private theorem box17503_5_gram394_run64_eq : (box17503_5_gram394_run56.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a980)) = box17503_5_gram394_run64 := by decide +kernel

private def box17503_5_gram394_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram394_run64.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271))).map Grid.toRows)
private def box17503_5_gram394_run72 : Option (Grid 11) := box17503_5_gram394_run72Rows.map Grid.ofRows
private theorem box17503_5_gram394_run72_eq : (box17503_5_gram394_run64.bind (run row17503Orientation.signs 8 0x53a86194906290816081408186719271)) = box17503_5_gram394_run72 := by decide +kernel

private theorem box17503_5_gram394_run : box17503_5_gram388_right.bind (run row17503Orientation.signs 80 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a980431097819081408184314310a38591a440818431a980431053a8a385908140818431431053a8a38591a440818431a980431090814081a341843143104081a071a041) = box17503_5_gram394_run72 :=
  run_from_eq row17503Orientation.signs 8 72 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a980431097819081408184314310a38591a440818431a980431053a8a385908140818431431053a8a38591a440818431a980431090814081a341843143104081a071a041 box17503_5_gram394_run0_eq (run_from_eq row17503Orientation.signs 8 64 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a980431097819081408184314310a38591a440818431a980431053a8a385908140818431431053a8a38591a440818431a9804310 box17503_5_gram394_run8_eq (run_from_eq row17503Orientation.signs 8 56 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a980431097819081408184314310a38591a440818431a980431053a8a385908140818431 box17503_5_gram394_run16_eq (run_from_eq row17503Orientation.signs 8 48 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a980431097819081408184314310a38591a44081 box17503_5_gram394_run24_eq (run_from_eq row17503Orientation.signs 8 40 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a9804310 box17503_5_gram394_run32_eq (run_from_eq row17503Orientation.signs 8 32 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a385619490629081608140818671927184314310 box17503_5_gram394_run40_eq (run_from_eq row17503Orientation.signs 8 24 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a3856194 box17503_5_gram394_run48_eq (run_from_eq row17503Orientation.signs 8 16 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431 box17503_5_gram394_run56_eq (run_from_eq row17503Orientation.signs 8 8 0x53a86194906290816081408186719271a3418431431091a4619440818431a980 box17503_5_gram394_run64_eq (box17503_5_gram394_run72_eq)))))))))

private def box17503_5_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram394_run72 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram394_left : Option (Grid 11) := box17503_5_gram394_leftRows.map Grid.ofRows
private theorem box17503_5_gram394_left_eq : splitChild? row17503Orientation.signs box17503_5_gram394_run72 0 0 8 10 (-171261116067001) false = box17503_5_gram394_left := by decide +kernel

private def box17503_5_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram394_run72 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram394_right : Option (Grid 11) := box17503_5_gram394_rightRows.map Grid.ofRows
private theorem box17503_5_gram394_right_eq : splitChild? row17503Orientation.signs box17503_5_gram394_run72 0 0 8 10 (-171261116067001) true = box17503_5_gram394_right := by decide +kernel

private def box17503_5_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram394_left.bind (run row17503Orientation.signs 8 0x8642862142802180824084206420429682a56194a253428140819271a34184a064804310421084a964a953a891a8a38591a440818671a34184a0a9804310))).map Grid.toRows)
private def box17503_5_gram395_run0 : Option (Grid 11) := box17503_5_gram395_run0Rows.map Grid.ofRows
private theorem box17503_5_gram395_run0_eq : (box17503_5_gram394_left.bind (run row17503Orientation.signs 8 0x8642862142802180824084206420429682a56194a253428140819271a34184a064804310421084a964a953a891a8a38591a440818671a34184a0a9804310)) = box17503_5_gram395_run0 := by decide +kernel

private def box17503_5_gram395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram395_run0.bind (run row17503Orientation.signs 8 0x8642862142802180824084206420429682a56194a253428140819271a34184a064804310421084a964a953a891a8))).map Grid.toRows)
private def box17503_5_gram395_run8 : Option (Grid 11) := box17503_5_gram395_run8Rows.map Grid.ofRows
private theorem box17503_5_gram395_run8_eq : (box17503_5_gram395_run0.bind (run row17503Orientation.signs 8 0x8642862142802180824084206420429682a56194a253428140819271a34184a064804310421084a964a953a891a8)) = box17503_5_gram395_run8 := by decide +kernel

private def box17503_5_gram395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram395_run8.bind (run row17503Orientation.signs 8 0x8642862142802180824084206420429682a56194a253428140819271a341))).map Grid.toRows)
private def box17503_5_gram395_run16 : Option (Grid 11) := box17503_5_gram395_run16Rows.map Grid.ofRows
private theorem box17503_5_gram395_run16_eq : (box17503_5_gram395_run8.bind (run row17503Orientation.signs 8 0x8642862142802180824084206420429682a56194a253428140819271a341)) = box17503_5_gram395_run16 := by decide +kernel

private def box17503_5_gram395_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram395_run16.bind (run row17503Orientation.signs 7 0x8642862142802180824084206420))).map Grid.toRows)
private def box17503_5_gram395_run24 : Option (Grid 11) := box17503_5_gram395_run24Rows.map Grid.ofRows
private theorem box17503_5_gram395_run24_eq : (box17503_5_gram395_run16.bind (run row17503Orientation.signs 7 0x8642862142802180824084206420)) = box17503_5_gram395_run24 := by decide +kernel

private theorem box17503_5_gram395_run : box17503_5_gram394_left.bind (run row17503Orientation.signs 31 0x8642862142802180824084206420429682a56194a253428140819271a34184a064804310421084a964a953a891a8a38591a440818671a34184a0a9804310) = box17503_5_gram395_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8642862142802180824084206420429682a56194a253428140819271a34184a064804310421084a964a953a891a8a38591a440818671a34184a0a9804310 box17503_5_gram395_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8642862142802180824084206420429682a56194a253428140819271a34184a064804310421084a964a953a891a8 box17503_5_gram395_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8642862142802180824084206420429682a56194a253428140819271a341 box17503_5_gram395_run16_eq (box17503_5_gram395_run24_eq)))

def box17503_5_gram395 : Tree 11 := .close 31 0x8642862142802180824084206420429682a56194a253428140819271a34184a064804310421084a964a953a891a8a38591a440818671a34184a0a9804310
private theorem box17503_5_gram395_checked : box17503_5_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram394_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram395_run (by decide +kernel)

private def box17503_5_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram394_right.bind (run row17503Orientation.signs 5 0x42a0218082a5a25353a8))).map Grid.toRows)
private def box17503_5_gram396_run0 : Option (Grid 11) := box17503_5_gram396_run0Rows.map Grid.ofRows
private theorem box17503_5_gram396_run0_eq : (box17503_5_gram394_right.bind (run row17503Orientation.signs 5 0x42a0218082a5a25353a8)) = box17503_5_gram396_run0 := by decide +kernel

private theorem box17503_5_gram396_run : box17503_5_gram394_right.bind (run row17503Orientation.signs 5 0x42a0218082a5a25353a8) = box17503_5_gram396_run0 :=
  box17503_5_gram396_run0_eq

private def box17503_5_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram396_run0 0 0 1 8 (23704802140143) false).map Grid.toRows)
private def box17503_5_gram396_left : Option (Grid 11) := box17503_5_gram396_leftRows.map Grid.ofRows
private theorem box17503_5_gram396_left_eq : splitChild? row17503Orientation.signs box17503_5_gram396_run0 0 0 1 8 (23704802140143) false = box17503_5_gram396_left := by decide +kernel

private def box17503_5_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram396_run0 0 0 1 8 (23704802140143) true).map Grid.toRows)
private def box17503_5_gram396_right : Option (Grid 11) := box17503_5_gram396_rightRows.map Grid.ofRows
private theorem box17503_5_gram396_right_eq : splitChild? row17503Orientation.signs box17503_5_gram396_run0 0 0 1 8 (23704802140143) true = box17503_5_gram396_right := by decide +kernel

private def box17503_5_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram396_left.bind (run row17503Orientation.signs 8 0x824184212180429682a5a2536481a38142818671927180418731843121806120))).map Grid.toRows)
private def box17503_5_gram397_run0 : Option (Grid 11) := box17503_5_gram397_run0Rows.map Grid.ofRows
private theorem box17503_5_gram397_run0_eq : (box17503_5_gram396_left.bind (run row17503Orientation.signs 8 0x824184212180429682a5a2536481a38142818671927180418731843121806120)) = box17503_5_gram397_run0 := by decide +kernel

private def box17503_5_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram397_run0.bind (run row17503Orientation.signs 8 0x824184212180429682a5a2536481a381))).map Grid.toRows)
private def box17503_5_gram397_run8 : Option (Grid 11) := box17503_5_gram397_run8Rows.map Grid.ofRows
private theorem box17503_5_gram397_run8_eq : (box17503_5_gram397_run0.bind (run row17503Orientation.signs 8 0x824184212180429682a5a2536481a381)) = box17503_5_gram397_run8 := by decide +kernel

private theorem box17503_5_gram397_run : box17503_5_gram396_left.bind (run row17503Orientation.signs 16 0x824184212180429682a5a2536481a38142818671927180418731843121806120) = box17503_5_gram397_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x824184212180429682a5a2536481a38142818671927180418731843121806120 box17503_5_gram397_run0_eq (box17503_5_gram397_run8_eq)

def box17503_5_gram397 : Tree 11 := .close 16 0x824184212180429682a5a2536481a38142818671927180418731843121806120
private theorem box17503_5_gram397_checked : box17503_5_gram397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram396_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram397_run (by decide +kernel)

private def box17503_5_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram396_right.bind (run row17503Orientation.signs 8 0x8062829192818671827172616120729691a461946084408186718490a980918021806420612090629281428190816081408180312180))).map Grid.toRows)
private def box17503_5_gram398_run0 : Option (Grid 11) := box17503_5_gram398_run0Rows.map Grid.ofRows
private theorem box17503_5_gram398_run0_eq : (box17503_5_gram396_right.bind (run row17503Orientation.signs 8 0x8062829192818671827172616120729691a461946084408186718490a980918021806420612090629281428190816081408180312180)) = box17503_5_gram398_run0 := by decide +kernel

private def box17503_5_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram398_run0.bind (run row17503Orientation.signs 8 0x8062829192818671827172616120729691a461946084408186718490a9809180218064206120))).map Grid.toRows)
private def box17503_5_gram398_run8 : Option (Grid 11) := box17503_5_gram398_run8Rows.map Grid.ofRows
private theorem box17503_5_gram398_run8_eq : (box17503_5_gram398_run0.bind (run row17503Orientation.signs 8 0x8062829192818671827172616120729691a461946084408186718490a9809180218064206120)) = box17503_5_gram398_run8 := by decide +kernel

private def box17503_5_gram398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram398_run8.bind (run row17503Orientation.signs 8 0x8062829192818671827172616120729691a461946084))).map Grid.toRows)
private def box17503_5_gram398_run16 : Option (Grid 11) := box17503_5_gram398_run16Rows.map Grid.ofRows
private theorem box17503_5_gram398_run16_eq : (box17503_5_gram398_run8.bind (run row17503Orientation.signs 8 0x8062829192818671827172616120729691a461946084)) = box17503_5_gram398_run16 := by decide +kernel

private def box17503_5_gram398_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram398_run16.bind (run row17503Orientation.signs 3 0x806282919281))).map Grid.toRows)
private def box17503_5_gram398_run24 : Option (Grid 11) := box17503_5_gram398_run24Rows.map Grid.ofRows
private theorem box17503_5_gram398_run24_eq : (box17503_5_gram398_run16.bind (run row17503Orientation.signs 3 0x806282919281)) = box17503_5_gram398_run24 := by decide +kernel

private theorem box17503_5_gram398_run : box17503_5_gram396_right.bind (run row17503Orientation.signs 27 0x8062829192818671827172616120729691a461946084408186718490a980918021806420612090629281428190816081408180312180) = box17503_5_gram398_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8062829192818671827172616120729691a461946084408186718490a980918021806420612090629281428190816081408180312180 box17503_5_gram398_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8062829192818671827172616120729691a461946084408186718490a9809180218064206120 box17503_5_gram398_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8062829192818671827172616120729691a461946084 box17503_5_gram398_run16_eq (box17503_5_gram398_run24_eq)))

def box17503_5_gram398 : Tree 11 := .close 27 0x8062829192818671827172616120729691a461946084408186718490a980918021806420612090629281428190816081408180312180
private theorem box17503_5_gram398_checked : box17503_5_gram398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram396_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram398_run (by decide +kernel)

def box17503_5_gram396 : Tree 11 := .split 5 0x42a0218082a5a25353a8 1 8 (23704802140143) box17503_5_gram397 box17503_5_gram398
private theorem box17503_5_gram396_checked : box17503_5_gram396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram394_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram396_run box17503_5_gram396_left_eq box17503_5_gram396_right_eq box17503_5_gram397_checked box17503_5_gram398_checked

def box17503_5_gram394 : Tree 11 := .split 80 0x53a86194906290816081408186719271a3418431431091a4619440818431a98043109062978190816081408192718431431091a440818431a9804310a38561949062908160814081867192718431431053a891a461944081a3418431a980431097819081408184314310a38591a440818431a980431053a8a385908140818431431053a8a38591a440818431a980431090814081a341843143104081a071a041 8 10 (-171261116067001) box17503_5_gram395 box17503_5_gram396
private theorem box17503_5_gram394_checked : box17503_5_gram394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram388_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram394_run box17503_5_gram394_left_eq box17503_5_gram394_right_eq box17503_5_gram395_checked box17503_5_gram396_checked

def box17503_5_gram388 : Tree 11 := .split 7 0x6120321043817081904187312180 1 10 (171261116067000) box17503_5_gram389 box17503_5_gram394
private theorem box17503_5_gram388_checked : box17503_5_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram387_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram388_run box17503_5_gram388_left_eq box17503_5_gram388_right_eq box17503_5_gram389_checked box17503_5_gram394_checked

private def box17503_5_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram387_right.bind (run row17503Orientation.signs 5 0x21806120321080312180))).map Grid.toRows)
private def box17503_5_gram399_run0 : Option (Grid 11) := box17503_5_gram399_run0Rows.map Grid.ofRows
private theorem box17503_5_gram399_run0_eq : (box17503_5_gram387_right.bind (run row17503Orientation.signs 5 0x21806120321080312180)) = box17503_5_gram399_run0 := by decide +kernel

private theorem box17503_5_gram399_run : box17503_5_gram387_right.bind (run row17503Orientation.signs 5 0x21806120321080312180) = box17503_5_gram399_run0 :=
  box17503_5_gram399_run0_eq

private def box17503_5_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram399_run0 0 0 1 10 (171261116067000) false).map Grid.toRows)
private def box17503_5_gram399_left : Option (Grid 11) := box17503_5_gram399_leftRows.map Grid.ofRows
private theorem box17503_5_gram399_left_eq : splitChild? row17503Orientation.signs box17503_5_gram399_run0 0 0 1 10 (171261116067000) false = box17503_5_gram399_left := by decide +kernel

private def box17503_5_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram399_run0 0 0 1 10 (171261116067000) true).map Grid.toRows)
private def box17503_5_gram399_right : Option (Grid 11) := box17503_5_gram399_rightRows.map Grid.ofRows
private theorem box17503_5_gram399_right_eq : splitChild? row17503Orientation.signs box17503_5_gram399_run0 0 0 1 10 (171261116067000) true = box17503_5_gram399_right := by decide +kernel

private def box17503_5_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram399_left.bind (run row17503Orientation.signs 4 0x4210408184a1a321))).map Grid.toRows)
private def box17503_5_gram400_run0 : Option (Grid 11) := box17503_5_gram400_run0Rows.map Grid.ofRows
private theorem box17503_5_gram400_run0_eq : (box17503_5_gram399_left.bind (run row17503Orientation.signs 4 0x4210408184a1a321)) = box17503_5_gram400_run0 := by decide +kernel

private theorem box17503_5_gram400_run : box17503_5_gram399_left.bind (run row17503Orientation.signs 4 0x4210408184a1a321) = box17503_5_gram400_run0 :=
  box17503_5_gram400_run0_eq

private def box17503_5_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram400_run0 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram400_left : Option (Grid 11) := box17503_5_gram400_leftRows.map Grid.ofRows
private theorem box17503_5_gram400_left_eq : splitChild? row17503Orientation.signs box17503_5_gram400_run0 0 0 8 10 (-171261116067001) false = box17503_5_gram400_left := by decide +kernel

private def box17503_5_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram400_run0 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram400_right : Option (Grid 11) := box17503_5_gram400_rightRows.map Grid.ofRows
private theorem box17503_5_gram400_right_eq : splitChild? row17503Orientation.signs box17503_5_gram400_run0 0 0 8 10 (-171261116067001) true = box17503_5_gram400_right := by decide +kernel

private def box17503_5_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram400_left.bind (run row17503Orientation.signs 8 0x832121808120219882a732a782a5a385a2857281827172612180824053a872964296a38591a4619492a164a953a8a980a09842819081408191a8a38591a487a184a1a981))).map Grid.toRows)
private def box17503_5_gram401_run0 : Option (Grid 11) := box17503_5_gram401_run0Rows.map Grid.ofRows
private theorem box17503_5_gram401_run0_eq : (box17503_5_gram400_left.bind (run row17503Orientation.signs 8 0x832121808120219882a732a782a5a385a2857281827172612180824053a872964296a38591a4619492a164a953a8a980a09842819081408191a8a38591a487a184a1a981)) = box17503_5_gram401_run0 := by decide +kernel

private def box17503_5_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram401_run0.bind (run row17503Orientation.signs 8 0x832121808120219882a732a782a5a385a2857281827172612180824053a872964296a38591a4619492a164a953a8a980a0984281))).map Grid.toRows)
private def box17503_5_gram401_run8 : Option (Grid 11) := box17503_5_gram401_run8Rows.map Grid.ofRows
private theorem box17503_5_gram401_run8_eq : (box17503_5_gram401_run0.bind (run row17503Orientation.signs 8 0x832121808120219882a732a782a5a385a2857281827172612180824053a872964296a38591a4619492a164a953a8a980a0984281)) = box17503_5_gram401_run8 := by decide +kernel

private def box17503_5_gram401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram401_run8.bind (run row17503Orientation.signs 8 0x832121808120219882a732a782a5a385a2857281827172612180824053a872964296a385))).map Grid.toRows)
private def box17503_5_gram401_run16 : Option (Grid 11) := box17503_5_gram401_run16Rows.map Grid.ofRows
private theorem box17503_5_gram401_run16_eq : (box17503_5_gram401_run8.bind (run row17503Orientation.signs 8 0x832121808120219882a732a782a5a385a2857281827172612180824053a872964296a385)) = box17503_5_gram401_run16 := by decide +kernel

private def box17503_5_gram401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram401_run16.bind (run row17503Orientation.signs 8 0x832121808120219882a732a782a5a385a2857281))).map Grid.toRows)
private def box17503_5_gram401_run24 : Option (Grid 11) := box17503_5_gram401_run24Rows.map Grid.ofRows
private theorem box17503_5_gram401_run24_eq : (box17503_5_gram401_run16.bind (run row17503Orientation.signs 8 0x832121808120219882a732a782a5a385a2857281)) = box17503_5_gram401_run24 := by decide +kernel

private def box17503_5_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram401_run24.bind (run row17503Orientation.signs 2 0x83212180))).map Grid.toRows)
private def box17503_5_gram401_run32 : Option (Grid 11) := box17503_5_gram401_run32Rows.map Grid.ofRows
private theorem box17503_5_gram401_run32_eq : (box17503_5_gram401_run24.bind (run row17503Orientation.signs 2 0x83212180)) = box17503_5_gram401_run32 := by decide +kernel

private theorem box17503_5_gram401_run : box17503_5_gram400_left.bind (run row17503Orientation.signs 34 0x832121808120219882a732a782a5a385a2857281827172612180824053a872964296a38591a4619492a164a953a8a980a09842819081408191a8a38591a487a184a1a981) = box17503_5_gram401_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x832121808120219882a732a782a5a385a2857281827172612180824053a872964296a38591a4619492a164a953a8a980a09842819081408191a8a38591a487a184a1a981 box17503_5_gram401_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x832121808120219882a732a782a5a385a2857281827172612180824053a872964296a38591a4619492a164a953a8a980a0984281 box17503_5_gram401_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x832121808120219882a732a782a5a385a2857281827172612180824053a872964296a385 box17503_5_gram401_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x832121808120219882a732a782a5a385a2857281 box17503_5_gram401_run24_eq (box17503_5_gram401_run32_eq))))

def box17503_5_gram401 : Tree 11 := .close 34 0x832121808120219882a732a782a5a385a2857281827172612180824053a872964296a38591a4619492a164a953a8a980a09842819081408191a8a38591a487a184a1a981
private theorem box17503_5_gram401_checked : box17503_5_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram400_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram401_run (by decide +kernel)

private def box17503_5_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram400_right.bind (run row17503Orientation.signs 8 0x42a121804210321053a882a5a385a2859041218082a5a285))).map Grid.toRows)
private def box17503_5_gram402_run0 : Option (Grid 11) := box17503_5_gram402_run0Rows.map Grid.ofRows
private theorem box17503_5_gram402_run0_eq : (box17503_5_gram400_right.bind (run row17503Orientation.signs 8 0x42a121804210321053a882a5a385a2859041218082a5a285)) = box17503_5_gram402_run0 := by decide +kernel

private def box17503_5_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram402_run0.bind (run row17503Orientation.signs 4 0x42a1218042103210))).map Grid.toRows)
private def box17503_5_gram402_run8 : Option (Grid 11) := box17503_5_gram402_run8Rows.map Grid.ofRows
private theorem box17503_5_gram402_run8_eq : (box17503_5_gram402_run0.bind (run row17503Orientation.signs 4 0x42a1218042103210)) = box17503_5_gram402_run8 := by decide +kernel

private theorem box17503_5_gram402_run : box17503_5_gram400_right.bind (run row17503Orientation.signs 12 0x42a121804210321053a882a5a385a2859041218082a5a285) = box17503_5_gram402_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x42a121804210321053a882a5a385a2859041218082a5a285 box17503_5_gram402_run0_eq (box17503_5_gram402_run8_eq)

private def box17503_5_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram402_run8 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram402_left : Option (Grid 11) := box17503_5_gram402_leftRows.map Grid.ofRows
private theorem box17503_5_gram402_left_eq : splitChild? row17503Orientation.signs box17503_5_gram402_run8 0 0 1 8 (73159694193337) false = box17503_5_gram402_left := by decide +kernel

private def box17503_5_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram402_run8 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram402_right : Option (Grid 11) := box17503_5_gram402_rightRows.map Grid.ofRows
private theorem box17503_5_gram402_right_eq : splitChild? row17503Orientation.signs box17503_5_gram402_run8 0 0 1 8 (73159694193337) true = box17503_5_gram402_right := by decide +kernel

private def box17503_5_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram402_left.bind (run row17503Orientation.signs 8 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253905292819081428064204310321053a850a882a5a38591a495a35073a25393814081a041a321a98042802180321075a853a884a19081708140818031a3212180))).map Grid.toRows)
private def box17503_5_gram403_run0 : Option (Grid 11) := box17503_5_gram403_run0Rows.map Grid.ofRows
private theorem box17503_5_gram403_run0_eq : (box17503_5_gram402_left.bind (run row17503Orientation.signs 8 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253905292819081428064204310321053a850a882a5a38591a495a35073a25393814081a041a321a98042802180321075a853a884a19081708140818031a3212180)) = box17503_5_gram403_run0 := by decide +kernel

private def box17503_5_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram403_run0.bind (run row17503Orientation.signs 8 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253905292819081428064204310321053a850a882a5a38591a495a35073a25393814081a041a321a98042802180321075a8))).map Grid.toRows)
private def box17503_5_gram403_run8 : Option (Grid 11) := box17503_5_gram403_run8Rows.map Grid.ofRows
private theorem box17503_5_gram403_run8_eq : (box17503_5_gram403_run0.bind (run row17503Orientation.signs 8 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253905292819081428064204310321053a850a882a5a38591a495a35073a25393814081a041a321a98042802180321075a8)) = box17503_5_gram403_run8 := by decide +kernel

private def box17503_5_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram403_run8.bind (run row17503Orientation.signs 8 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253905292819081428064204310321053a850a882a5a38591a495a35073a2539381))).map Grid.toRows)
private def box17503_5_gram403_run16 : Option (Grid 11) := box17503_5_gram403_run16Rows.map Grid.ofRows
private theorem box17503_5_gram403_run16_eq : (box17503_5_gram403_run8.bind (run row17503Orientation.signs 8 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253905292819081428064204310321053a850a882a5a38591a495a35073a2539381)) = box17503_5_gram403_run16 := by decide +kernel

private def box17503_5_gram403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram403_run16.bind (run row17503Orientation.signs 8 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253905292819081428064204310321053a8))).map Grid.toRows)
private def box17503_5_gram403_run24 : Option (Grid 11) := box17503_5_gram403_run24Rows.map Grid.ofRows
private theorem box17503_5_gram403_run24_eq : (box17503_5_gram403_run16.bind (run row17503Orientation.signs 8 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253905292819081428064204310321053a8)) = box17503_5_gram403_run24 := by decide +kernel

private def box17503_5_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram403_run24.bind (run row17503Orientation.signs 8 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253))).map Grid.toRows)
private def box17503_5_gram403_run32 : Option (Grid 11) := box17503_5_gram403_run32Rows.map Grid.ofRows
private theorem box17503_5_gram403_run32_eq : (box17503_5_gram403_run24.bind (run row17503Orientation.signs 8 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253)) = box17503_5_gram403_run32 := by decide +kernel

private def box17503_5_gram403_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram403_run32.bind (run row17503Orientation.signs 8 0x8271876172618621218082406120429682a56194a25391a2a321a9809180))).map Grid.toRows)
private def box17503_5_gram403_run40 : Option (Grid 11) := box17503_5_gram403_run40Rows.map Grid.ofRows
private theorem box17503_5_gram403_run40_eq : (box17503_5_gram403_run32.bind (run row17503Orientation.signs 8 0x8271876172618621218082406120429682a56194a25391a2a321a9809180)) = box17503_5_gram403_run40 := by decide +kernel

private def box17503_5_gram403_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram403_run40.bind (run row17503Orientation.signs 7 0x8271876172618621218082406120))).map Grid.toRows)
private def box17503_5_gram403_run48 : Option (Grid 11) := box17503_5_gram403_run48Rows.map Grid.ofRows
private theorem box17503_5_gram403_run48_eq : (box17503_5_gram403_run40.bind (run row17503Orientation.signs 7 0x8271876172618621218082406120)) = box17503_5_gram403_run48 := by decide +kernel

private theorem box17503_5_gram403_run : box17503_5_gram402_left.bind (run row17503Orientation.signs 55 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253905292819081428064204310321053a850a882a5a38591a495a35073a25393814081a041a321a98042802180321075a853a884a19081708140818031a3212180) = box17503_5_gram403_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253905292819081428064204310321053a850a882a5a38591a495a35073a25393814081a041a321a98042802180321075a853a884a19081708140818031a3212180 box17503_5_gram403_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253905292819081428064204310321053a850a882a5a38591a495a35073a25393814081a041a321a98042802180321075a8 box17503_5_gram403_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253905292819081428064204310321053a850a882a5a38591a495a35073a2539381 box17503_5_gram403_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253905292819081428064204310321053a8 box17503_5_gram403_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253 box17503_5_gram403_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x8271876172618621218082406120429682a56194a25391a2a321a9809180 box17503_5_gram403_run40_eq (box17503_5_gram403_run48_eq))))))

def box17503_5_gram403 : Tree 11 := .close 55 0x8271876172618621218082406120429682a56194a25391a2a321a980918021803240642053a8429682a5a385a253905292819081428064204310321053a850a882a5a38591a495a35073a25393814081a041a321a98042802180321075a853a884a19081708140818031a3212180
private theorem box17503_5_gram403_checked : box17503_5_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram402_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram403_run (by decide +kernel)

private def box17503_5_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram402_right.bind (run row17503Orientation.signs 8 0x8291823191802180321021a982a5a28591a4905292a13281a94182312180321050a8a09882a5a28591a495a3504354a291a29381438190818231a321a9804280218091a882a5a28591a484a1a981a0819081408182318031))).map Grid.toRows)
private def box17503_5_gram404_run0 : Option (Grid 11) := box17503_5_gram404_run0Rows.map Grid.ofRows
private theorem box17503_5_gram404_run0_eq : (box17503_5_gram402_right.bind (run row17503Orientation.signs 8 0x8291823191802180321021a982a5a28591a4905292a13281a94182312180321050a8a09882a5a28591a495a3504354a291a29381438190818231a321a9804280218091a882a5a28591a484a1a981a0819081408182318031)) = box17503_5_gram404_run0 := by decide +kernel

private def box17503_5_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram404_run0.bind (run row17503Orientation.signs 8 0x8291823191802180321021a982a5a28591a4905292a13281a94182312180321050a8a09882a5a28591a495a3504354a291a29381438190818231a321a9804280218091a882a5a285))).map Grid.toRows)
private def box17503_5_gram404_run8 : Option (Grid 11) := box17503_5_gram404_run8Rows.map Grid.ofRows
private theorem box17503_5_gram404_run8_eq : (box17503_5_gram404_run0.bind (run row17503Orientation.signs 8 0x8291823191802180321021a982a5a28591a4905292a13281a94182312180321050a8a09882a5a28591a495a3504354a291a29381438190818231a321a9804280218091a882a5a285)) = box17503_5_gram404_run8 := by decide +kernel

private def box17503_5_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram404_run8.bind (run row17503Orientation.signs 8 0x8291823191802180321021a982a5a28591a4905292a13281a94182312180321050a8a09882a5a28591a495a3504354a291a2938143819081))).map Grid.toRows)
private def box17503_5_gram404_run16 : Option (Grid 11) := box17503_5_gram404_run16Rows.map Grid.ofRows
private theorem box17503_5_gram404_run16_eq : (box17503_5_gram404_run8.bind (run row17503Orientation.signs 8 0x8291823191802180321021a982a5a28591a4905292a13281a94182312180321050a8a09882a5a28591a495a3504354a291a2938143819081)) = box17503_5_gram404_run16 := by decide +kernel

private def box17503_5_gram404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram404_run16.bind (run row17503Orientation.signs 8 0x8291823191802180321021a982a5a28591a4905292a13281a94182312180321050a8a09882a5a285))).map Grid.toRows)
private def box17503_5_gram404_run24 : Option (Grid 11) := box17503_5_gram404_run24Rows.map Grid.ofRows
private theorem box17503_5_gram404_run24_eq : (box17503_5_gram404_run16.bind (run row17503Orientation.signs 8 0x8291823191802180321021a982a5a28591a4905292a13281a94182312180321050a8a09882a5a285)) = box17503_5_gram404_run24 := by decide +kernel

private def box17503_5_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram404_run24.bind (run row17503Orientation.signs 8 0x8291823191802180321021a982a5a28591a4905292a13281))).map Grid.toRows)
private def box17503_5_gram404_run32 : Option (Grid 11) := box17503_5_gram404_run32Rows.map Grid.ofRows
private theorem box17503_5_gram404_run32_eq : (box17503_5_gram404_run24.bind (run row17503Orientation.signs 8 0x8291823191802180321021a982a5a28591a4905292a13281)) = box17503_5_gram404_run32 := by decide +kernel

private def box17503_5_gram404_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram404_run32.bind (run row17503Orientation.signs 4 0x8291823191802180))).map Grid.toRows)
private def box17503_5_gram404_run40 : Option (Grid 11) := box17503_5_gram404_run40Rows.map Grid.ofRows
private theorem box17503_5_gram404_run40_eq : (box17503_5_gram404_run32.bind (run row17503Orientation.signs 4 0x8291823191802180)) = box17503_5_gram404_run40 := by decide +kernel

private theorem box17503_5_gram404_run : box17503_5_gram402_right.bind (run row17503Orientation.signs 44 0x8291823191802180321021a982a5a28591a4905292a13281a94182312180321050a8a09882a5a28591a495a3504354a291a29381438190818231a321a9804280218091a882a5a28591a484a1a981a0819081408182318031) = box17503_5_gram404_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x8291823191802180321021a982a5a28591a4905292a13281a94182312180321050a8a09882a5a28591a495a3504354a291a29381438190818231a321a9804280218091a882a5a28591a484a1a981a0819081408182318031 box17503_5_gram404_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x8291823191802180321021a982a5a28591a4905292a13281a94182312180321050a8a09882a5a28591a495a3504354a291a29381438190818231a321a9804280218091a882a5a285 box17503_5_gram404_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x8291823191802180321021a982a5a28591a4905292a13281a94182312180321050a8a09882a5a28591a495a3504354a291a2938143819081 box17503_5_gram404_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x8291823191802180321021a982a5a28591a4905292a13281a94182312180321050a8a09882a5a285 box17503_5_gram404_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x8291823191802180321021a982a5a28591a4905292a13281 box17503_5_gram404_run32_eq (box17503_5_gram404_run40_eq)))))

def box17503_5_gram404 : Tree 11 := .close 44 0x8291823191802180321021a982a5a28591a4905292a13281a94182312180321050a8a09882a5a28591a495a3504354a291a29381438190818231a321a9804280218091a882a5a28591a484a1a981a0819081408182318031
private theorem box17503_5_gram404_checked : box17503_5_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram402_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram404_run (by decide +kernel)

def box17503_5_gram402 : Tree 11 := .split 12 0x42a121804210321053a882a5a385a2859041218082a5a285 1 8 (73159694193337) box17503_5_gram403 box17503_5_gram404
private theorem box17503_5_gram402_checked : box17503_5_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram400_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram402_run box17503_5_gram402_left_eq box17503_5_gram402_right_eq box17503_5_gram403_checked box17503_5_gram404_checked

def box17503_5_gram400 : Tree 11 := .split 4 0x4210408184a1a321 8 10 (-171261116067001) box17503_5_gram401 box17503_5_gram402
private theorem box17503_5_gram400_checked : box17503_5_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram399_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram400_run box17503_5_gram400_left_eq box17503_5_gram400_right_eq box17503_5_gram401_checked box17503_5_gram402_checked

private def box17503_5_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram399_right.bind (run row17503Orientation.signs 8 0x729691a493819281a031a98053a8a38591a4a031a98053a8a38592a190814081904153a891a891a484a1a981a041a321))).map Grid.toRows)
private def box17503_5_gram405_run0 : Option (Grid 11) := box17503_5_gram405_run0Rows.map Grid.ofRows
private theorem box17503_5_gram405_run0_eq : (box17503_5_gram399_right.bind (run row17503Orientation.signs 8 0x729691a493819281a031a98053a8a38591a4a031a98053a8a38592a190814081904153a891a891a484a1a981a041a321)) = box17503_5_gram405_run0 := by decide +kernel

private def box17503_5_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram405_run0.bind (run row17503Orientation.signs 8 0x729691a493819281a031a98053a8a38591a4a031a98053a8a38592a190814081))).map Grid.toRows)
private def box17503_5_gram405_run8 : Option (Grid 11) := box17503_5_gram405_run8Rows.map Grid.ofRows
private theorem box17503_5_gram405_run8_eq : (box17503_5_gram405_run0.bind (run row17503Orientation.signs 8 0x729691a493819281a031a98053a8a38591a4a031a98053a8a38592a190814081)) = box17503_5_gram405_run8 := by decide +kernel

private def box17503_5_gram405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram405_run8.bind (run row17503Orientation.signs 8 0x729691a493819281a031a98053a8a385))).map Grid.toRows)
private def box17503_5_gram405_run16 : Option (Grid 11) := box17503_5_gram405_run16Rows.map Grid.ofRows
private theorem box17503_5_gram405_run16_eq : (box17503_5_gram405_run8.bind (run row17503Orientation.signs 8 0x729691a493819281a031a98053a8a385)) = box17503_5_gram405_run16 := by decide +kernel

private theorem box17503_5_gram405_run : box17503_5_gram399_right.bind (run row17503Orientation.signs 24 0x729691a493819281a031a98053a8a38591a4a031a98053a8a38592a190814081904153a891a891a484a1a981a041a321) = box17503_5_gram405_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x729691a493819281a031a98053a8a38591a4a031a98053a8a38592a190814081904153a891a891a484a1a981a041a321 box17503_5_gram405_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x729691a493819281a031a98053a8a38591a4a031a98053a8a38592a190814081 box17503_5_gram405_run8_eq (box17503_5_gram405_run16_eq))

private def box17503_5_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram405_run16 0 0 8 10 (-171261116067001) false).map Grid.toRows)
private def box17503_5_gram405_left : Option (Grid 11) := box17503_5_gram405_leftRows.map Grid.ofRows
private theorem box17503_5_gram405_left_eq : splitChild? row17503Orientation.signs box17503_5_gram405_run16 0 0 8 10 (-171261116067001) false = box17503_5_gram405_left := by decide +kernel

private def box17503_5_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram405_run16 0 0 8 10 (-171261116067001) true).map Grid.toRows)
private def box17503_5_gram405_right : Option (Grid 11) := box17503_5_gram405_rightRows.map Grid.ofRows
private theorem box17503_5_gram405_right_eq : splitChild? row17503Orientation.signs box17503_5_gram405_run16 0 0 8 10 (-171261116067001) true = box17503_5_gram405_right := by decide +kernel

private def box17503_5_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram405_left.bind (run row17503Orientation.signs 8 0x2076609470a390627062a391729197819381a081908140819271a94180316480218081a991a886a7a38591a4608497837183867387a184a1a981408184a0))).map Grid.toRows)
private def box17503_5_gram406_run0 : Option (Grid 11) := box17503_5_gram406_run0Rows.map Grid.ofRows
private theorem box17503_5_gram406_run0_eq : (box17503_5_gram405_left.bind (run row17503Orientation.signs 8 0x2076609470a390627062a391729197819381a081908140819271a94180316480218081a991a886a7a38591a4608497837183867387a184a1a981408184a0)) = box17503_5_gram406_run0 := by decide +kernel

private def box17503_5_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram406_run0.bind (run row17503Orientation.signs 8 0x2076609470a390627062a391729197819381a081908140819271a94180316480218081a991a886a7a38591a46084))).map Grid.toRows)
private def box17503_5_gram406_run8 : Option (Grid 11) := box17503_5_gram406_run8Rows.map Grid.ofRows
private theorem box17503_5_gram406_run8_eq : (box17503_5_gram406_run0.bind (run row17503Orientation.signs 8 0x2076609470a390627062a391729197819381a081908140819271a94180316480218081a991a886a7a38591a46084)) = box17503_5_gram406_run8 := by decide +kernel

private def box17503_5_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram406_run8.bind (run row17503Orientation.signs 8 0x2076609470a390627062a391729197819381a081908140819271a9418031))).map Grid.toRows)
private def box17503_5_gram406_run16 : Option (Grid 11) := box17503_5_gram406_run16Rows.map Grid.ofRows
private theorem box17503_5_gram406_run16_eq : (box17503_5_gram406_run8.bind (run row17503Orientation.signs 8 0x2076609470a390627062a391729197819381a081908140819271a9418031)) = box17503_5_gram406_run16 := by decide +kernel

private def box17503_5_gram406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram406_run16.bind (run row17503Orientation.signs 7 0x2076609470a390627062a3917291))).map Grid.toRows)
private def box17503_5_gram406_run24 : Option (Grid 11) := box17503_5_gram406_run24Rows.map Grid.ofRows
private theorem box17503_5_gram406_run24_eq : (box17503_5_gram406_run16.bind (run row17503Orientation.signs 7 0x2076609470a390627062a3917291)) = box17503_5_gram406_run24 := by decide +kernel

private theorem box17503_5_gram406_run : box17503_5_gram405_left.bind (run row17503Orientation.signs 31 0x2076609470a390627062a391729197819381a081908140819271a94180316480218081a991a886a7a38591a4608497837183867387a184a1a981408184a0) = box17503_5_gram406_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x2076609470a390627062a391729197819381a081908140819271a94180316480218081a991a886a7a38591a4608497837183867387a184a1a981408184a0 box17503_5_gram406_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x2076609470a390627062a391729197819381a081908140819271a94180316480218081a991a886a7a38591a46084 box17503_5_gram406_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x2076609470a390627062a391729197819381a081908140819271a9418031 box17503_5_gram406_run16_eq (box17503_5_gram406_run24_eq)))

def box17503_5_gram406 : Tree 11 := .close 31 0x2076609470a390627062a391729197819381a081908140819271a94180316480218081a991a886a7a38591a4608497837183867387a184a1a981408184a0
private theorem box17503_5_gram406_checked : box17503_5_gram406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram405_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram406_run (by decide +kernel)

private def box17503_5_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram405_right.bind (run row17503Orientation.signs 8 0x321082a5a253218053a882a5a38542a19081a32142103210a25353a890a8))).map Grid.toRows)
private def box17503_5_gram407_run0 : Option (Grid 11) := box17503_5_gram407_run0Rows.map Grid.ofRows
private theorem box17503_5_gram407_run0_eq : (box17503_5_gram405_right.bind (run row17503Orientation.signs 8 0x321082a5a253218053a882a5a38542a19081a32142103210a25353a890a8)) = box17503_5_gram407_run0 := by decide +kernel

private def box17503_5_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram407_run0.bind (run row17503Orientation.signs 7 0x321082a5a253218053a882a5a385))).map Grid.toRows)
private def box17503_5_gram407_run8 : Option (Grid 11) := box17503_5_gram407_run8Rows.map Grid.ofRows
private theorem box17503_5_gram407_run8_eq : (box17503_5_gram407_run0.bind (run row17503Orientation.signs 7 0x321082a5a253218053a882a5a385)) = box17503_5_gram407_run8 := by decide +kernel

private theorem box17503_5_gram407_run : box17503_5_gram405_right.bind (run row17503Orientation.signs 15 0x321082a5a253218053a882a5a38542a19081a32142103210a25353a890a8) = box17503_5_gram407_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x321082a5a253218053a882a5a38542a19081a32142103210a25353a890a8 box17503_5_gram407_run0_eq (box17503_5_gram407_run8_eq)

private def box17503_5_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram407_run8 0 0 1 8 (73159694193337) false).map Grid.toRows)
private def box17503_5_gram407_left : Option (Grid 11) := box17503_5_gram407_leftRows.map Grid.ofRows
private theorem box17503_5_gram407_left_eq : splitChild? row17503Orientation.signs box17503_5_gram407_run8 0 0 1 8 (73159694193337) false = box17503_5_gram407_left := by decide +kernel

private def box17503_5_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram407_run8 0 0 1 8 (73159694193337) true).map Grid.toRows)
private def box17503_5_gram407_right : Option (Grid 11) := box17503_5_gram407_rightRows.map Grid.ofRows
private theorem box17503_5_gram407_right_eq : splitChild? row17503Orientation.signs box17503_5_gram407_run8 0 0 1 8 (73159694193337) true = box17503_5_gram407_right := by decide +kernel

private def box17503_5_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram407_left.bind (run row17503Orientation.signs 8 0x82718761726186212180619482919281827121806420729682a591a482a3a25391a29281428140818031a321a9802180))).map Grid.toRows)
private def box17503_5_gram408_run0 : Option (Grid 11) := box17503_5_gram408_run0Rows.map Grid.ofRows
private theorem box17503_5_gram408_run0_eq : (box17503_5_gram407_left.bind (run row17503Orientation.signs 8 0x82718761726186212180619482919281827121806420729682a591a482a3a25391a29281428140818031a321a9802180)) = box17503_5_gram408_run0 := by decide +kernel

private def box17503_5_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram408_run0.bind (run row17503Orientation.signs 8 0x82718761726186212180619482919281827121806420729682a591a482a3a253))).map Grid.toRows)
private def box17503_5_gram408_run8 : Option (Grid 11) := box17503_5_gram408_run8Rows.map Grid.ofRows
private theorem box17503_5_gram408_run8_eq : (box17503_5_gram408_run0.bind (run row17503Orientation.signs 8 0x82718761726186212180619482919281827121806420729682a591a482a3a253)) = box17503_5_gram408_run8 := by decide +kernel

private def box17503_5_gram408_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram408_run8.bind (run row17503Orientation.signs 8 0x82718761726186212180619482919281))).map Grid.toRows)
private def box17503_5_gram408_run16 : Option (Grid 11) := box17503_5_gram408_run16Rows.map Grid.ofRows
private theorem box17503_5_gram408_run16_eq : (box17503_5_gram408_run8.bind (run row17503Orientation.signs 8 0x82718761726186212180619482919281)) = box17503_5_gram408_run16 := by decide +kernel

private theorem box17503_5_gram408_run : box17503_5_gram407_left.bind (run row17503Orientation.signs 24 0x82718761726186212180619482919281827121806420729682a591a482a3a25391a29281428140818031a321a9802180) = box17503_5_gram408_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x82718761726186212180619482919281827121806420729682a591a482a3a25391a29281428140818031a321a9802180 box17503_5_gram408_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x82718761726186212180619482919281827121806420729682a591a482a3a253 box17503_5_gram408_run8_eq (box17503_5_gram408_run16_eq))

def box17503_5_gram408 : Tree 11 := .close 24 0x82718761726186212180619482919281827121806420729682a591a482a3a25391a29281428140818031a321a9802180
private theorem box17503_5_gram408_checked : box17503_5_gram408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram407_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram408_run (by decide +kernel)

private def box17503_5_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram407_right.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a991a891a4a253a98193813281))).map Grid.toRows)
private def box17503_5_gram409_run0 : Option (Grid 11) := box17503_5_gram409_run0Rows.map Grid.ofRows
private theorem box17503_5_gram409_run0_eq : (box17503_5_gram407_right.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a991a891a4a253a98193813281)) = box17503_5_gram409_run0 := by decide +kernel

private def box17503_5_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram409_run0.bind (run row17503Orientation.signs 5 0x82919231823121303210))).map Grid.toRows)
private def box17503_5_gram409_run8 : Option (Grid 11) := box17503_5_gram409_run8Rows.map Grid.ofRows
private theorem box17503_5_gram409_run8_eq : (box17503_5_gram409_run0.bind (run row17503Orientation.signs 5 0x82919231823121303210)) = box17503_5_gram409_run8 := by decide +kernel

private theorem box17503_5_gram409_run : box17503_5_gram407_right.bind (run row17503Orientation.signs 13 0x8291923182312130321032a921a991a891a4a253a98193813281) = box17503_5_gram409_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8291923182312130321032a921a991a891a4a253a98193813281 box17503_5_gram409_run0_eq (box17503_5_gram409_run8_eq)

def box17503_5_gram409 : Tree 11 := .close 13 0x8291923182312130321032a921a991a891a4a253a98193813281
private theorem box17503_5_gram409_checked : box17503_5_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram407_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram409_run (by decide +kernel)

def box17503_5_gram407 : Tree 11 := .split 15 0x321082a5a253218053a882a5a38542a19081a32142103210a25353a890a8 1 8 (73159694193337) box17503_5_gram408 box17503_5_gram409
private theorem box17503_5_gram407_checked : box17503_5_gram407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram405_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram407_run box17503_5_gram407_left_eq box17503_5_gram407_right_eq box17503_5_gram408_checked box17503_5_gram409_checked

def box17503_5_gram405 : Tree 11 := .split 24 0x729691a493819281a031a98053a8a38591a4a031a98053a8a38592a190814081904153a891a891a484a1a981a041a321 8 10 (-171261116067001) box17503_5_gram406 box17503_5_gram407
private theorem box17503_5_gram405_checked : box17503_5_gram405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram399_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram405_run box17503_5_gram405_left_eq box17503_5_gram405_right_eq box17503_5_gram406_checked box17503_5_gram407_checked

def box17503_5_gram399 : Tree 11 := .split 5 0x21806120321080312180 1 10 (171261116067000) box17503_5_gram400 box17503_5_gram405
private theorem box17503_5_gram399_checked : box17503_5_gram399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram387_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram399_run box17503_5_gram399_left_eq box17503_5_gram399_right_eq box17503_5_gram400_checked box17503_5_gram405_checked

def box17503_5_gram387 : Tree 11 := .split 13 0x91a482a5a285a98082a5a2859041408184a582a5a28591a4a983 1 8 (48432248166740) box17503_5_gram388 box17503_5_gram399
theorem box17503_5_gram387_checked : box17503_5_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram386_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram387_run box17503_5_gram387_left_eq box17503_5_gram387_right_eq box17503_5_gram388_checked box17503_5_gram399_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
