module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.Bounds

/-! # Gram checks for row 26365 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_12_gram128_run : box26365_12_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram0_right

private def box26365_12_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram0_right 0 0 2 4 (-107426094821647) false).map Grid.toRows)
private def box26365_12_gram128_left : Option (Grid 12) := box26365_12_gram128_leftRows.map Grid.ofRows
private theorem box26365_12_gram128_left_eq : splitChild? row26365Orientation.signs box26365_12_gram0_right 0 0 2 4 (-107426094821647) false = box26365_12_gram128_left := by decide +kernel

private def box26365_12_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram0_right 0 0 2 4 (-107426094821647) true).map Grid.toRows)
private def box26365_12_gram128_right : Option (Grid 12) := box26365_12_gram128_rightRows.map Grid.ofRows
private theorem box26365_12_gram128_right_eq : splitChild? row26365Orientation.signs box26365_12_gram0_right 0 0 2 4 (-107426094821647) true = box26365_12_gram128_right := by decide +kernel

private def box26365_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram128_left.bind (run row26365Orientation.signs 20 0xa261a186a821a261a186a821a261a186a82196409240a26190418043904284329132423132402140))).map Grid.toRows)
private def box26365_12_gram129_run0 : Option (Grid 12) := box26365_12_gram129_run0Rows.map Grid.ofRows
private theorem box26365_12_gram129_run0_eq : (box26365_12_gram128_left.bind (run row26365Orientation.signs 20 0xa261a186a821a261a186a821a261a186a82196409240a26190418043904284329132423132402140)) = box26365_12_gram129_run0 := by decide +kernel

private theorem box26365_12_gram129_run : box26365_12_gram128_left.bind (run row26365Orientation.signs 20 0xa261a186a821a261a186a821a261a186a82196409240a26190418043904284329132423132402140) = box26365_12_gram129_run0 :=
  box26365_12_gram129_run0_eq

private def box26365_12_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram129_run0 0 0 2 9 (-77538066555244) false).map Grid.toRows)
private def box26365_12_gram129_left : Option (Grid 12) := box26365_12_gram129_leftRows.map Grid.ofRows
private theorem box26365_12_gram129_left_eq : splitChild? row26365Orientation.signs box26365_12_gram129_run0 0 0 2 9 (-77538066555244) false = box26365_12_gram129_left := by decide +kernel

private def box26365_12_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram129_run0 0 0 2 9 (-77538066555244) true).map Grid.toRows)
private def box26365_12_gram129_right : Option (Grid 12) := box26365_12_gram129_rightRows.map Grid.ofRows
private theorem box26365_12_gram129_right_eq : splitChild? row26365Orientation.signs box26365_12_gram129_run0 0 0 2 9 (-77538066555244) true = box26365_12_gram129_right := by decide +kernel

private def box26365_12_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram129_left.bind (run row26365Orientation.signs 2 0x98649642))).map Grid.toRows)
private def box26365_12_gram130_run0 : Option (Grid 12) := box26365_12_gram130_run0Rows.map Grid.ofRows
private theorem box26365_12_gram130_run0_eq : (box26365_12_gram129_left.bind (run row26365Orientation.signs 2 0x98649642)) = box26365_12_gram130_run0 := by decide +kernel

private theorem box26365_12_gram130_run : box26365_12_gram129_left.bind (run row26365Orientation.signs 2 0x98649642) = box26365_12_gram130_run0 :=
  box26365_12_gram130_run0_eq

private def box26365_12_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram130_run0 0 0 2 4 (-138878619312544) false).map Grid.toRows)
private def box26365_12_gram130_left : Option (Grid 12) := box26365_12_gram130_leftRows.map Grid.ofRows
private theorem box26365_12_gram130_left_eq : splitChild? row26365Orientation.signs box26365_12_gram130_run0 0 0 2 4 (-138878619312544) false = box26365_12_gram130_left := by decide +kernel

private def box26365_12_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram130_run0 0 0 2 4 (-138878619312544) true).map Grid.toRows)
private def box26365_12_gram130_right : Option (Grid 12) := box26365_12_gram130_rightRows.map Grid.ofRows
private theorem box26365_12_gram130_right_eq : splitChild? row26365Orientation.signs box26365_12_gram130_run0 0 0 2 4 (-138878619312544) true = box26365_12_gram130_right := by decide +kernel

private def box26365_12_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram130_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_12_gram131_run0 : Option (Grid 12) := box26365_12_gram131_run0Rows.map Grid.ofRows
private theorem box26365_12_gram131_run0_eq : (box26365_12_gram130_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_12_gram131_run0 := by decide +kernel

private theorem box26365_12_gram131_run : box26365_12_gram130_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_12_gram131_run0 :=
  box26365_12_gram131_run0_eq

def box26365_12_gram131 : Tree 12 := .close 1 0x4120
private theorem box26365_12_gram131_checked : box26365_12_gram131.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram130_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram131_run (by decide +kernel)

private theorem box26365_12_gram132_run : box26365_12_gram130_right.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram130_right :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram130_right

private def box26365_12_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram130_right 0 0 2 9 (-97563711130897) false).map Grid.toRows)
private def box26365_12_gram132_left : Option (Grid 12) := box26365_12_gram132_leftRows.map Grid.ofRows
private theorem box26365_12_gram132_left_eq : splitChild? row26365Orientation.signs box26365_12_gram130_right 0 0 2 9 (-97563711130897) false = box26365_12_gram132_left := by decide +kernel

private def box26365_12_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram130_right 0 0 2 9 (-97563711130897) true).map Grid.toRows)
private def box26365_12_gram132_right : Option (Grid 12) := box26365_12_gram132_rightRows.map Grid.ofRows
private theorem box26365_12_gram132_right_eq : splitChild? row26365Orientation.signs box26365_12_gram130_right 0 0 2 9 (-97563711130897) true = box26365_12_gram132_right := by decide +kernel

private def box26365_12_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram132_left.bind (run row26365Orientation.signs 10 0xa186a1656543a8216340a1656543639460929642))).map Grid.toRows)
private def box26365_12_gram133_run0 : Option (Grid 12) := box26365_12_gram133_run0Rows.map Grid.ofRows
private theorem box26365_12_gram133_run0_eq : (box26365_12_gram132_left.bind (run row26365Orientation.signs 10 0xa186a1656543a8216340a1656543639460929642)) = box26365_12_gram133_run0 := by decide +kernel

private theorem box26365_12_gram133_run : box26365_12_gram132_left.bind (run row26365Orientation.signs 10 0xa186a1656543a8216340a1656543639460929642) = box26365_12_gram133_run0 :=
  box26365_12_gram133_run0_eq

private def box26365_12_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram133_run0 0 0 2 4 (-123152357067096) false).map Grid.toRows)
private def box26365_12_gram133_left : Option (Grid 12) := box26365_12_gram133_leftRows.map Grid.ofRows
private theorem box26365_12_gram133_left_eq : splitChild? row26365Orientation.signs box26365_12_gram133_run0 0 0 2 4 (-123152357067096) false = box26365_12_gram133_left := by decide +kernel

private def box26365_12_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram133_run0 0 0 2 4 (-123152357067096) true).map Grid.toRows)
private def box26365_12_gram133_right : Option (Grid 12) := box26365_12_gram133_rightRows.map Grid.ofRows
private theorem box26365_12_gram133_right_eq : splitChild? row26365Orientation.signs box26365_12_gram133_run0 0 0 2 4 (-123152357067096) true = box26365_12_gram133_right := by decide +kernel

private def box26365_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram133_left.bind (run row26365Orientation.signs 32 0x9831982193219840841081a691a5a195a962a261a951a251a821a186a1955293a953a962a251a821a321a386a186a165329465935293a951a251a821934063409140a1866394329421946094529380439642904260428432a261a82132402140))).map Grid.toRows)
private def box26365_12_gram134_run0 : Option (Grid 12) := box26365_12_gram134_run0Rows.map Grid.ofRows
private theorem box26365_12_gram134_run0_eq : (box26365_12_gram133_left.bind (run row26365Orientation.signs 32 0x9831982193219840841081a691a5a195a962a261a951a251a821a186a1955293a953a962a251a821a321a386a186a165329465935293a951a251a821934063409140a1866394329421946094529380439642904260428432a261a82132402140)) = box26365_12_gram134_run0 := by decide +kernel

private def box26365_12_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram134_run0.bind (run row26365Orientation.signs 16 0x9831982193219840841081a691a5a195a962a261a951a251a821a186a1955293))).map Grid.toRows)
private def box26365_12_gram134_run32 : Option (Grid 12) := box26365_12_gram134_run32Rows.map Grid.ofRows
private theorem box26365_12_gram134_run32_eq : (box26365_12_gram134_run0.bind (run row26365Orientation.signs 16 0x9831982193219840841081a691a5a195a962a261a951a251a821a186a1955293)) = box26365_12_gram134_run32 := by decide +kernel

private theorem box26365_12_gram134_run : box26365_12_gram133_left.bind (run row26365Orientation.signs 48 0x9831982193219840841081a691a5a195a962a261a951a251a821a186a1955293a953a962a251a821a321a386a186a165329465935293a951a251a821934063409140a1866394329421946094529380439642904260428432a261a82132402140) = box26365_12_gram134_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0x9831982193219840841081a691a5a195a962a261a951a251a821a186a1955293a953a962a251a821a321a386a186a165329465935293a951a251a821934063409140a1866394329421946094529380439642904260428432a261a82132402140 box26365_12_gram134_run0_eq (box26365_12_gram134_run32_eq)

def box26365_12_gram134 : Tree 12 := .close 48 0x9831982193219840841081a691a5a195a962a261a951a251a821a186a1955293a953a962a251a821a321a386a186a165329465935293a951a251a821934063409140a1866394329421946094529380439642904260428432a261a82132402140
private theorem box26365_12_gram134_checked : box26365_12_gram134.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram133_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram134_run (by decide +kernel)

private def box26365_12_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram133_right.bind (run row26365Orientation.signs 32 0x91a691a5a195a962a951a251a297a18691a5a195a953a962a842a251a321a297a386a1865293a9538143a842a386a376736432648463a842a96084606340914061409072a0627062764260422194a2647492609296429042))).map Grid.toRows)
private def box26365_12_gram135_run0 : Option (Grid 12) := box26365_12_gram135_run0Rows.map Grid.ofRows
private theorem box26365_12_gram135_run0_eq : (box26365_12_gram133_right.bind (run row26365Orientation.signs 32 0x91a691a5a195a962a951a251a297a18691a5a195a953a962a842a251a321a297a386a1865293a9538143a842a386a376736432648463a842a96084606340914061409072a0627062764260422194a2647492609296429042)) = box26365_12_gram135_run0 := by decide +kernel

private def box26365_12_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram135_run0.bind (run row26365Orientation.signs 12 0x91a691a5a195a962a951a251a297a18691a5a195a953a962))).map Grid.toRows)
private def box26365_12_gram135_run32 : Option (Grid 12) := box26365_12_gram135_run32Rows.map Grid.ofRows
private theorem box26365_12_gram135_run32_eq : (box26365_12_gram135_run0.bind (run row26365Orientation.signs 12 0x91a691a5a195a962a951a251a297a18691a5a195a953a962)) = box26365_12_gram135_run32 := by decide +kernel

private theorem box26365_12_gram135_run : box26365_12_gram133_right.bind (run row26365Orientation.signs 44 0x91a691a5a195a962a951a251a297a18691a5a195a953a962a842a251a321a297a386a1865293a9538143a842a386a376736432648463a842a96084606340914061409072a0627062764260422194a2647492609296429042) = box26365_12_gram135_run32 :=
  run_from_eq row26365Orientation.signs 32 12 0x91a691a5a195a962a951a251a297a18691a5a195a953a962a842a251a321a297a386a1865293a9538143a842a386a376736432648463a842a96084606340914061409072a0627062764260422194a2647492609296429042 box26365_12_gram135_run0_eq (box26365_12_gram135_run32_eq)

def box26365_12_gram135 : Tree 12 := .close 44 0x91a691a5a195a962a951a251a297a18691a5a195a953a962a842a251a321a297a386a1865293a9538143a842a386a376736432648463a842a96084606340914061409072a0627062764260422194a2647492609296429042
private theorem box26365_12_gram135_checked : box26365_12_gram135.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram133_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram135_run (by decide +kernel)

def box26365_12_gram133 : Tree 12 := .split 10 0xa186a1656543a8216340a1656543639460929642 2 4 (-123152357067096) box26365_12_gram134 box26365_12_gram135
private theorem box26365_12_gram133_checked : box26365_12_gram133.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram132_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram133_run box26365_12_gram133_left_eq box26365_12_gram133_right_eq box26365_12_gram134_checked box26365_12_gram135_checked

private def box26365_12_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram132_right.bind (run row26365Orientation.signs 32 0xa186a821a165a25365a1a386a186a821a251a186a821a951a2516140a186a16565936092a821964063406140a165659352936092a261329096406340914063942194609296429042))).map Grid.toRows)
private def box26365_12_gram136_run0 : Option (Grid 12) := box26365_12_gram136_run0Rows.map Grid.ofRows
private theorem box26365_12_gram136_run0_eq : (box26365_12_gram132_right.bind (run row26365Orientation.signs 32 0xa186a821a165a25365a1a386a186a821a251a186a821a951a2516140a186a16565936092a821964063406140a165659352936092a261329096406340914063942194609296429042)) = box26365_12_gram136_run0 := by decide +kernel

private def box26365_12_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram136_run0.bind (run row26365Orientation.signs 4 0xa186a821a165a253))).map Grid.toRows)
private def box26365_12_gram136_run32 : Option (Grid 12) := box26365_12_gram136_run32Rows.map Grid.ofRows
private theorem box26365_12_gram136_run32_eq : (box26365_12_gram136_run0.bind (run row26365Orientation.signs 4 0xa186a821a165a253)) = box26365_12_gram136_run32 := by decide +kernel

private theorem box26365_12_gram136_run : box26365_12_gram132_right.bind (run row26365Orientation.signs 36 0xa186a821a165a25365a1a386a186a821a251a186a821a951a2516140a186a16565936092a821964063406140a165659352936092a261329096406340914063942194609296429042) = box26365_12_gram136_run32 :=
  run_from_eq row26365Orientation.signs 32 4 0xa186a821a165a25365a1a386a186a821a251a186a821a951a2516140a186a16565936092a821964063406140a165659352936092a261329096406340914063942194609296429042 box26365_12_gram136_run0_eq (box26365_12_gram136_run32_eq)

private def box26365_12_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram136_run32 0 0 2 4 (-123152357067096) false).map Grid.toRows)
private def box26365_12_gram136_left : Option (Grid 12) := box26365_12_gram136_leftRows.map Grid.ofRows
private theorem box26365_12_gram136_left_eq : splitChild? row26365Orientation.signs box26365_12_gram136_run32 0 0 2 4 (-123152357067096) false = box26365_12_gram136_left := by decide +kernel

private def box26365_12_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram136_run32 0 0 2 4 (-123152357067096) true).map Grid.toRows)
private def box26365_12_gram136_right : Option (Grid 12) := box26365_12_gram136_rightRows.map Grid.ofRows
private theorem box26365_12_gram136_right_eq : splitChild? row26365Orientation.signs box26365_12_gram136_run32 0 0 2 4 (-123152357067096) true = box26365_12_gram136_right := by decide +kernel

private def box26365_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram136_left.bind (run row26365Orientation.signs 7 0x931091a5a96296429042a2512140))).map Grid.toRows)
private def box26365_12_gram137_run0 : Option (Grid 12) := box26365_12_gram137_run0Rows.map Grid.ofRows
private theorem box26365_12_gram137_run0_eq : (box26365_12_gram136_left.bind (run row26365Orientation.signs 7 0x931091a5a96296429042a2512140)) = box26365_12_gram137_run0 := by decide +kernel

private theorem box26365_12_gram137_run : box26365_12_gram136_left.bind (run row26365Orientation.signs 7 0x931091a5a96296429042a2512140) = box26365_12_gram137_run0 :=
  box26365_12_gram137_run0_eq

def box26365_12_gram137 : Tree 12 := .close 7 0x931091a5a96296429042a2512140
private theorem box26365_12_gram137_checked : box26365_12_gram137.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram136_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram137_run (by decide +kernel)

private def box26365_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram136_right.bind (run row26365Orientation.signs 21 0xa186a195a953a9628132a251a821a321532132409140614021403210a1952194a962964290426042a251))).map Grid.toRows)
private def box26365_12_gram138_run0 : Option (Grid 12) := box26365_12_gram138_run0Rows.map Grid.ofRows
private theorem box26365_12_gram138_run0_eq : (box26365_12_gram136_right.bind (run row26365Orientation.signs 21 0xa186a195a953a9628132a251a821a321532132409140614021403210a1952194a962964290426042a251)) = box26365_12_gram138_run0 := by decide +kernel

private theorem box26365_12_gram138_run : box26365_12_gram136_right.bind (run row26365Orientation.signs 21 0xa186a195a953a9628132a251a821a321532132409140614021403210a1952194a962964290426042a251) = box26365_12_gram138_run0 :=
  box26365_12_gram138_run0_eq

def box26365_12_gram138 : Tree 12 := .close 21 0xa186a195a953a9628132a251a821a321532132409140614021403210a1952194a962964290426042a251
private theorem box26365_12_gram138_checked : box26365_12_gram138.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram136_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram138_run (by decide +kernel)

def box26365_12_gram136 : Tree 12 := .split 36 0xa186a821a165a25365a1a386a186a821a251a186a821a951a2516140a186a16565936092a821964063406140a165659352936092a261329096406340914063942194609296429042 2 4 (-123152357067096) box26365_12_gram137 box26365_12_gram138
private theorem box26365_12_gram136_checked : box26365_12_gram136.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram132_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram136_run box26365_12_gram136_left_eq box26365_12_gram136_right_eq box26365_12_gram137_checked box26365_12_gram138_checked

def box26365_12_gram132 : Tree 12 := .split 0 0x0 2 9 (-97563711130897) box26365_12_gram133 box26365_12_gram136
private theorem box26365_12_gram132_checked : box26365_12_gram132.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram130_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram132_run box26365_12_gram132_left_eq box26365_12_gram132_right_eq box26365_12_gram133_checked box26365_12_gram136_checked

def box26365_12_gram130 : Tree 12 := .split 2 0x98649642 2 4 (-138878619312544) box26365_12_gram131 box26365_12_gram132
private theorem box26365_12_gram130_checked : box26365_12_gram130.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram129_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram130_run box26365_12_gram130_left_eq box26365_12_gram130_right_eq box26365_12_gram131_checked box26365_12_gram132_checked

private def box26365_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram129_right.bind (run row26365Orientation.signs 32 0xa79474a3a792a4927492a261a951a2514231321073a9a18691a521a5a195a293a9538143a8b2a392a762a932a951a321a386a186a2938463a9538143a8b27692634061407320a386a2938463a953a8b26092a951a2519640934063409140a386a186709474926092a821964063406140a1656593529360929042a2514290964093406340a186a1656593529360929042a82142909640934063406140a165639432946543639260929642904242903290))).map Grid.toRows)
private def box26365_12_gram139_run0 : Option (Grid 12) := box26365_12_gram139_run0Rows.map Grid.ofRows
private theorem box26365_12_gram139_run0_eq : (box26365_12_gram129_right.bind (run row26365Orientation.signs 32 0xa79474a3a792a4927492a261a951a2514231321073a9a18691a521a5a195a293a9538143a8b2a392a762a932a951a321a386a186a2938463a9538143a8b27692634061407320a386a2938463a953a8b26092a951a2519640934063409140a386a186709474926092a821964063406140a1656593529360929042a2514290964093406340a186a1656593529360929042a82142909640934063406140a165639432946543639260929642904242903290)) = box26365_12_gram139_run0 := by decide +kernel

private def box26365_12_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram139_run0.bind (run row26365Orientation.signs 32 0xa79474a3a792a4927492a261a951a2514231321073a9a18691a521a5a195a293a9538143a8b2a392a762a932a951a321a386a186a2938463a9538143a8b27692634061407320a386a2938463a953a8b26092a951a2519640934063409140a386a186709474926092a821964063406140))).map Grid.toRows)
private def box26365_12_gram139_run32 : Option (Grid 12) := box26365_12_gram139_run32Rows.map Grid.ofRows
private theorem box26365_12_gram139_run32_eq : (box26365_12_gram139_run0.bind (run row26365Orientation.signs 32 0xa79474a3a792a4927492a261a951a2514231321073a9a18691a521a5a195a293a9538143a8b2a392a762a932a951a321a386a186a2938463a9538143a8b27692634061407320a386a2938463a953a8b26092a951a2519640934063409140a386a186709474926092a821964063406140)) = box26365_12_gram139_run32 := by decide +kernel

private def box26365_12_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram139_run32.bind (run row26365Orientation.signs 24 0xa79474a3a792a4927492a261a951a2514231321073a9a18691a521a5a195a293a9538143a8b2a392a762a932a951a321))).map Grid.toRows)
private def box26365_12_gram139_run64 : Option (Grid 12) := box26365_12_gram139_run64Rows.map Grid.ofRows
private theorem box26365_12_gram139_run64_eq : (box26365_12_gram139_run32.bind (run row26365Orientation.signs 24 0xa79474a3a792a4927492a261a951a2514231321073a9a18691a521a5a195a293a9538143a8b2a392a762a932a951a321)) = box26365_12_gram139_run64 := by decide +kernel

private theorem box26365_12_gram139_run : box26365_12_gram129_right.bind (run row26365Orientation.signs 88 0xa79474a3a792a4927492a261a951a2514231321073a9a18691a521a5a195a293a9538143a8b2a392a762a932a951a321a386a186a2938463a9538143a8b27692634061407320a386a2938463a953a8b26092a951a2519640934063409140a386a186709474926092a821964063406140a1656593529360929042a2514290964093406340a186a1656593529360929042a82142909640934063406140a165639432946543639260929642904242903290) = box26365_12_gram139_run64 :=
  run_from_eq row26365Orientation.signs 32 56 0xa79474a3a792a4927492a261a951a2514231321073a9a18691a521a5a195a293a9538143a8b2a392a762a932a951a321a386a186a2938463a9538143a8b27692634061407320a386a2938463a953a8b26092a951a2519640934063409140a386a186709474926092a821964063406140a1656593529360929042a2514290964093406340a186a1656593529360929042a82142909640934063406140a165639432946543639260929642904242903290 box26365_12_gram139_run0_eq (run_from_eq row26365Orientation.signs 32 24 0xa79474a3a792a4927492a261a951a2514231321073a9a18691a521a5a195a293a9538143a8b2a392a762a932a951a321a386a186a2938463a9538143a8b27692634061407320a386a2938463a953a8b26092a951a2519640934063409140a386a186709474926092a821964063406140 box26365_12_gram139_run32_eq (box26365_12_gram139_run64_eq))

def box26365_12_gram139 : Tree 12 := .close 88 0xa79474a3a792a4927492a261a951a2514231321073a9a18691a521a5a195a293a9538143a8b2a392a762a932a951a321a386a186a2938463a9538143a8b27692634061407320a386a2938463a953a8b26092a951a2519640934063409140a386a186709474926092a821964063406140a1656593529360929042a2514290964093406340a186a1656593529360929042a82142909640934063406140a165639432946543639260929642904242903290
private theorem box26365_12_gram139_checked : box26365_12_gram139.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram129_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram139_run (by decide +kernel)

def box26365_12_gram129 : Tree 12 := .split 20 0xa261a186a821a261a186a821a261a186a82196409240a26190418043904284329132423132402140 2 9 (-77538066555244) box26365_12_gram130 box26365_12_gram139
private theorem box26365_12_gram129_checked : box26365_12_gram129.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram128_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram129_run box26365_12_gram129_left_eq box26365_12_gram129_right_eq box26365_12_gram130_checked box26365_12_gram139_checked

private def box26365_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram128_right.bind (run row26365Orientation.signs 2 0x32808462))).map Grid.toRows)
private def box26365_12_gram140_run0 : Option (Grid 12) := box26365_12_gram140_run0Rows.map Grid.ofRows
private theorem box26365_12_gram140_run0_eq : (box26365_12_gram128_right.bind (run row26365Orientation.signs 2 0x32808462)) = box26365_12_gram140_run0 := by decide +kernel

private theorem box26365_12_gram140_run : box26365_12_gram128_right.bind (run row26365Orientation.signs 2 0x32808462) = box26365_12_gram140_run0 :=
  box26365_12_gram140_run0_eq

private def box26365_12_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram140_run0 0 0 2 9 (-72088758595504) false).map Grid.toRows)
private def box26365_12_gram140_left : Option (Grid 12) := box26365_12_gram140_leftRows.map Grid.ofRows
private theorem box26365_12_gram140_left_eq : splitChild? row26365Orientation.signs box26365_12_gram140_run0 0 0 2 9 (-72088758595504) false = box26365_12_gram140_left := by decide +kernel

private def box26365_12_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram140_run0 0 0 2 9 (-72088758595504) true).map Grid.toRows)
private def box26365_12_gram140_right : Option (Grid 12) := box26365_12_gram140_rightRows.map Grid.ofRows
private theorem box26365_12_gram140_right_eq : splitChild? row26365Orientation.signs box26365_12_gram140_run0 0 0 2 9 (-72088758595504) true = box26365_12_gram140_right := by decide +kernel

private theorem box26365_12_gram141_run : box26365_12_gram140_left.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram140_left :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram140_left

private def box26365_12_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram140_left 0 0 2 4 (-69039356163708) false).map Grid.toRows)
private def box26365_12_gram141_left : Option (Grid 12) := box26365_12_gram141_leftRows.map Grid.ofRows
private theorem box26365_12_gram141_left_eq : splitChild? row26365Orientation.signs box26365_12_gram140_left 0 0 2 4 (-69039356163708) false = box26365_12_gram141_left := by decide +kernel

private def box26365_12_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram140_left 0 0 2 4 (-69039356163708) true).map Grid.toRows)
private def box26365_12_gram141_right : Option (Grid 12) := box26365_12_gram141_rightRows.map Grid.ofRows
private theorem box26365_12_gram141_right_eq : splitChild? row26365Orientation.signs box26365_12_gram140_left 0 0 2 4 (-69039356163708) true = box26365_12_gram141_right := by decide +kernel

private theorem box26365_12_gram142_run : box26365_12_gram141_left.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram141_left :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram141_left

private def box26365_12_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram141_left 0 0 2 9 (-94839057151027) false).map Grid.toRows)
private def box26365_12_gram142_left : Option (Grid 12) := box26365_12_gram142_leftRows.map Grid.ofRows
private theorem box26365_12_gram142_left_eq : splitChild? row26365Orientation.signs box26365_12_gram141_left 0 0 2 9 (-94839057151027) false = box26365_12_gram142_left := by decide +kernel

private def box26365_12_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram141_left 0 0 2 9 (-94839057151027) true).map Grid.toRows)
private def box26365_12_gram142_right : Option (Grid 12) := box26365_12_gram142_rightRows.map Grid.ofRows
private theorem box26365_12_gram142_right_eq : splitChild? row26365Orientation.signs box26365_12_gram141_left 0 0 2 9 (-94839057151027) true = box26365_12_gram142_right := by decide +kernel

private def box26365_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram142_left.bind (run row26365Orientation.signs 32 0x85bab5a7a79475a3a9537392a842a742a342853275328432a2514231a32153217340213074203210a386a186529370929072a84284325321634032402140213032107096219452933290216096409140913090726310709676927492609296429042))).map Grid.toRows)
private def box26365_12_gram143_run0 : Option (Grid 12) := box26365_12_gram143_run0Rows.map Grid.ofRows
private theorem box26365_12_gram143_run0_eq : (box26365_12_gram142_left.bind (run row26365Orientation.signs 32 0x85bab5a7a79475a3a9537392a842a742a342853275328432a2514231a32153217340213074203210a386a186529370929072a84284325321634032402140213032107096219452933290216096409140913090726310709676927492609296429042)) = box26365_12_gram143_run0 := by decide +kernel

private def box26365_12_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram143_run0.bind (run row26365Orientation.signs 17 0x85bab5a7a79475a3a9537392a842a742a342853275328432a2514231a32153217340))).map Grid.toRows)
private def box26365_12_gram143_run32 : Option (Grid 12) := box26365_12_gram143_run32Rows.map Grid.ofRows
private theorem box26365_12_gram143_run32_eq : (box26365_12_gram143_run0.bind (run row26365Orientation.signs 17 0x85bab5a7a79475a3a9537392a842a742a342853275328432a2514231a32153217340)) = box26365_12_gram143_run32 := by decide +kernel

private theorem box26365_12_gram143_run : box26365_12_gram142_left.bind (run row26365Orientation.signs 49 0x85bab5a7a79475a3a9537392a842a742a342853275328432a2514231a32153217340213074203210a386a186529370929072a84284325321634032402140213032107096219452933290216096409140913090726310709676927492609296429042) = box26365_12_gram143_run32 :=
  run_from_eq row26365Orientation.signs 32 17 0x85bab5a7a79475a3a9537392a842a742a342853275328432a2514231a32153217340213074203210a386a186529370929072a84284325321634032402140213032107096219452933290216096409140913090726310709676927492609296429042 box26365_12_gram143_run0_eq (box26365_12_gram143_run32_eq)

def box26365_12_gram143 : Tree 12 := .close 49 0x85bab5a7a79475a3a9537392a842a742a342853275328432a2514231a32153217340213074203210a386a186529370929072a84284325321634032402140213032107096219452933290216096409140913090726310709676927492609296429042
private theorem box26365_12_gram143_checked : box26365_12_gram143.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram142_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram143_run (by decide +kernel)

private def box26365_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram142_right.bind (run row26365Orientation.signs 32 0x312032a9a297a953a342a251a321532121402130a386a18652932143a84284326340324032102194609290729132329021609640631070967692609296429042))).map Grid.toRows)
private def box26365_12_gram144_run0 : Option (Grid 12) := box26365_12_gram144_run0Rows.map Grid.ofRows
private theorem box26365_12_gram144_run0_eq : (box26365_12_gram142_right.bind (run row26365Orientation.signs 32 0x312032a9a297a953a342a251a321532121402130a386a18652932143a84284326340324032102194609290729132329021609640631070967692609296429042)) = box26365_12_gram144_run0 := by decide +kernel

private theorem box26365_12_gram144_run : box26365_12_gram142_right.bind (run row26365Orientation.signs 32 0x312032a9a297a953a342a251a321532121402130a386a18652932143a84284326340324032102194609290729132329021609640631070967692609296429042) = box26365_12_gram144_run0 :=
  box26365_12_gram144_run0_eq

def box26365_12_gram144 : Tree 12 := .close 32 0x312032a9a297a953a342a251a321532121402130a386a18652932143a84284326340324032102194609290729132329021609640631070967692609296429042
private theorem box26365_12_gram144_checked : box26365_12_gram144.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram142_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram144_run (by decide +kernel)

def box26365_12_gram142 : Tree 12 := .split 0 0x0 2 9 (-94839057151027) box26365_12_gram143 box26365_12_gram144
private theorem box26365_12_gram142_checked : box26365_12_gram142.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram141_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram142_run box26365_12_gram142_left_eq box26365_12_gram142_right_eq box26365_12_gram143_checked box26365_12_gram144_checked

private def box26365_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram141_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042))).map Grid.toRows)
private def box26365_12_gram145_run0 : Option (Grid 12) := box26365_12_gram145_run0Rows.map Grid.ofRows
private theorem box26365_12_gram145_run0_eq : (box26365_12_gram141_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042)) = box26365_12_gram145_run0 := by decide +kernel

private theorem box26365_12_gram145_run : box26365_12_gram141_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042) = box26365_12_gram145_run0 :=
  box26365_12_gram145_run0_eq

def box26365_12_gram145 : Tree 12 := .close 6 0x824084308420804384628042
private theorem box26365_12_gram145_checked : box26365_12_gram145.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram141_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram145_run (by decide +kernel)

def box26365_12_gram141 : Tree 12 := .split 0 0x0 2 4 (-69039356163708) box26365_12_gram142 box26365_12_gram145
private theorem box26365_12_gram141_checked : box26365_12_gram141.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram140_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram141_run box26365_12_gram141_left_eq box26365_12_gram141_right_eq box26365_12_gram142_checked box26365_12_gram145_checked

private def box26365_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram140_right.bind (run row26365Orientation.signs 32 0xa186a165a842843265a1a25132404210a18621945293a84284322130421021943240213042102194324042102194913221303240321021949132213032909062))).map Grid.toRows)
private def box26365_12_gram146_run0 : Option (Grid 12) := box26365_12_gram146_run0Rows.map Grid.ofRows
private theorem box26365_12_gram146_run0_eq : (box26365_12_gram140_right.bind (run row26365Orientation.signs 32 0xa186a165a842843265a1a25132404210a18621945293a84284322130421021943240213042102194324042102194913221303240321021949132213032909062)) = box26365_12_gram146_run0 := by decide +kernel

private theorem box26365_12_gram146_run : box26365_12_gram140_right.bind (run row26365Orientation.signs 32 0xa186a165a842843265a1a25132404210a18621945293a84284322130421021943240213042102194324042102194913221303240321021949132213032909062) = box26365_12_gram146_run0 :=
  box26365_12_gram146_run0_eq

private def box26365_12_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram146_run0 0 0 2 4 (-78803082057598) false).map Grid.toRows)
private def box26365_12_gram146_left : Option (Grid 12) := box26365_12_gram146_leftRows.map Grid.ofRows
private theorem box26365_12_gram146_left_eq : splitChild? row26365Orientation.signs box26365_12_gram146_run0 0 0 2 4 (-78803082057598) false = box26365_12_gram146_left := by decide +kernel

private def box26365_12_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram146_run0 0 0 2 4 (-78803082057598) true).map Grid.toRows)
private def box26365_12_gram146_right : Option (Grid 12) := box26365_12_gram146_rightRows.map Grid.ofRows
private theorem box26365_12_gram146_right_eq : splitChild? row26365Orientation.signs box26365_12_gram146_run0 0 0 2 4 (-78803082057598) true = box26365_12_gram146_right := by decide +kernel

private def box26365_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram146_left.bind (run row26365Orientation.signs 26 0xa186a1958143a97284329132a951a2518460614021303210a186a165529380436092a842964290428432813265a1324021402130))).map Grid.toRows)
private def box26365_12_gram147_run0 : Option (Grid 12) := box26365_12_gram147_run0Rows.map Grid.ofRows
private theorem box26365_12_gram147_run0_eq : (box26365_12_gram146_left.bind (run row26365Orientation.signs 26 0xa186a1958143a97284329132a951a2518460614021303210a186a165529380436092a842964290428432813265a1324021402130)) = box26365_12_gram147_run0 := by decide +kernel

private theorem box26365_12_gram147_run : box26365_12_gram146_left.bind (run row26365Orientation.signs 26 0xa186a1958143a97284329132a951a2518460614021303210a186a165529380436092a842964290428432813265a1324021402130) = box26365_12_gram147_run0 :=
  box26365_12_gram147_run0_eq

def box26365_12_gram147 : Tree 12 := .close 26 0xa186a1958143a97284329132a951a2518460614021303210a186a165529380436092a842964290428432813265a1324021402130
private theorem box26365_12_gram147_checked : box26365_12_gram147.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram146_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram147_run (by decide +kernel)

private def box26365_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram146_right.bind (run row26365Orientation.signs 1 0x2140))).map Grid.toRows)
private def box26365_12_gram148_run0 : Option (Grid 12) := box26365_12_gram148_run0Rows.map Grid.ofRows
private theorem box26365_12_gram148_run0_eq : (box26365_12_gram146_right.bind (run row26365Orientation.signs 1 0x2140)) = box26365_12_gram148_run0 := by decide +kernel

private theorem box26365_12_gram148_run : box26365_12_gram146_right.bind (run row26365Orientation.signs 1 0x2140) = box26365_12_gram148_run0 :=
  box26365_12_gram148_run0_eq

def box26365_12_gram148 : Tree 12 := .close 1 0x2140
private theorem box26365_12_gram148_checked : box26365_12_gram148.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram146_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram148_run (by decide +kernel)

def box26365_12_gram146 : Tree 12 := .split 32 0xa186a165a842843265a1a25132404210a18621945293a84284322130421021943240213042102194324042102194913221303240321021949132213032909062 2 4 (-78803082057598) box26365_12_gram147 box26365_12_gram148
private theorem box26365_12_gram146_checked : box26365_12_gram146.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram140_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram146_run box26365_12_gram146_left_eq box26365_12_gram146_right_eq box26365_12_gram147_checked box26365_12_gram148_checked

def box26365_12_gram140 : Tree 12 := .split 2 0x32808462 2 9 (-72088758595504) box26365_12_gram141 box26365_12_gram146
private theorem box26365_12_gram140_checked : box26365_12_gram140.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram128_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram140_run box26365_12_gram140_left_eq box26365_12_gram140_right_eq box26365_12_gram141_checked box26365_12_gram146_checked

def box26365_12_gram128 : Tree 12 := .split 0 0x0 2 4 (-107426094821647) box26365_12_gram129 box26365_12_gram140
theorem box26365_12_gram128_checked : box26365_12_gram128.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram128_run box26365_12_gram128_left_eq box26365_12_gram128_right_eq box26365_12_gram129_checked box26365_12_gram140_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
