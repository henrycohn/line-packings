module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram470_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_4_gram490_run0 : Option (Grid 11) := box17503_4_gram490_run0Rows.map Grid.ofRows
private theorem box17503_4_gram490_run0_eq : (box17503_4_gram470_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_4_gram490_run0 := by decide +kernel

private theorem box17503_4_gram490_run : box17503_4_gram470_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_4_gram490_run0 :=
  box17503_4_gram490_run0_eq

private def box17503_4_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram490_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram490_left : Option (Grid 11) := box17503_4_gram490_leftRows.map Grid.ofRows
private theorem box17503_4_gram490_left_eq : splitChild? row17503Orientation.signs box17503_4_gram490_run0 0 0 1 8 (121934801418028) false = box17503_4_gram490_left := by decide +kernel

private def box17503_4_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram490_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram490_right : Option (Grid 11) := box17503_4_gram490_rightRows.map Grid.ofRows
private theorem box17503_4_gram490_right_eq : splitChild? row17503Orientation.signs box17503_4_gram490_run0 0 0 1 8 (121934801418028) true = box17503_4_gram490_right := by decide +kernel

private def box17503_4_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram490_left.bind (run row17503Orientation.signs 4 0x408184a193818031))).map Grid.toRows)
private def box17503_4_gram491_run0 : Option (Grid 11) := box17503_4_gram491_run0Rows.map Grid.ofRows
private theorem box17503_4_gram491_run0_eq : (box17503_4_gram490_left.bind (run row17503Orientation.signs 4 0x408184a193818031)) = box17503_4_gram491_run0 := by decide +kernel

private theorem box17503_4_gram491_run : box17503_4_gram490_left.bind (run row17503Orientation.signs 4 0x408184a193818031) = box17503_4_gram491_run0 :=
  box17503_4_gram491_run0_eq

private def box17503_4_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram491_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram491_left : Option (Grid 11) := box17503_4_gram491_leftRows.map Grid.ofRows
private theorem box17503_4_gram491_left_eq : splitChild? row17503Orientation.signs box17503_4_gram491_run0 0 0 1 10 (132287420100097) false = box17503_4_gram491_left := by decide +kernel

private def box17503_4_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram491_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram491_right : Option (Grid 11) := box17503_4_gram491_rightRows.map Grid.ofRows
private theorem box17503_4_gram491_right_eq : splitChild? row17503Orientation.signs box17503_4_gram491_run0 0 0 1 10 (132287420100097) true = box17503_4_gram491_right := by decide +kernel

private def box17503_4_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram491_left.bind (run row17503Orientation.signs 3 0x84a1a081a041))).map Grid.toRows)
private def box17503_4_gram492_run0 : Option (Grid 11) := box17503_4_gram492_run0Rows.map Grid.ofRows
private theorem box17503_4_gram492_run0_eq : (box17503_4_gram491_left.bind (run row17503Orientation.signs 3 0x84a1a081a041)) = box17503_4_gram492_run0 := by decide +kernel

private theorem box17503_4_gram492_run : box17503_4_gram491_left.bind (run row17503Orientation.signs 3 0x84a1a081a041) = box17503_4_gram492_run0 :=
  box17503_4_gram492_run0_eq

private def box17503_4_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram492_run0 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram492_left : Option (Grid 11) := box17503_4_gram492_leftRows.map Grid.ofRows
private theorem box17503_4_gram492_left_eq : splitChild? row17503Orientation.signs box17503_4_gram492_run0 0 0 8 10 (-132287420100098) false = box17503_4_gram492_left := by decide +kernel

private def box17503_4_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram492_run0 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram492_right : Option (Grid 11) := box17503_4_gram492_rightRows.map Grid.ofRows
private theorem box17503_4_gram492_right_eq : splitChild? row17503Orientation.signs box17503_4_gram492_run0 0 0 8 10 (-132287420100098) true = box17503_4_gram492_right := by decide +kernel

private def box17503_4_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram492_left.bind (run row17503Orientation.signs 8 0x2176619491a272a1a98064806420a28582a04280615260524281a251904142a0218051a850a882a5a28584a1a0814081))).map Grid.toRows)
private def box17503_4_gram493_run0 : Option (Grid 11) := box17503_4_gram493_run0Rows.map Grid.ofRows
private theorem box17503_4_gram493_run0_eq : (box17503_4_gram492_left.bind (run row17503Orientation.signs 8 0x2176619491a272a1a98064806420a28582a04280615260524281a251904142a0218051a850a882a5a28584a1a0814081)) = box17503_4_gram493_run0 := by decide +kernel

private def box17503_4_gram493_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram493_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1a98064806420a28582a04280615260524281a251904142a0))).map Grid.toRows)
private def box17503_4_gram493_run8 : Option (Grid 11) := box17503_4_gram493_run8Rows.map Grid.ofRows
private theorem box17503_4_gram493_run8_eq : (box17503_4_gram493_run0.bind (run row17503Orientation.signs 8 0x2176619491a272a1a98064806420a28582a04280615260524281a251904142a0)) = box17503_4_gram493_run8 := by decide +kernel

private def box17503_4_gram493_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram493_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a1a98064806420a285))).map Grid.toRows)
private def box17503_4_gram493_run16 : Option (Grid 11) := box17503_4_gram493_run16Rows.map Grid.ofRows
private theorem box17503_4_gram493_run16_eq : (box17503_4_gram493_run8.bind (run row17503Orientation.signs 8 0x2176619491a272a1a98064806420a285)) = box17503_4_gram493_run16 := by decide +kernel

private theorem box17503_4_gram493_run : box17503_4_gram492_left.bind (run row17503Orientation.signs 24 0x2176619491a272a1a98064806420a28582a04280615260524281a251904142a0218051a850a882a5a28584a1a0814081) = box17503_4_gram493_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x2176619491a272a1a98064806420a28582a04280615260524281a251904142a0218051a850a882a5a28584a1a0814081 box17503_4_gram493_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x2176619491a272a1a98064806420a28582a04280615260524281a251904142a0 box17503_4_gram493_run8_eq (box17503_4_gram493_run16_eq))

def box17503_4_gram493 : Tree 11 := .close 24 0x2176619491a272a1a98064806420a28582a04280615260524281a251904142a0218051a850a882a5a28584a1a0814081
private theorem box17503_4_gram493_checked : box17503_4_gram493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram492_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram493_run (by decide +kernel)

private def box17503_4_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram492_right.bind (run row17503Orientation.signs 8 0x90a2a982a082905292a182a0a980927672a5a28591849084906275a192a197814081904184a082a0a98071a491847453605287a175a154a143814081a251904184a02180215075a853a851a850a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_4_gram494_run0 : Option (Grid 11) := box17503_4_gram494_run0Rows.map Grid.ofRows
private theorem box17503_4_gram494_run0_eq : (box17503_4_gram492_right.bind (run row17503Orientation.signs 8 0x90a2a982a082905292a182a0a980927672a5a28591849084906275a192a197814081904184a082a0a98071a491847453605287a175a154a143814081a251904184a02180215075a853a851a850a887a3a381a081408184a0)) = box17503_4_gram494_run0 := by decide +kernel

private def box17503_4_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram494_run0.bind (run row17503Orientation.signs 8 0x90a2a982a082905292a182a0a980927672a5a28591849084906275a192a197814081904184a082a0a98071a491847453605287a175a154a143814081a251904184a02180215075a8))).map Grid.toRows)
private def box17503_4_gram494_run8 : Option (Grid 11) := box17503_4_gram494_run8Rows.map Grid.ofRows
private theorem box17503_4_gram494_run8_eq : (box17503_4_gram494_run0.bind (run row17503Orientation.signs 8 0x90a2a982a082905292a182a0a980927672a5a28591849084906275a192a197814081904184a082a0a98071a491847453605287a175a154a143814081a251904184a02180215075a8)) = box17503_4_gram494_run8 := by decide +kernel

private def box17503_4_gram494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram494_run8.bind (run row17503Orientation.signs 8 0x90a2a982a082905292a182a0a980927672a5a28591849084906275a192a197814081904184a082a0a98071a491847453605287a175a154a1))).map Grid.toRows)
private def box17503_4_gram494_run16 : Option (Grid 11) := box17503_4_gram494_run16Rows.map Grid.ofRows
private theorem box17503_4_gram494_run16_eq : (box17503_4_gram494_run8.bind (run row17503Orientation.signs 8 0x90a2a982a082905292a182a0a980927672a5a28591849084906275a192a197814081904184a082a0a98071a491847453605287a175a154a1)) = box17503_4_gram494_run16 := by decide +kernel

private def box17503_4_gram494_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram494_run16.bind (run row17503Orientation.signs 8 0x90a2a982a082905292a182a0a980927672a5a28591849084906275a192a197814081904184a082a0))).map Grid.toRows)
private def box17503_4_gram494_run24 : Option (Grid 11) := box17503_4_gram494_run24Rows.map Grid.ofRows
private theorem box17503_4_gram494_run24_eq : (box17503_4_gram494_run16.bind (run row17503Orientation.signs 8 0x90a2a982a082905292a182a0a980927672a5a28591849084906275a192a197814081904184a082a0)) = box17503_4_gram494_run24 := by decide +kernel

private def box17503_4_gram494_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram494_run24.bind (run row17503Orientation.signs 8 0x90a2a982a082905292a182a0a980927672a5a28591849084))).map Grid.toRows)
private def box17503_4_gram494_run32 : Option (Grid 11) := box17503_4_gram494_run32Rows.map Grid.ofRows
private theorem box17503_4_gram494_run32_eq : (box17503_4_gram494_run24.bind (run row17503Orientation.signs 8 0x90a2a982a082905292a182a0a980927672a5a28591849084)) = box17503_4_gram494_run32 := by decide +kernel

private def box17503_4_gram494_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram494_run32.bind (run row17503Orientation.signs 4 0x90a2a982a0829052))).map Grid.toRows)
private def box17503_4_gram494_run40 : Option (Grid 11) := box17503_4_gram494_run40Rows.map Grid.ofRows
private theorem box17503_4_gram494_run40_eq : (box17503_4_gram494_run32.bind (run row17503Orientation.signs 4 0x90a2a982a0829052)) = box17503_4_gram494_run40 := by decide +kernel

private theorem box17503_4_gram494_run : box17503_4_gram492_right.bind (run row17503Orientation.signs 44 0x90a2a982a082905292a182a0a980927672a5a28591849084906275a192a197814081904184a082a0a98071a491847453605287a175a154a143814081a251904184a02180215075a853a851a850a887a3a381a081408184a0) = box17503_4_gram494_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x90a2a982a082905292a182a0a980927672a5a28591849084906275a192a197814081904184a082a0a98071a491847453605287a175a154a143814081a251904184a02180215075a853a851a850a887a3a381a081408184a0 box17503_4_gram494_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x90a2a982a082905292a182a0a980927672a5a28591849084906275a192a197814081904184a082a0a98071a491847453605287a175a154a143814081a251904184a02180215075a8 box17503_4_gram494_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x90a2a982a082905292a182a0a980927672a5a28591849084906275a192a197814081904184a082a0a98071a491847453605287a175a154a1 box17503_4_gram494_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x90a2a982a082905292a182a0a980927672a5a28591849084906275a192a197814081904184a082a0 box17503_4_gram494_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2a982a082905292a182a0a980927672a5a28591849084 box17503_4_gram494_run32_eq (box17503_4_gram494_run40_eq)))))

def box17503_4_gram494 : Tree 11 := .close 44 0x90a2a982a082905292a182a0a980927672a5a28591849084906275a192a197814081904184a082a0a98071a491847453605287a175a154a143814081a251904184a02180215075a853a851a850a887a3a381a081408184a0
private theorem box17503_4_gram494_checked : box17503_4_gram494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram492_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram494_run (by decide +kernel)

def box17503_4_gram492 : Tree 11 := .split 3 0x84a1a081a041 8 10 (-132287420100098) box17503_4_gram493 box17503_4_gram494
private theorem box17503_4_gram492_checked : box17503_4_gram492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram491_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram492_run box17503_4_gram492_left_eq box17503_4_gram492_right_eq box17503_4_gram493_checked box17503_4_gram494_checked

private def box17503_4_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram491_right.bind (run row17503Orientation.signs 8 0xa041504354a1a98143814081903153a891a891a451a484a1a381))).map Grid.toRows)
private def box17503_4_gram495_run0 : Option (Grid 11) := box17503_4_gram495_run0Rows.map Grid.ofRows
private theorem box17503_4_gram495_run0_eq : (box17503_4_gram491_right.bind (run row17503Orientation.signs 8 0xa041504354a1a98143814081903153a891a891a451a484a1a381)) = box17503_4_gram495_run0 := by decide +kernel

private def box17503_4_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram495_run0.bind (run row17503Orientation.signs 5 0xa041504354a1a9814381))).map Grid.toRows)
private def box17503_4_gram495_run8 : Option (Grid 11) := box17503_4_gram495_run8Rows.map Grid.ofRows
private theorem box17503_4_gram495_run8_eq : (box17503_4_gram495_run0.bind (run row17503Orientation.signs 5 0xa041504354a1a9814381)) = box17503_4_gram495_run8 := by decide +kernel

private theorem box17503_4_gram495_run : box17503_4_gram491_right.bind (run row17503Orientation.signs 13 0xa041504354a1a98143814081903153a891a891a451a484a1a381) = box17503_4_gram495_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa041504354a1a98143814081903153a891a891a451a484a1a381 box17503_4_gram495_run0_eq (box17503_4_gram495_run8_eq)

private def box17503_4_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram495_run8 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram495_left : Option (Grid 11) := box17503_4_gram495_leftRows.map Grid.ofRows
private theorem box17503_4_gram495_left_eq : splitChild? row17503Orientation.signs box17503_4_gram495_run8 0 0 8 10 (-132287420100098) false = box17503_4_gram495_left := by decide +kernel

private def box17503_4_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram495_run8 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram495_right : Option (Grid 11) := box17503_4_gram495_rightRows.map Grid.ofRows
private theorem box17503_4_gram495_right_eq : splitChild? row17503Orientation.signs box17503_4_gram495_run8 0 0 8 10 (-132287420100098) true = box17503_4_gram495_right := by decide +kernel

private def box17503_4_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram495_left.bind (run row17503Orientation.signs 8 0x609260829062605292a1823121a950a8608486926592a092a082905292a1a941823191802180a2859052928182313210954354a192a193819081218053a891a851a850a882a584a190a1a981))).map Grid.toRows)
private def box17503_4_gram496_run0 : Option (Grid 11) := box17503_4_gram496_run0Rows.map Grid.ofRows
private theorem box17503_4_gram496_run0_eq : (box17503_4_gram495_left.bind (run row17503Orientation.signs 8 0x609260829062605292a1823121a950a8608486926592a092a082905292a1a941823191802180a2859052928182313210954354a192a193819081218053a891a851a850a882a584a190a1a981)) = box17503_4_gram496_run0 := by decide +kernel

private def box17503_4_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram496_run0.bind (run row17503Orientation.signs 8 0x609260829062605292a1823121a950a8608486926592a092a082905292a1a941823191802180a2859052928182313210954354a192a1938190812180))).map Grid.toRows)
private def box17503_4_gram496_run8 : Option (Grid 11) := box17503_4_gram496_run8Rows.map Grid.ofRows
private theorem box17503_4_gram496_run8_eq : (box17503_4_gram496_run0.bind (run row17503Orientation.signs 8 0x609260829062605292a1823121a950a8608486926592a092a082905292a1a941823191802180a2859052928182313210954354a192a1938190812180)) = box17503_4_gram496_run8 := by decide +kernel

private def box17503_4_gram496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram496_run8.bind (run row17503Orientation.signs 8 0x609260829062605292a1823121a950a8608486926592a092a082905292a1a941823191802180a28590529281))).map Grid.toRows)
private def box17503_4_gram496_run16 : Option (Grid 11) := box17503_4_gram496_run16Rows.map Grid.ofRows
private theorem box17503_4_gram496_run16_eq : (box17503_4_gram496_run8.bind (run row17503Orientation.signs 8 0x609260829062605292a1823121a950a8608486926592a092a082905292a1a941823191802180a28590529281)) = box17503_4_gram496_run16 := by decide +kernel

private def box17503_4_gram496_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram496_run16.bind (run row17503Orientation.signs 8 0x609260829062605292a1823121a950a8608486926592a092a0829052))).map Grid.toRows)
private def box17503_4_gram496_run24 : Option (Grid 11) := box17503_4_gram496_run24Rows.map Grid.ofRows
private theorem box17503_4_gram496_run24_eq : (box17503_4_gram496_run16.bind (run row17503Orientation.signs 8 0x609260829062605292a1823121a950a8608486926592a092a0829052)) = box17503_4_gram496_run24 := by decide +kernel

private def box17503_4_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram496_run24.bind (run row17503Orientation.signs 6 0x609260829062605292a18231))).map Grid.toRows)
private def box17503_4_gram496_run32 : Option (Grid 11) := box17503_4_gram496_run32Rows.map Grid.ofRows
private theorem box17503_4_gram496_run32_eq : (box17503_4_gram496_run24.bind (run row17503Orientation.signs 6 0x609260829062605292a18231)) = box17503_4_gram496_run32 := by decide +kernel

private theorem box17503_4_gram496_run : box17503_4_gram495_left.bind (run row17503Orientation.signs 38 0x609260829062605292a1823121a950a8608486926592a092a082905292a1a941823191802180a2859052928182313210954354a192a193819081218053a891a851a850a882a584a190a1a981) = box17503_4_gram496_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x609260829062605292a1823121a950a8608486926592a092a082905292a1a941823191802180a2859052928182313210954354a192a193819081218053a891a851a850a882a584a190a1a981 box17503_4_gram496_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x609260829062605292a1823121a950a8608486926592a092a082905292a1a941823191802180a2859052928182313210954354a192a1938190812180 box17503_4_gram496_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x609260829062605292a1823121a950a8608486926592a092a082905292a1a941823191802180a28590529281 box17503_4_gram496_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x609260829062605292a1823121a950a8608486926592a092a0829052 box17503_4_gram496_run24_eq (box17503_4_gram496_run32_eq))))

def box17503_4_gram496 : Tree 11 := .close 38 0x609260829062605292a1823121a950a8608486926592a092a082905292a1a941823191802180a2859052928182313210954354a192a193819081218053a891a851a850a882a584a190a1a981
private theorem box17503_4_gram496_checked : box17503_4_gram496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram495_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram496_run (by decide +kernel)

private def box17503_4_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram495_right.bind (run row17503Orientation.signs 8 0x4098809490a2a082905292a1a28582a0a980954354a190814081a2512180215091a851a850a884a190a1a081))).map Grid.toRows)
private def box17503_4_gram497_run0 : Option (Grid 11) := box17503_4_gram497_run0Rows.map Grid.ofRows
private theorem box17503_4_gram497_run0_eq : (box17503_4_gram495_right.bind (run row17503Orientation.signs 8 0x4098809490a2a082905292a1a28582a0a980954354a190814081a2512180215091a851a850a884a190a1a081)) = box17503_4_gram497_run0 := by decide +kernel

private def box17503_4_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram497_run0.bind (run row17503Orientation.signs 8 0x4098809490a2a082905292a1a28582a0a980954354a190814081a251))).map Grid.toRows)
private def box17503_4_gram497_run8 : Option (Grid 11) := box17503_4_gram497_run8Rows.map Grid.ofRows
private theorem box17503_4_gram497_run8_eq : (box17503_4_gram497_run0.bind (run row17503Orientation.signs 8 0x4098809490a2a082905292a1a28582a0a980954354a190814081a251)) = box17503_4_gram497_run8 := by decide +kernel

private def box17503_4_gram497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram497_run8.bind (run row17503Orientation.signs 6 0x4098809490a2a082905292a1))).map Grid.toRows)
private def box17503_4_gram497_run16 : Option (Grid 11) := box17503_4_gram497_run16Rows.map Grid.ofRows
private theorem box17503_4_gram497_run16_eq : (box17503_4_gram497_run8.bind (run row17503Orientation.signs 6 0x4098809490a2a082905292a1)) = box17503_4_gram497_run16 := by decide +kernel

private theorem box17503_4_gram497_run : box17503_4_gram495_right.bind (run row17503Orientation.signs 22 0x4098809490a2a082905292a1a28582a0a980954354a190814081a2512180215091a851a850a884a190a1a081) = box17503_4_gram497_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x4098809490a2a082905292a1a28582a0a980954354a190814081a2512180215091a851a850a884a190a1a081 box17503_4_gram497_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x4098809490a2a082905292a1a28582a0a980954354a190814081a251 box17503_4_gram497_run8_eq (box17503_4_gram497_run16_eq))

def box17503_4_gram497 : Tree 11 := .close 22 0x4098809490a2a082905292a1a28582a0a980954354a190814081a2512180215091a851a850a884a190a1a081
private theorem box17503_4_gram497_checked : box17503_4_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram495_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram497_run (by decide +kernel)

def box17503_4_gram495 : Tree 11 := .split 13 0xa041504354a1a98143814081903153a891a891a451a484a1a381 8 10 (-132287420100098) box17503_4_gram496 box17503_4_gram497
private theorem box17503_4_gram495_checked : box17503_4_gram495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram491_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram495_run box17503_4_gram495_left_eq box17503_4_gram495_right_eq box17503_4_gram496_checked box17503_4_gram497_checked

def box17503_4_gram491 : Tree 11 := .split 4 0x408184a193818031 1 10 (132287420100097) box17503_4_gram492 box17503_4_gram495
private theorem box17503_4_gram491_checked : box17503_4_gram491.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram490_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram491_run box17503_4_gram491_left_eq box17503_4_gram491_right_eq box17503_4_gram492_checked box17503_4_gram495_checked

private def box17503_4_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram490_right.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_4_gram498_run0 : Option (Grid 11) := box17503_4_gram498_run0Rows.map Grid.ofRows
private theorem box17503_4_gram498_run0_eq : (box17503_4_gram490_right.bind (run row17503Orientation.signs 1 0x9381)) = box17503_4_gram498_run0 := by decide +kernel

private theorem box17503_4_gram498_run : box17503_4_gram490_right.bind (run row17503Orientation.signs 1 0x9381) = box17503_4_gram498_run0 :=
  box17503_4_gram498_run0_eq

private def box17503_4_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram498_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram498_left : Option (Grid 11) := box17503_4_gram498_leftRows.map Grid.ofRows
private theorem box17503_4_gram498_left_eq : splitChild? row17503Orientation.signs box17503_4_gram498_run0 0 0 1 10 (132287420100097) false = box17503_4_gram498_left := by decide +kernel

private def box17503_4_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram498_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram498_right : Option (Grid 11) := box17503_4_gram498_rightRows.map Grid.ofRows
private theorem box17503_4_gram498_right_eq : splitChild? row17503Orientation.signs box17503_4_gram498_run0 0 0 1 10 (132287420100097) true = box17503_4_gram498_right := by decide +kernel

private theorem box17503_4_gram499_run : box17503_4_gram498_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram498_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram498_left

private def box17503_4_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram498_left 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram499_left : Option (Grid 11) := box17503_4_gram499_leftRows.map Grid.ofRows
private theorem box17503_4_gram499_left_eq : splitChild? row17503Orientation.signs box17503_4_gram498_left 0 0 8 10 (-132287420100098) false = box17503_4_gram499_left := by decide +kernel

private def box17503_4_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram498_left 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram499_right : Option (Grid 11) := box17503_4_gram499_rightRows.map Grid.ofRows
private theorem box17503_4_gram499_right_eq : splitChild? row17503Orientation.signs box17503_4_gram498_left 0 0 8 10 (-132287420100098) true = box17503_4_gram499_right := by decide +kernel

private def box17503_4_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram499_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a1519871a4954374a154a151987453954375a154a15198954354a15198954354a153a85198954354a193814381a371903175a853a891a851a882a5718387a184a1a381))).map Grid.toRows)
private def box17503_4_gram500_run0 : Option (Grid 11) := box17503_4_gram500_run0Rows.map Grid.ofRows
private theorem box17503_4_gram500_run0_eq : (box17503_4_gram499_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a1519871a4954374a154a151987453954375a154a15198954354a15198954354a153a85198954354a193814381a371903175a853a891a851a882a5718387a184a1a381)) = box17503_4_gram500_run0 := by decide +kernel

private def box17503_4_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram500_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a1519871a4954374a154a151987453954375a154a15198954354a15198954354a153a85198954354a193814381a371903175a8))).map Grid.toRows)
private def box17503_4_gram500_run8 : Option (Grid 11) := box17503_4_gram500_run8Rows.map Grid.ofRows
private theorem box17503_4_gram500_run8_eq : (box17503_4_gram500_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a1519871a4954374a154a151987453954375a154a15198954354a15198954354a153a85198954354a193814381a371903175a8)) = box17503_4_gram500_run8 := by decide +kernel

private def box17503_4_gram500_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram500_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a1519871a4954374a154a151987453954375a154a15198954354a15198954354a153a8))).map Grid.toRows)
private def box17503_4_gram500_run16 : Option (Grid 11) := box17503_4_gram500_run16Rows.map Grid.ofRows
private theorem box17503_4_gram500_run16_eq : (box17503_4_gram500_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a1519871a4954374a154a151987453954375a154a15198954354a15198954354a153a8)) = box17503_4_gram500_run16 := by decide +kernel

private def box17503_4_gram500_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram500_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a1519871a4954374a154a151987453954375a1))).map Grid.toRows)
private def box17503_4_gram500_run24 : Option (Grid 11) := box17503_4_gram500_run24Rows.map Grid.ofRows
private theorem box17503_4_gram500_run24_eq : (box17503_4_gram500_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a1519871a4954374a154a151987453954375a1)) = box17503_4_gram500_run24 := by decide +kernel

private def box17503_4_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram500_run24.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a15198))).map Grid.toRows)
private def box17503_4_gram500_run32 : Option (Grid 11) := box17503_4_gram500_run32Rows.map Grid.ofRows
private theorem box17503_4_gram500_run32_eq : (box17503_4_gram500_run24.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a15198)) = box17503_4_gram500_run32 := by decide +kernel

private def box17503_4_gram500_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram500_run32.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a1))).map Grid.toRows)
private def box17503_4_gram500_run40 : Option (Grid 11) := box17503_4_gram500_run40Rows.map Grid.ofRows
private theorem box17503_4_gram500_run40_eq : (box17503_4_gram500_run32.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a1)) = box17503_4_gram500_run40 := by decide +kernel

private def box17503_4_gram500_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram500_run40.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198))).map Grid.toRows)
private def box17503_4_gram500_run48 : Option (Grid 11) := box17503_4_gram500_run48Rows.map Grid.ofRows
private theorem box17503_4_gram500_run48_eq : (box17503_4_gram500_run40.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198)) = box17503_4_gram500_run48 := by decide +kernel

private def box17503_4_gram500_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram500_run48.bind (run row17503Orientation.signs 2 0x51989543))).map Grid.toRows)
private def box17503_4_gram500_run56 : Option (Grid 11) := box17503_4_gram500_run56Rows.map Grid.ofRows
private theorem box17503_4_gram500_run56_eq : (box17503_4_gram500_run48.bind (run row17503Orientation.signs 2 0x51989543)) = box17503_4_gram500_run56 := by decide +kernel

private theorem box17503_4_gram500_run : box17503_4_gram499_left.bind (run row17503Orientation.signs 58 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a1519871a4954374a154a151987453954375a154a15198954354a15198954354a153a85198954354a193814381a371903175a853a891a851a882a5718387a184a1a381) = box17503_4_gram500_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a1519871a4954374a154a151987453954375a154a15198954354a15198954354a153a85198954354a193814381a371903175a853a891a851a882a5718387a184a1a381 box17503_4_gram500_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a1519871a4954374a154a151987453954375a154a15198954354a15198954354a153a85198954354a193814381a371903175a8 box17503_4_gram500_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a1519871a4954374a154a151987453954375a154a15198954354a15198954354a153a8 box17503_4_gram500_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a1519871a4954374a154a151987453954375a1 box17503_4_gram500_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a15198 box17503_4_gram500_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a1 box17503_4_gram500_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x5198954354a15198954354a15198954354a15198 box17503_4_gram500_run48_eq (box17503_4_gram500_run56_eq)))))))

private def box17503_4_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram500_run56 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram500_left : Option (Grid 11) := box17503_4_gram500_leftRows.map Grid.ofRows
private theorem box17503_4_gram500_left_eq : splitChild? row17503Orientation.signs box17503_4_gram500_run56 0 0 1 8 (134340177725078) false = box17503_4_gram500_left := by decide +kernel

private def box17503_4_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram500_run56 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram500_right : Option (Grid 11) := box17503_4_gram500_rightRows.map Grid.ofRows
private theorem box17503_4_gram500_right_eq : splitChild? row17503Orientation.signs box17503_4_gram500_run56 0 0 1 8 (134340177725078) true = box17503_4_gram500_right := by decide +kernel

private def box17503_4_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram500_left.bind (run row17503Orientation.signs 8 0x8064869260929052605292a16571a25182a0a98064802180215050a89276605297a175a1a0814081a2517251a031a98051a890a850a87183a083504387a175a184a1a381a08190818031))).map Grid.toRows)
private def box17503_4_gram501_run0 : Option (Grid 11) := box17503_4_gram501_run0Rows.map Grid.ofRows
private theorem box17503_4_gram501_run0_eq : (box17503_4_gram500_left.bind (run row17503Orientation.signs 8 0x8064869260929052605292a16571a25182a0a98064802180215050a89276605297a175a1a0814081a2517251a031a98051a890a850a87183a083504387a175a184a1a381a08190818031)) = box17503_4_gram501_run0 := by decide +kernel

private def box17503_4_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram501_run0.bind (run row17503Orientation.signs 8 0x8064869260929052605292a16571a25182a0a98064802180215050a89276605297a175a1a0814081a2517251a031a98051a890a850a87183a083))).map Grid.toRows)
private def box17503_4_gram501_run8 : Option (Grid 11) := box17503_4_gram501_run8Rows.map Grid.ofRows
private theorem box17503_4_gram501_run8_eq : (box17503_4_gram501_run0.bind (run row17503Orientation.signs 8 0x8064869260929052605292a16571a25182a0a98064802180215050a89276605297a175a1a0814081a2517251a031a98051a890a850a87183a083)) = box17503_4_gram501_run8 := by decide +kernel

private def box17503_4_gram501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram501_run8.bind (run row17503Orientation.signs 8 0x8064869260929052605292a16571a25182a0a98064802180215050a89276605297a175a1a0814081a251))).map Grid.toRows)
private def box17503_4_gram501_run16 : Option (Grid 11) := box17503_4_gram501_run16Rows.map Grid.ofRows
private theorem box17503_4_gram501_run16_eq : (box17503_4_gram501_run8.bind (run row17503Orientation.signs 8 0x8064869260929052605292a16571a25182a0a98064802180215050a89276605297a175a1a0814081a251)) = box17503_4_gram501_run16 := by decide +kernel

private def box17503_4_gram501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram501_run16.bind (run row17503Orientation.signs 8 0x8064869260929052605292a16571a25182a0a980648021802150))).map Grid.toRows)
private def box17503_4_gram501_run24 : Option (Grid 11) := box17503_4_gram501_run24Rows.map Grid.ofRows
private theorem box17503_4_gram501_run24_eq : (box17503_4_gram501_run16.bind (run row17503Orientation.signs 8 0x8064869260929052605292a16571a25182a0a980648021802150)) = box17503_4_gram501_run24 := by decide +kernel

private def box17503_4_gram501_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram501_run24.bind (run row17503Orientation.signs 5 0x80648692609290526052))).map Grid.toRows)
private def box17503_4_gram501_run32 : Option (Grid 11) := box17503_4_gram501_run32Rows.map Grid.ofRows
private theorem box17503_4_gram501_run32_eq : (box17503_4_gram501_run24.bind (run row17503Orientation.signs 5 0x80648692609290526052)) = box17503_4_gram501_run32 := by decide +kernel

private theorem box17503_4_gram501_run : box17503_4_gram500_left.bind (run row17503Orientation.signs 37 0x8064869260929052605292a16571a25182a0a98064802180215050a89276605297a175a1a0814081a2517251a031a98051a890a850a87183a083504387a175a184a1a381a08190818031) = box17503_4_gram501_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8064869260929052605292a16571a25182a0a98064802180215050a89276605297a175a1a0814081a2517251a031a98051a890a850a87183a083504387a175a184a1a381a08190818031 box17503_4_gram501_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8064869260929052605292a16571a25182a0a98064802180215050a89276605297a175a1a0814081a2517251a031a98051a890a850a87183a083 box17503_4_gram501_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8064869260929052605292a16571a25182a0a98064802180215050a89276605297a175a1a0814081a251 box17503_4_gram501_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8064869260929052605292a16571a25182a0a980648021802150 box17503_4_gram501_run24_eq (box17503_4_gram501_run32_eq))))

def box17503_4_gram501 : Tree 11 := .close 37 0x8064869260929052605292a16571a25182a0a98064802180215050a89276605297a175a1a0814081a2517251a031a98051a890a850a87183a083504387a175a184a1a381a08190818031
private theorem box17503_4_gram501_checked : box17503_4_gram501.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram500_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram501_run (by decide +kernel)

private def box17503_4_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram500_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a94191a851a8519891847183954387a175a184a19381))).map Grid.toRows)
private def box17503_4_gram502_run0 : Option (Grid 11) := box17503_4_gram502_run0Rows.map Grid.ofRows
private theorem box17503_4_gram502_run0_eq : (box17503_4_gram500_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a94191a851a8519891847183954387a175a184a19381)) = box17503_4_gram502_run0 := by decide +kernel

private def box17503_4_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram502_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a94191a851a8))).map Grid.toRows)
private def box17503_4_gram502_run8 : Option (Grid 11) := box17503_4_gram502_run8Rows.map Grid.ofRows
private theorem box17503_4_gram502_run8_eq : (box17503_4_gram502_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a94191a851a8)) = box17503_4_gram502_run8 := by decide +kernel

private def box17503_4_gram502_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram502_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276))).map Grid.toRows)
private def box17503_4_gram502_run16 : Option (Grid 11) := box17503_4_gram502_run16Rows.map Grid.ofRows
private theorem box17503_4_gram502_run16_eq : (box17503_4_gram502_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276)) = box17503_4_gram502_run16 := by decide +kernel

private theorem box17503_4_gram502_run : box17503_4_gram500_right.bind (run row17503Orientation.signs 20 0x321032a921a9927697a19381a371a2517251a94191a851a8519891847183954387a175a184a19381) = box17503_4_gram502_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a9927697a19381a371a2517251a94191a851a8519891847183954387a175a184a19381 box17503_4_gram502_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9927697a19381a371a2517251a94191a851a8 box17503_4_gram502_run8_eq (box17503_4_gram502_run16_eq))

def box17503_4_gram502 : Tree 11 := .close 20 0x321032a921a9927697a19381a371a2517251a94191a851a8519891847183954387a175a184a19381
private theorem box17503_4_gram502_checked : box17503_4_gram502.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram500_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram502_run (by decide +kernel)

def box17503_4_gram500 : Tree 11 := .split 58 0x5198954354a15198954354a15198954354a151986194954354a153a8519864a7954374a154a1a37151987183954387a154a1519871a4954374a154a151987453954375a154a15198954354a15198954354a153a85198954354a193814381a371903175a853a891a851a882a5718387a184a1a381 1 8 (134340177725078) box17503_4_gram501 box17503_4_gram502
private theorem box17503_4_gram500_checked : box17503_4_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram499_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram500_run box17503_4_gram500_left_eq box17503_4_gram500_right_eq box17503_4_gram501_checked box17503_4_gram502_checked

private def box17503_4_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram499_right.bind (run row17503Orientation.signs 7 0x903154a1938153a891a851a884a1))).map Grid.toRows)
private def box17503_4_gram503_run0 : Option (Grid 11) := box17503_4_gram503_run0Rows.map Grid.ofRows
private theorem box17503_4_gram503_run0_eq : (box17503_4_gram499_right.bind (run row17503Orientation.signs 7 0x903154a1938153a891a851a884a1)) = box17503_4_gram503_run0 := by decide +kernel

private theorem box17503_4_gram503_run : box17503_4_gram499_right.bind (run row17503Orientation.signs 7 0x903154a1938153a891a851a884a1) = box17503_4_gram503_run0 :=
  box17503_4_gram503_run0_eq

private def box17503_4_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram503_run0 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram503_left : Option (Grid 11) := box17503_4_gram503_leftRows.map Grid.ofRows
private theorem box17503_4_gram503_left_eq : splitChild? row17503Orientation.signs box17503_4_gram503_run0 0 0 1 8 (134340177725078) false = box17503_4_gram503_left := by decide +kernel

private def box17503_4_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram503_run0 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram503_right : Option (Grid 11) := box17503_4_gram503_rightRows.map Grid.ofRows
private theorem box17503_4_gram503_right_eq : splitChild? row17503Orientation.signs box17503_4_gram503_run0 0 0 1 8 (134340177725078) true = box17503_4_gram503_right := by decide +kernel

private def box17503_4_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram503_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a94191802130a920321032a87296a285905297a192a1a25182a0a9802180a250215051a850a89543a3814381a08190818031))).map Grid.toRows)
private def box17503_4_gram504_run0 : Option (Grid 11) := box17503_4_gram504_run0Rows.map Grid.ofRows
private theorem box17503_4_gram504_run0_eq : (box17503_4_gram503_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a94191802130a920321032a87296a285905297a192a1a25182a0a9802180a250215051a850a89543a3814381a08190818031)) = box17503_4_gram504_run0 := by decide +kernel

private def box17503_4_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram504_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a94191802130a920321032a87296a285905297a192a1a25182a0a9802180a2502150))).map Grid.toRows)
private def box17503_4_gram504_run8 : Option (Grid 11) := box17503_4_gram504_run8Rows.map Grid.ofRows
private theorem box17503_4_gram504_run8_eq : (box17503_4_gram504_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a94191802130a920321032a87296a285905297a192a1a25182a0a9802180a2502150)) = box17503_4_gram504_run8 := by decide +kernel

private def box17503_4_gram504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram504_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a94191802130a920321032a87296a2859052))).map Grid.toRows)
private def box17503_4_gram504_run16 : Option (Grid 11) := box17503_4_gram504_run16Rows.map Grid.ofRows
private theorem box17503_4_gram504_run16_eq : (box17503_4_gram504_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a94191802130a920321032a87296a2859052)) = box17503_4_gram504_run16 := by decide +kernel

private def box17503_4_gram504_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram504_run16.bind (run row17503Orientation.signs 5 0x976297a192a172a1a941))).map Grid.toRows)
private def box17503_4_gram504_run24 : Option (Grid 11) := box17503_4_gram504_run24Rows.map Grid.ofRows
private theorem box17503_4_gram504_run24_eq : (box17503_4_gram504_run16.bind (run row17503Orientation.signs 5 0x976297a192a172a1a941)) = box17503_4_gram504_run24 := by decide +kernel

private theorem box17503_4_gram504_run : box17503_4_gram503_left.bind (run row17503Orientation.signs 29 0x976297a192a172a1a94191802130a920321032a87296a285905297a192a1a25182a0a9802180a250215051a850a89543a3814381a08190818031) = box17503_4_gram504_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x976297a192a172a1a94191802130a920321032a87296a285905297a192a1a25182a0a9802180a250215051a850a89543a3814381a08190818031 box17503_4_gram504_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x976297a192a172a1a94191802130a920321032a87296a285905297a192a1a25182a0a9802180a2502150 box17503_4_gram504_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a172a1a94191802130a920321032a87296a2859052 box17503_4_gram504_run16_eq (box17503_4_gram504_run24_eq)))

def box17503_4_gram504 : Tree 11 := .close 29 0x976297a192a172a1a94191802130a920321032a87296a285905297a192a1a25182a0a9802180a250215051a850a89543a3814381a08190818031
private theorem box17503_4_gram504_checked : box17503_4_gram504.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram503_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram504_run (by decide +kernel)

private def box17503_4_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram503_right.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a491a4718387a174a192a1a251725182a0215091a850a85198a98571a4a943954375a174a154a1748193814381a081a251a941a03191a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_4_gram505_run0 : Option (Grid 11) := box17503_4_gram505_run0Rows.map Grid.ofRows
private theorem box17503_4_gram505_run0_eq : (box17503_4_gram503_right.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a491a4718387a174a192a1a251725182a0215091a850a85198a98571a4a943954375a174a154a1748193814381a081a251a941a03191a851a8718387a184a1a3818031)) = box17503_4_gram505_run0 := by decide +kernel

private def box17503_4_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram505_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a491a4718387a174a192a1a251725182a0215091a850a85198a98571a4a943954375a174a154a1748193814381a081a251a941))).map Grid.toRows)
private def box17503_4_gram505_run8 : Option (Grid 11) := box17503_4_gram505_run8Rows.map Grid.ofRows
private theorem box17503_4_gram505_run8_eq : (box17503_4_gram505_run0.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a491a4718387a174a192a1a251725182a0215091a850a85198a98571a4a943954375a174a154a1748193814381a081a251a941)) = box17503_4_gram505_run8 := by decide +kernel

private def box17503_4_gram505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram505_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a491a4718387a174a192a1a251725182a0215091a850a85198a98571a4a943954375a1))).map Grid.toRows)
private def box17503_4_gram505_run16 : Option (Grid 11) := box17503_4_gram505_run16Rows.map Grid.ofRows
private theorem box17503_4_gram505_run16_eq : (box17503_4_gram505_run8.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a491a4718387a174a192a1a251725182a0215091a850a85198a98571a4a943954375a1)) = box17503_4_gram505_run16 := by decide +kernel

private def box17503_4_gram505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram505_run16.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a491a4718387a174a192a1a251725182a02150))).map Grid.toRows)
private def box17503_4_gram505_run24 : Option (Grid 11) := box17503_4_gram505_run24Rows.map Grid.ofRows
private theorem box17503_4_gram505_run24_eq : (box17503_4_gram505_run16.bind (run row17503Orientation.signs 8 0x219821a772969276a28597a491a4718387a174a192a1a251725182a02150)) = box17503_4_gram505_run24 := by decide +kernel

private def box17503_4_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram505_run24.bind (run row17503Orientation.signs 7 0x219821a772969276a28597a491a4))).map Grid.toRows)
private def box17503_4_gram505_run32 : Option (Grid 11) := box17503_4_gram505_run32Rows.map Grid.ofRows
private theorem box17503_4_gram505_run32_eq : (box17503_4_gram505_run24.bind (run row17503Orientation.signs 7 0x219821a772969276a28597a491a4)) = box17503_4_gram505_run32 := by decide +kernel

private theorem box17503_4_gram505_run : box17503_4_gram503_right.bind (run row17503Orientation.signs 39 0x219821a772969276a28597a491a4718387a174a192a1a251725182a0215091a850a85198a98571a4a943954375a174a154a1748193814381a081a251a941a03191a851a8718387a184a1a3818031) = box17503_4_gram505_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x219821a772969276a28597a491a4718387a174a192a1a251725182a0215091a850a85198a98571a4a943954375a174a154a1748193814381a081a251a941a03191a851a8718387a184a1a3818031 box17503_4_gram505_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x219821a772969276a28597a491a4718387a174a192a1a251725182a0215091a850a85198a98571a4a943954375a174a154a1748193814381a081a251a941 box17503_4_gram505_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x219821a772969276a28597a491a4718387a174a192a1a251725182a0215091a850a85198a98571a4a943954375a1 box17503_4_gram505_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x219821a772969276a28597a491a4718387a174a192a1a251725182a02150 box17503_4_gram505_run24_eq (box17503_4_gram505_run32_eq))))

def box17503_4_gram505 : Tree 11 := .close 39 0x219821a772969276a28597a491a4718387a174a192a1a251725182a0215091a850a85198a98571a4a943954375a174a154a1748193814381a081a251a941a03191a851a8718387a184a1a3818031
private theorem box17503_4_gram505_checked : box17503_4_gram505.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram503_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram505_run (by decide +kernel)

def box17503_4_gram503 : Tree 11 := .split 7 0x903154a1938153a891a851a884a1 1 8 (134340177725078) box17503_4_gram504 box17503_4_gram505
private theorem box17503_4_gram503_checked : box17503_4_gram503.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram499_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram503_run box17503_4_gram503_left_eq box17503_4_gram503_right_eq box17503_4_gram504_checked box17503_4_gram505_checked

def box17503_4_gram499 : Tree 11 := .split 0 0x0 8 10 (-132287420100098) box17503_4_gram500 box17503_4_gram503
private theorem box17503_4_gram499_checked : box17503_4_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram498_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram499_run box17503_4_gram499_left_eq box17503_4_gram499_right_eq box17503_4_gram500_checked box17503_4_gram503_checked

private def box17503_4_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram498_right.bind (run row17503Orientation.signs 8 0x4381a371903191a451a4718387a184a1))).map Grid.toRows)
private def box17503_4_gram506_run0 : Option (Grid 11) := box17503_4_gram506_run0Rows.map Grid.ofRows
private theorem box17503_4_gram506_run0_eq : (box17503_4_gram498_right.bind (run row17503Orientation.signs 8 0x4381a371903191a451a4718387a184a1)) = box17503_4_gram506_run0 := by decide +kernel

private theorem box17503_4_gram506_run : box17503_4_gram498_right.bind (run row17503Orientation.signs 8 0x4381a371903191a451a4718387a184a1) = box17503_4_gram506_run0 :=
  box17503_4_gram506_run0_eq

private def box17503_4_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram506_run0 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram506_left : Option (Grid 11) := box17503_4_gram506_leftRows.map Grid.ofRows
private theorem box17503_4_gram506_left_eq : splitChild? row17503Orientation.signs box17503_4_gram506_run0 0 0 8 10 (-132287420100098) false = box17503_4_gram506_left := by decide +kernel

private def box17503_4_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram506_run0 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram506_right : Option (Grid 11) := box17503_4_gram506_rightRows.map Grid.ofRows
private theorem box17503_4_gram506_right_eq : splitChild? row17503Orientation.signs box17503_4_gram506_run0 0 0 8 10 (-132287420100098) true = box17503_4_gram506_right := by decide +kernel

private def box17503_4_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram506_left.bind (run row17503Orientation.signs 8 0x321032a992762176615265717251619475a1519864a795a397a174a19381a371a94153a891a851a8a2857483718387a1))).map Grid.toRows)
private def box17503_4_gram507_run0 : Option (Grid 11) := box17503_4_gram507_run0Rows.map Grid.ofRows
private theorem box17503_4_gram507_run0_eq : (box17503_4_gram506_left.bind (run row17503Orientation.signs 8 0x321032a992762176615265717251619475a1519864a795a397a174a19381a371a94153a891a851a8a2857483718387a1)) = box17503_4_gram507_run0 := by decide +kernel

private def box17503_4_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram507_run0.bind (run row17503Orientation.signs 8 0x321032a992762176615265717251619475a1519864a795a397a174a19381a371))).map Grid.toRows)
private def box17503_4_gram507_run8 : Option (Grid 11) := box17503_4_gram507_run8Rows.map Grid.ofRows
private theorem box17503_4_gram507_run8_eq : (box17503_4_gram507_run0.bind (run row17503Orientation.signs 8 0x321032a992762176615265717251619475a1519864a795a397a174a19381a371)) = box17503_4_gram507_run8 := by decide +kernel

private def box17503_4_gram507_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram507_run8.bind (run row17503Orientation.signs 8 0x321032a9927621766152657172516194))).map Grid.toRows)
private def box17503_4_gram507_run16 : Option (Grid 11) := box17503_4_gram507_run16Rows.map Grid.ofRows
private theorem box17503_4_gram507_run16_eq : (box17503_4_gram507_run8.bind (run row17503Orientation.signs 8 0x321032a9927621766152657172516194)) = box17503_4_gram507_run16 := by decide +kernel

private theorem box17503_4_gram507_run : box17503_4_gram506_left.bind (run row17503Orientation.signs 24 0x321032a992762176615265717251619475a1519864a795a397a174a19381a371a94153a891a851a8a2857483718387a1) = box17503_4_gram507_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032a992762176615265717251619475a1519864a795a397a174a19381a371a94153a891a851a8a2857483718387a1 box17503_4_gram507_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a992762176615265717251619475a1519864a795a397a174a19381a371 box17503_4_gram507_run8_eq (box17503_4_gram507_run16_eq))

def box17503_4_gram507 : Tree 11 := .close 24 0x321032a992762176615265717251619475a1519864a795a397a174a19381a371a94153a891a851a8a2857483718387a1
private theorem box17503_4_gram507_checked : box17503_4_gram507.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram506_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram507_run (by decide +kernel)

private def box17503_4_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram506_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954354a15198954354a1938175a853a891a851a8))).map Grid.toRows)
private def box17503_4_gram508_run0 : Option (Grid 11) := box17503_4_gram508_run0Rows.map Grid.ofRows
private theorem box17503_4_gram508_run0_eq : (box17503_4_gram506_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954354a15198954354a1938175a853a891a851a8)) = box17503_4_gram508_run0 := by decide +kernel

private def box17503_4_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram508_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954354a1))).map Grid.toRows)
private def box17503_4_gram508_run8 : Option (Grid 11) := box17503_4_gram508_run8Rows.map Grid.ofRows
private theorem box17503_4_gram508_run8_eq : (box17503_4_gram508_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954354a1)) = box17503_4_gram508_run8 := by decide +kernel

private def box17503_4_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram508_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543))).map Grid.toRows)
private def box17503_4_gram508_run16 : Option (Grid 11) := box17503_4_gram508_run16Rows.map Grid.ofRows
private theorem box17503_4_gram508_run16_eq : (box17503_4_gram508_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543)) = box17503_4_gram508_run16 := by decide +kernel

private def box17503_4_gram508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram508_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a1))).map Grid.toRows)
private def box17503_4_gram508_run24 : Option (Grid 11) := box17503_4_gram508_run24Rows.map Grid.ofRows
private theorem box17503_4_gram508_run24_eq : (box17503_4_gram508_run16.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a1)) = box17503_4_gram508_run24 := by decide +kernel

private def box17503_4_gram508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram508_run24.bind (run row17503Orientation.signs 4 0x5198954354a15198))).map Grid.toRows)
private def box17503_4_gram508_run32 : Option (Grid 11) := box17503_4_gram508_run32Rows.map Grid.ofRows
private theorem box17503_4_gram508_run32_eq : (box17503_4_gram508_run24.bind (run row17503Orientation.signs 4 0x5198954354a15198)) = box17503_4_gram508_run32 := by decide +kernel

private theorem box17503_4_gram508_run : box17503_4_gram506_right.bind (run row17503Orientation.signs 36 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954354a15198954354a1938175a853a891a851a8) = box17503_4_gram508_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954354a15198954354a1938175a853a891a851a8 box17503_4_gram508_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954354a1 box17503_4_gram508_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a151989543 box17503_4_gram508_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x5198954354a15198954354a15198954354a15198954354a1 box17503_4_gram508_run24_eq (box17503_4_gram508_run32_eq))))

private def box17503_4_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram508_run32 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram508_left : Option (Grid 11) := box17503_4_gram508_leftRows.map Grid.ofRows
private theorem box17503_4_gram508_left_eq : splitChild? row17503Orientation.signs box17503_4_gram508_run32 0 0 1 8 (134340177725078) false = box17503_4_gram508_left := by decide +kernel

private def box17503_4_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram508_run32 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram508_right : Option (Grid 11) := box17503_4_gram508_rightRows.map Grid.ofRows
private theorem box17503_4_gram508_right_eq : splitChild? row17503Orientation.signs box17503_4_gram508_run32 0 0 1 8 (134340177725078) true = box17503_4_gram508_right := by decide +kernel

private def box17503_4_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram508_left.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a1a98193819081a25182a02180215091a450434381a0814081a251a03153a891a851a85198a985954384a1a381938143818031))).map Grid.toRows)
private def box17503_4_gram509_run0 : Option (Grid 11) := box17503_4_gram509_run0Rows.map Grid.ofRows
private theorem box17503_4_gram509_run0_eq : (box17503_4_gram508_left.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a1a98193819081a25182a02180215091a450434381a0814081a251a03153a891a851a85198a985954384a1a381938143818031)) = box17503_4_gram509_run0 := by decide +kernel

private def box17503_4_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram509_run0.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a1a98193819081a25182a02180215091a450434381a0814081a251a03153a891a851a8))).map Grid.toRows)
private def box17503_4_gram509_run8 : Option (Grid 11) := box17503_4_gram509_run8Rows.map Grid.ofRows
private theorem box17503_4_gram509_run8_eq : (box17503_4_gram509_run0.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a1a98193819081a25182a02180215091a450434381a0814081a251a03153a891a851a8)) = box17503_4_gram509_run8 := by decide +kernel

private def box17503_4_gram509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram509_run8.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a1a98193819081a25182a02180215091a45043))).map Grid.toRows)
private def box17503_4_gram509_run16 : Option (Grid 11) := box17503_4_gram509_run16Rows.map Grid.ofRows
private theorem box17503_4_gram509_run16_eq : (box17503_4_gram509_run8.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a1a98193819081a25182a02180215091a45043)) = box17503_4_gram509_run16 := by decide +kernel

private def box17503_4_gram509_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram509_run16.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a1a981))).map Grid.toRows)
private def box17503_4_gram509_run24 : Option (Grid 11) := box17503_4_gram509_run24Rows.map Grid.ofRows
private theorem box17503_4_gram509_run24_eq : (box17503_4_gram509_run16.bind (run row17503Orientation.signs 8 0x80644093869260929052605292a1a981)) = box17503_4_gram509_run24 := by decide +kernel

private theorem box17503_4_gram509_run : box17503_4_gram508_left.bind (run row17503Orientation.signs 32 0x80644093869260929052605292a1a98193819081a25182a02180215091a450434381a0814081a251a03153a891a851a85198a985954384a1a381938143818031) = box17503_4_gram509_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x80644093869260929052605292a1a98193819081a25182a02180215091a450434381a0814081a251a03153a891a851a85198a985954384a1a381938143818031 box17503_4_gram509_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x80644093869260929052605292a1a98193819081a25182a02180215091a450434381a0814081a251a03153a891a851a8 box17503_4_gram509_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x80644093869260929052605292a1a98193819081a25182a02180215091a45043 box17503_4_gram509_run16_eq (box17503_4_gram509_run24_eq)))

def box17503_4_gram509 : Tree 11 := .close 32 0x80644093869260929052605292a1a98193819081a25182a02180215091a450434381a0814081a251a03153a891a851a85198a985954384a1a381938143818031
private theorem box17503_4_gram509_checked : box17503_4_gram509.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram508_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram509_run (by decide +kernel)

private def box17503_4_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram508_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a371a2517251a94191a851a85198a9857183954387a175a193814381))).map Grid.toRows)
private def box17503_4_gram510_run0 : Option (Grid 11) := box17503_4_gram510_run0Rows.map Grid.ofRows
private theorem box17503_4_gram510_run0_eq : (box17503_4_gram508_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a371a2517251a94191a851a85198a9857183954387a175a193814381)) = box17503_4_gram510_run0 := by decide +kernel

private def box17503_4_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram510_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a371a2517251a94191a851a8))).map Grid.toRows)
private def box17503_4_gram510_run8 : Option (Grid 11) := box17503_4_gram510_run8Rows.map Grid.ofRows
private theorem box17503_4_gram510_run8_eq : (box17503_4_gram510_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a371a2517251a94191a851a8)) = box17503_4_gram510_run8 := by decide +kernel

private def box17503_4_gram510_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram510_run8.bind (run row17503Orientation.signs 6 0x321032a921a9927697a491a4))).map Grid.toRows)
private def box17503_4_gram510_run16 : Option (Grid 11) := box17503_4_gram510_run16Rows.map Grid.ofRows
private theorem box17503_4_gram510_run16_eq : (box17503_4_gram510_run8.bind (run row17503Orientation.signs 6 0x321032a921a9927697a491a4)) = box17503_4_gram510_run16 := by decide +kernel

private theorem box17503_4_gram510_run : box17503_4_gram508_right.bind (run row17503Orientation.signs 22 0x321032a921a9927697a491a474a19381a371a2517251a94191a851a85198a9857183954387a175a193814381) = box17503_4_gram510_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a9927697a491a474a19381a371a2517251a94191a851a85198a9857183954387a175a193814381 box17503_4_gram510_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a9927697a491a474a19381a371a2517251a94191a851a8 box17503_4_gram510_run8_eq (box17503_4_gram510_run16_eq))

def box17503_4_gram510 : Tree 11 := .close 22 0x321032a921a9927697a491a474a19381a371a2517251a94191a851a85198a9857183954387a175a193814381
private theorem box17503_4_gram510_checked : box17503_4_gram510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram508_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram510_run (by decide +kernel)

def box17503_4_gram508 : Tree 11 := .split 36 0x5198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954354a15198954354a1938175a853a891a851a8 1 8 (134340177725078) box17503_4_gram509 box17503_4_gram510
private theorem box17503_4_gram508_checked : box17503_4_gram508.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram506_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram508_run box17503_4_gram508_left_eq box17503_4_gram508_right_eq box17503_4_gram509_checked box17503_4_gram510_checked

def box17503_4_gram506 : Tree 11 := .split 8 0x4381a371903191a451a4718387a184a1 8 10 (-132287420100098) box17503_4_gram507 box17503_4_gram508
private theorem box17503_4_gram506_checked : box17503_4_gram506.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram498_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram506_run box17503_4_gram506_left_eq box17503_4_gram506_right_eq box17503_4_gram507_checked box17503_4_gram508_checked

def box17503_4_gram498 : Tree 11 := .split 1 0x9381 1 10 (132287420100097) box17503_4_gram499 box17503_4_gram506
private theorem box17503_4_gram498_checked : box17503_4_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram490_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram498_run box17503_4_gram498_left_eq box17503_4_gram498_right_eq box17503_4_gram499_checked box17503_4_gram506_checked

def box17503_4_gram490 : Tree 11 := .split 2 0x91a451a4 1 8 (121934801418028) box17503_4_gram491 box17503_4_gram498
theorem box17503_4_gram490_checked : box17503_4_gram490.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram470_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram490_run box17503_4_gram490_left_eq box17503_4_gram490_right_eq box17503_4_gram491_checked box17503_4_gram498_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
