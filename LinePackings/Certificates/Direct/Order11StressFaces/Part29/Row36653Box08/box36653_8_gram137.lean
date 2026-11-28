module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box08.Bounds

/-! # Gram checks for row 36653 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_8_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram136_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram137_run0 : Option (Grid 11) := box36653_8_gram137_run0Rows.map Grid.ofRows
private theorem box36653_8_gram137_run0_eq : (box36653_8_gram136_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram137_run0 := by decide +kernel

private theorem box36653_8_gram137_run : box36653_8_gram136_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram137_run0 :=
  box36653_8_gram137_run0_eq

private def box36653_8_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram137_run0 0 0 0 8 (46612339976207) false).map Grid.toRows)
private def box36653_8_gram137_left : Option (Grid 11) := box36653_8_gram137_leftRows.map Grid.ofRows
private theorem box36653_8_gram137_left_eq : splitChild? row36653Orientation.signs box36653_8_gram137_run0 0 0 0 8 (46612339976207) false = box36653_8_gram137_left := by decide +kernel

private def box36653_8_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram137_run0 0 0 0 8 (46612339976207) true).map Grid.toRows)
private def box36653_8_gram137_right : Option (Grid 11) := box36653_8_gram137_rightRows.map Grid.ofRows
private theorem box36653_8_gram137_right_eq : splitChild? row36653Orientation.signs box36653_8_gram137_run0 0 0 0 8 (46612339976207) true = box36653_8_gram137_right := by decide +kernel

private def box36653_8_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram137_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_8_gram138_run0 : Option (Grid 11) := box36653_8_gram138_run0Rows.map Grid.ofRows
private theorem box36653_8_gram138_run0_eq : (box36653_8_gram137_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_8_gram138_run0 := by decide +kernel

private theorem box36653_8_gram138_run : box36653_8_gram137_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_8_gram138_run0 :=
  box36653_8_gram138_run0_eq

private def box36653_8_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram138_run0 0 0 5 8 (-147595126341609) false).map Grid.toRows)
private def box36653_8_gram138_left : Option (Grid 11) := box36653_8_gram138_leftRows.map Grid.ofRows
private theorem box36653_8_gram138_left_eq : splitChild? row36653Orientation.signs box36653_8_gram138_run0 0 0 5 8 (-147595126341609) false = box36653_8_gram138_left := by decide +kernel

private def box36653_8_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram138_run0 0 0 5 8 (-147595126341609) true).map Grid.toRows)
private def box36653_8_gram138_right : Option (Grid 11) := box36653_8_gram138_rightRows.map Grid.ofRows
private theorem box36653_8_gram138_right_eq : splitChild? row36653Orientation.signs box36653_8_gram138_run0 0 0 5 8 (-147595126341609) true = box36653_8_gram138_right := by decide +kernel

private def box36653_8_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram138_left.bind (run row36653Orientation.signs 8 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0a680541050a842a64086a054a06364a2a051a680a120a254a05242a6a254a1545410421042a64286408664a0a063a360a680a052a685a2856052821065a881a5))).map Grid.toRows)
private def box36653_8_gram139_run0 : Option (Grid 11) := box36653_8_gram139_run0Rows.map Grid.ofRows
private theorem box36653_8_gram139_run0_eq : (box36653_8_gram138_left.bind (run row36653Orientation.signs 8 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0a680541050a842a64086a054a06364a2a051a680a120a254a05242a6a254a1545410421042a64286408664a0a063a360a680a052a685a2856052821065a881a5)) = box36653_8_gram139_run0 := by decide +kernel

private def box36653_8_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram139_run0.bind (run row36653Orientation.signs 8 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0a680541050a842a64086a054a06364a2a051a680a120a254a05242a6a254a1545410421042a64286408664a0a063a360))).map Grid.toRows)
private def box36653_8_gram139_run8 : Option (Grid 11) := box36653_8_gram139_run8Rows.map Grid.ofRows
private theorem box36653_8_gram139_run8_eq : (box36653_8_gram139_run0.bind (run row36653Orientation.signs 8 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0a680541050a842a64086a054a06364a2a051a680a120a254a05242a6a254a1545410421042a64286408664a0a063a360)) = box36653_8_gram139_run8 := by decide +kernel

private def box36653_8_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram139_run8.bind (run row36653Orientation.signs 8 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0a680541050a842a64086a054a06364a2a051a680a120a254a05242a6a254a154))).map Grid.toRows)
private def box36653_8_gram139_run16 : Option (Grid 11) := box36653_8_gram139_run16Rows.map Grid.ofRows
private theorem box36653_8_gram139_run16_eq : (box36653_8_gram139_run8.bind (run row36653Orientation.signs 8 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0a680541050a842a64086a054a06364a2a051a680a120a254a05242a6a254a154)) = box36653_8_gram139_run16 := by decide +kernel

private def box36653_8_gram139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram139_run16.bind (run row36653Orientation.signs 8 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0a680541050a842a64086a054a06364a2))).map Grid.toRows)
private def box36653_8_gram139_run24 : Option (Grid 11) := box36653_8_gram139_run24Rows.map Grid.ofRows
private theorem box36653_8_gram139_run24_eq : (box36653_8_gram139_run16.bind (run row36653Orientation.signs 8 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0a680541050a842a64086a054a06364a2)) = box36653_8_gram139_run24 := by decide +kernel

private def box36653_8_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram139_run24.bind (run row36653Orientation.signs 8 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0))).map Grid.toRows)
private def box36653_8_gram139_run32 : Option (Grid 11) := box36653_8_gram139_run32Rows.map Grid.ofRows
private theorem box36653_8_gram139_run32_eq : (box36653_8_gram139_run24.bind (run row36653Orientation.signs 8 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0)) = box36653_8_gram139_run32 := by decide +kernel

private def box36653_8_gram139_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram139_run32.bind (run row36653Orientation.signs 6 0x5420541050a842a640a680a5))).map Grid.toRows)
private def box36653_8_gram139_run40 : Option (Grid 11) := box36653_8_gram139_run40Rows.map Grid.ofRows
private theorem box36653_8_gram139_run40_eq : (box36653_8_gram139_run32.bind (run row36653Orientation.signs 6 0x5420541050a842a640a680a5)) = box36653_8_gram139_run40 := by decide +kernel

private theorem box36653_8_gram139_run : box36653_8_gram138_left.bind (run row36653Orientation.signs 46 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0a680541050a842a64086a054a06364a2a051a680a120a254a05242a6a254a1545410421042a64286408664a0a063a360a680a052a685a2856052821065a881a5) = box36653_8_gram139_run40 :=
  run_from_eq row36653Orientation.signs 8 38 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0a680541050a842a64086a054a06364a2a051a680a120a254a05242a6a254a1545410421042a64286408664a0a063a360a680a052a685a2856052821065a881a5 box36653_8_gram139_run0_eq (run_from_eq row36653Orientation.signs 8 30 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0a680541050a842a64086a054a06364a2a051a680a120a254a05242a6a254a1545410421042a64286408664a0a063a360 box36653_8_gram139_run8_eq (run_from_eq row36653Orientation.signs 8 22 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0a680541050a842a64086a054a06364a2a051a680a120a254a05242a6a254a154 box36653_8_gram139_run16_eq (run_from_eq row36653Orientation.signs 8 14 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0a680541050a842a64086a054a06364a2 box36653_8_gram139_run24_eq (run_from_eq row36653Orientation.signs 8 6 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0 box36653_8_gram139_run32_eq (box36653_8_gram139_run40_eq)))))

def box36653_8_gram139 : Tree 11 := .close 46 0x5420541050a842a640a680a5a254a054a0636052405185a065a064a0a680541050a842a64086a054a06364a2a051a680a120a254a05242a6a254a1545410421042a64286408664a0a063a360a680a052a685a2856052821065a881a5
private theorem box36653_8_gram139_checked : box36653_8_gram139.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram138_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram139_run (by decide +kernel)

private def box36653_8_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram138_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_8_gram140_run0 : Option (Grid 11) := box36653_8_gram140_run0Rows.map Grid.ofRows
private theorem box36653_8_gram140_run0_eq : (box36653_8_gram138_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_8_gram140_run0 := by decide +kernel

private theorem box36653_8_gram140_run : box36653_8_gram138_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_8_gram140_run0 :=
  box36653_8_gram140_run0_eq

private def box36653_8_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram140_run0 0 0 0 5 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram140_left : Option (Grid 11) := box36653_8_gram140_leftRows.map Grid.ofRows
private theorem box36653_8_gram140_left_eq : splitChild? row36653Orientation.signs box36653_8_gram140_run0 0 0 0 5 (122349429750258) false = box36653_8_gram140_left := by decide +kernel

private def box36653_8_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram140_run0 0 0 0 5 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram140_right : Option (Grid 11) := box36653_8_gram140_rightRows.map Grid.ofRows
private theorem box36653_8_gram140_right_eq : splitChild? row36653Orientation.signs box36653_8_gram140_run0 0 0 0 5 (122349429750258) true = box36653_8_gram140_right := by decide +kernel

private def box36653_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram140_left.bind (run row36653Orientation.signs 8 0x608565826032825082103210a052318081502150))).map Grid.toRows)
private def box36653_8_gram141_run0 : Option (Grid 11) := box36653_8_gram141_run0Rows.map Grid.ofRows
private theorem box36653_8_gram141_run0_eq : (box36653_8_gram140_left.bind (run row36653Orientation.signs 8 0x608565826032825082103210a052318081502150)) = box36653_8_gram141_run0 := by decide +kernel

private def box36653_8_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram141_run0.bind (run row36653Orientation.signs 2 0x60856582))).map Grid.toRows)
private def box36653_8_gram141_run8 : Option (Grid 11) := box36653_8_gram141_run8Rows.map Grid.ofRows
private theorem box36653_8_gram141_run8_eq : (box36653_8_gram141_run0.bind (run row36653Orientation.signs 2 0x60856582)) = box36653_8_gram141_run8 := by decide +kernel

private theorem box36653_8_gram141_run : box36653_8_gram140_left.bind (run row36653Orientation.signs 10 0x608565826032825082103210a052318081502150) = box36653_8_gram141_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x608565826032825082103210a052318081502150 box36653_8_gram141_run0_eq (box36653_8_gram141_run8_eq)

private def box36653_8_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram141_run8 0 0 0 8 (21366643384856) false).map Grid.toRows)
private def box36653_8_gram141_left : Option (Grid 11) := box36653_8_gram141_leftRows.map Grid.ofRows
private theorem box36653_8_gram141_left_eq : splitChild? row36653Orientation.signs box36653_8_gram141_run8 0 0 0 8 (21366643384856) false = box36653_8_gram141_left := by decide +kernel

private def box36653_8_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram141_run8 0 0 0 8 (21366643384856) true).map Grid.toRows)
private def box36653_8_gram141_right : Option (Grid 11) := box36653_8_gram141_rightRows.map Grid.ofRows
private theorem box36653_8_gram141_right_eq : splitChild? row36653Orientation.signs box36653_8_gram141_run8 0 0 0 8 (21366643384856) true = box36653_8_gram141_right := by decide +kernel

private def box36653_8_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram141_left.bind (run row36653Orientation.signs 8 0x2140423021304310321042864086316561a460846532603264a1405154a653a6a1656184653264a0a68061205310321053a8a386a685a085a08360834081658031808150))).map Grid.toRows)
private def box36653_8_gram142_run0 : Option (Grid 11) := box36653_8_gram142_run0Rows.map Grid.ofRows
private theorem box36653_8_gram142_run0_eq : (box36653_8_gram141_left.bind (run row36653Orientation.signs 8 0x2140423021304310321042864086316561a460846532603264a1405154a653a6a1656184653264a0a68061205310321053a8a386a685a085a08360834081658031808150)) = box36653_8_gram142_run0 := by decide +kernel

private def box36653_8_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram142_run0.bind (run row36653Orientation.signs 8 0x2140423021304310321042864086316561a460846532603264a1405154a653a6a1656184653264a0a68061205310321053a8a386))).map Grid.toRows)
private def box36653_8_gram142_run8 : Option (Grid 11) := box36653_8_gram142_run8Rows.map Grid.ofRows
private theorem box36653_8_gram142_run8_eq : (box36653_8_gram142_run0.bind (run row36653Orientation.signs 8 0x2140423021304310321042864086316561a460846532603264a1405154a653a6a1656184653264a0a68061205310321053a8a386)) = box36653_8_gram142_run8 := by decide +kernel

private def box36653_8_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram142_run8.bind (run row36653Orientation.signs 8 0x2140423021304310321042864086316561a460846532603264a1405154a653a6a1656184))).map Grid.toRows)
private def box36653_8_gram142_run16 : Option (Grid 11) := box36653_8_gram142_run16Rows.map Grid.ofRows
private theorem box36653_8_gram142_run16_eq : (box36653_8_gram142_run8.bind (run row36653Orientation.signs 8 0x2140423021304310321042864086316561a460846532603264a1405154a653a6a1656184)) = box36653_8_gram142_run16 := by decide +kernel

private def box36653_8_gram142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram142_run16.bind (run row36653Orientation.signs 8 0x2140423021304310321042864086316561a46084))).map Grid.toRows)
private def box36653_8_gram142_run24 : Option (Grid 11) := box36653_8_gram142_run24Rows.map Grid.ofRows
private theorem box36653_8_gram142_run24_eq : (box36653_8_gram142_run16.bind (run row36653Orientation.signs 8 0x2140423021304310321042864086316561a46084)) = box36653_8_gram142_run24 := by decide +kernel

private def box36653_8_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram142_run24.bind (run row36653Orientation.signs 2 0x21404230))).map Grid.toRows)
private def box36653_8_gram142_run32 : Option (Grid 11) := box36653_8_gram142_run32Rows.map Grid.ofRows
private theorem box36653_8_gram142_run32_eq : (box36653_8_gram142_run24.bind (run row36653Orientation.signs 2 0x21404230)) = box36653_8_gram142_run32 := by decide +kernel

private theorem box36653_8_gram142_run : box36653_8_gram141_left.bind (run row36653Orientation.signs 34 0x2140423021304310321042864086316561a460846532603264a1405154a653a6a1656184653264a0a68061205310321053a8a386a685a085a08360834081658031808150) = box36653_8_gram142_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x2140423021304310321042864086316561a460846532603264a1405154a653a6a1656184653264a0a68061205310321053a8a386a685a085a08360834081658031808150 box36653_8_gram142_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x2140423021304310321042864086316561a460846532603264a1405154a653a6a1656184653264a0a68061205310321053a8a386 box36653_8_gram142_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x2140423021304310321042864086316561a460846532603264a1405154a653a6a1656184 box36653_8_gram142_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x2140423021304310321042864086316561a46084 box36653_8_gram142_run24_eq (box36653_8_gram142_run32_eq))))

def box36653_8_gram142 : Tree 11 := .close 34 0x2140423021304310321042864086316561a460846532603264a1405154a653a6a1656184653264a0a68061205310321053a8a386a685a085a08360834081658031808150
private theorem box36653_8_gram142_checked : box36653_8_gram142.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram141_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram142_run (by decide +kernel)

private def box36653_8_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram141_right.bind (run row36653Orientation.signs 4 0x5310a08331808150))).map Grid.toRows)
private def box36653_8_gram143_run0 : Option (Grid 11) := box36653_8_gram143_run0Rows.map Grid.ofRows
private theorem box36653_8_gram143_run0_eq : (box36653_8_gram141_right.bind (run row36653Orientation.signs 4 0x5310a08331808150)) = box36653_8_gram143_run0 := by decide +kernel

private theorem box36653_8_gram143_run : box36653_8_gram141_right.bind (run row36653Orientation.signs 4 0x5310a08331808150) = box36653_8_gram143_run0 :=
  box36653_8_gram143_run0_eq

private def box36653_8_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram143_run0 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram143_left : Option (Grid 11) := box36653_8_gram143_leftRows.map Grid.ofRows
private theorem box36653_8_gram143_left_eq : splitChild? row36653Orientation.signs box36653_8_gram143_run0 0 0 5 8 (-122349429750259) false = box36653_8_gram143_left := by decide +kernel

private def box36653_8_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram143_run0 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram143_right : Option (Grid 11) := box36653_8_gram143_rightRows.map Grid.ofRows
private theorem box36653_8_gram143_right_eq : splitChild? row36653Orientation.signs box36653_8_gram143_run0 0 0 5 8 (-122349429750259) true = box36653_8_gram143_right := by decide +kernel

private def box36653_8_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram143_left.bind (run row36653Orientation.signs 8 0x31a0a380a1803180815050a880a5a085))).map Grid.toRows)
private def box36653_8_gram144_run0 : Option (Grid 11) := box36653_8_gram144_run0Rows.map Grid.ofRows
private theorem box36653_8_gram144_run0_eq : (box36653_8_gram143_left.bind (run row36653Orientation.signs 8 0x31a0a380a1803180815050a880a5a085)) = box36653_8_gram144_run0 := by decide +kernel

private theorem box36653_8_gram144_run : box36653_8_gram143_left.bind (run row36653Orientation.signs 8 0x31a0a380a1803180815050a880a5a085) = box36653_8_gram144_run0 :=
  box36653_8_gram144_run0_eq

def box36653_8_gram144 : Tree 11 := .close 8 0x31a0a380a1803180815050a880a5a085
private theorem box36653_8_gram144_checked : box36653_8_gram144.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram143_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram144_run (by decide +kernel)

private def box36653_8_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram143_right.bind (run row36653Orientation.signs 8 0xa263a653a2536532325053a8a386a685a285658253808250))).map Grid.toRows)
private def box36653_8_gram145_run0 : Option (Grid 11) := box36653_8_gram145_run0Rows.map Grid.ofRows
private theorem box36653_8_gram145_run0_eq : (box36653_8_gram143_right.bind (run row36653Orientation.signs 8 0xa263a653a2536532325053a8a386a685a285658253808250)) = box36653_8_gram145_run0 := by decide +kernel

private def box36653_8_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram145_run0.bind (run row36653Orientation.signs 4 0xa263a653a2536532))).map Grid.toRows)
private def box36653_8_gram145_run8 : Option (Grid 11) := box36653_8_gram145_run8Rows.map Grid.ofRows
private theorem box36653_8_gram145_run8_eq : (box36653_8_gram145_run0.bind (run row36653Orientation.signs 4 0xa263a653a2536532)) = box36653_8_gram145_run8 := by decide +kernel

private theorem box36653_8_gram145_run : box36653_8_gram143_right.bind (run row36653Orientation.signs 12 0xa263a653a2536532325053a8a386a685a285658253808250) = box36653_8_gram145_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa263a653a2536532325053a8a386a685a285658253808250 box36653_8_gram145_run0_eq (box36653_8_gram145_run8_eq)

def box36653_8_gram145 : Tree 11 := .close 12 0xa263a653a2536532325053a8a386a685a285658253808250
private theorem box36653_8_gram145_checked : box36653_8_gram145.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram143_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram145_run (by decide +kernel)

def box36653_8_gram143 : Tree 11 := .split 4 0x5310a08331808150 5 8 (-122349429750259) box36653_8_gram144 box36653_8_gram145
private theorem box36653_8_gram143_checked : box36653_8_gram143.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram141_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram143_run box36653_8_gram143_left_eq box36653_8_gram143_right_eq box36653_8_gram144_checked box36653_8_gram145_checked

def box36653_8_gram141 : Tree 11 := .split 10 0x608565826032825082103210a052318081502150 0 8 (21366643384856) box36653_8_gram142 box36653_8_gram143
private theorem box36653_8_gram141_checked : box36653_8_gram141.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram140_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram141_run box36653_8_gram141_left_eq box36653_8_gram141_right_eq box36653_8_gram142_checked box36653_8_gram143_checked

private def box36653_8_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram140_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram146_run0 : Option (Grid 11) := box36653_8_gram146_run0Rows.map Grid.ofRows
private theorem box36653_8_gram146_run0_eq : (box36653_8_gram140_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram146_run0 := by decide +kernel

private theorem box36653_8_gram146_run : box36653_8_gram140_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram146_run0 :=
  box36653_8_gram146_run0_eq

private def box36653_8_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram146_run0 0 0 0 8 (21366643384856) false).map Grid.toRows)
private def box36653_8_gram146_left : Option (Grid 11) := box36653_8_gram146_leftRows.map Grid.ofRows
private theorem box36653_8_gram146_left_eq : splitChild? row36653Orientation.signs box36653_8_gram146_run0 0 0 0 8 (21366643384856) false = box36653_8_gram146_left := by decide +kernel

private def box36653_8_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram146_run0 0 0 0 8 (21366643384856) true).map Grid.toRows)
private def box36653_8_gram146_right : Option (Grid 11) := box36653_8_gram146_rightRows.map Grid.ofRows
private theorem box36653_8_gram146_right_eq : splitChild? row36653Orientation.signs box36653_8_gram146_run0 0 0 0 8 (21366643384856) true = box36653_8_gram146_right := by decide +kernel

private def box36653_8_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram146_left.bind (run row36653Orientation.signs 8 0x40866084603264a14051321054a6a1656184653264a0a680a180315053a8a085a365a052653261326032612053103210a286a685a0836083658240815380318082508150))).map Grid.toRows)
private def box36653_8_gram147_run0 : Option (Grid 11) := box36653_8_gram147_run0Rows.map Grid.ofRows
private theorem box36653_8_gram147_run0_eq : (box36653_8_gram146_left.bind (run row36653Orientation.signs 8 0x40866084603264a14051321054a6a1656184653264a0a680a180315053a8a085a365a052653261326032612053103210a286a685a0836083658240815380318082508150)) = box36653_8_gram147_run0 := by decide +kernel

private def box36653_8_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram147_run0.bind (run row36653Orientation.signs 8 0x40866084603264a14051321054a6a1656184653264a0a680a180315053a8a085a365a052653261326032612053103210a286a685))).map Grid.toRows)
private def box36653_8_gram147_run8 : Option (Grid 11) := box36653_8_gram147_run8Rows.map Grid.ofRows
private theorem box36653_8_gram147_run8_eq : (box36653_8_gram147_run0.bind (run row36653Orientation.signs 8 0x40866084603264a14051321054a6a1656184653264a0a680a180315053a8a085a365a052653261326032612053103210a286a685)) = box36653_8_gram147_run8 := by decide +kernel

private def box36653_8_gram147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram147_run8.bind (run row36653Orientation.signs 8 0x40866084603264a14051321054a6a1656184653264a0a680a180315053a8a085a365a052))).map Grid.toRows)
private def box36653_8_gram147_run16 : Option (Grid 11) := box36653_8_gram147_run16Rows.map Grid.ofRows
private theorem box36653_8_gram147_run16_eq : (box36653_8_gram147_run8.bind (run row36653Orientation.signs 8 0x40866084603264a14051321054a6a1656184653264a0a680a180315053a8a085a365a052)) = box36653_8_gram147_run16 := by decide +kernel

private def box36653_8_gram147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram147_run16.bind (run row36653Orientation.signs 8 0x40866084603264a14051321054a6a16561846532))).map Grid.toRows)
private def box36653_8_gram147_run24 : Option (Grid 11) := box36653_8_gram147_run24Rows.map Grid.ofRows
private theorem box36653_8_gram147_run24_eq : (box36653_8_gram147_run16.bind (run row36653Orientation.signs 8 0x40866084603264a14051321054a6a16561846532)) = box36653_8_gram147_run24 := by decide +kernel

private def box36653_8_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram147_run24.bind (run row36653Orientation.signs 2 0x40866084))).map Grid.toRows)
private def box36653_8_gram147_run32 : Option (Grid 11) := box36653_8_gram147_run32Rows.map Grid.ofRows
private theorem box36653_8_gram147_run32_eq : (box36653_8_gram147_run24.bind (run row36653Orientation.signs 2 0x40866084)) = box36653_8_gram147_run32 := by decide +kernel

private theorem box36653_8_gram147_run : box36653_8_gram146_left.bind (run row36653Orientation.signs 34 0x40866084603264a14051321054a6a1656184653264a0a680a180315053a8a085a365a052653261326032612053103210a286a685a0836083658240815380318082508150) = box36653_8_gram147_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x40866084603264a14051321054a6a1656184653264a0a680a180315053a8a085a365a052653261326032612053103210a286a685a0836083658240815380318082508150 box36653_8_gram147_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x40866084603264a14051321054a6a1656184653264a0a680a180315053a8a085a365a052653261326032612053103210a286a685 box36653_8_gram147_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x40866084603264a14051321054a6a1656184653264a0a680a180315053a8a085a365a052 box36653_8_gram147_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x40866084603264a14051321054a6a16561846532 box36653_8_gram147_run24_eq (box36653_8_gram147_run32_eq))))

def box36653_8_gram147 : Tree 11 := .close 34 0x40866084603264a14051321054a6a1656184653264a0a680a180315053a8a085a365a052653261326032612053103210a286a685a0836083658240815380318082508150
private theorem box36653_8_gram147_checked : box36653_8_gram147.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram146_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram147_run (by decide +kernel)

private def box36653_8_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram146_right.bind (run row36653Orientation.signs 3 0x321031808150))).map Grid.toRows)
private def box36653_8_gram148_run0 : Option (Grid 11) := box36653_8_gram148_run0Rows.map Grid.ofRows
private theorem box36653_8_gram148_run0_eq : (box36653_8_gram146_right.bind (run row36653Orientation.signs 3 0x321031808150)) = box36653_8_gram148_run0 := by decide +kernel

private theorem box36653_8_gram148_run : box36653_8_gram146_right.bind (run row36653Orientation.signs 3 0x321031808150) = box36653_8_gram148_run0 :=
  box36653_8_gram148_run0_eq

private def box36653_8_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram148_run0 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram148_left : Option (Grid 11) := box36653_8_gram148_leftRows.map Grid.ofRows
private theorem box36653_8_gram148_left_eq : splitChild? row36653Orientation.signs box36653_8_gram148_run0 0 0 5 8 (-122349429750259) false = box36653_8_gram148_left := by decide +kernel

private def box36653_8_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram148_run0 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram148_right : Option (Grid 11) := box36653_8_gram148_rightRows.map Grid.ofRows
private theorem box36653_8_gram148_right_eq : splitChild? row36653Orientation.signs box36653_8_gram148_run0 0 0 5 8 (-122349429750259) true = box36653_8_gram148_right := by decide +kernel

private def box36653_8_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram148_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a362a052a685a28565828250))).map Grid.toRows)
private def box36653_8_gram149_run0 : Option (Grid 11) := box36653_8_gram149_run0Rows.map Grid.ofRows
private theorem box36653_8_gram149_run0_eq : (box36653_8_gram148_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a362a052a685a28565828250)) = box36653_8_gram149_run0 := by decide +kernel

private def box36653_8_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram149_run0.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_8_gram149_run8 : Option (Grid 11) := box36653_8_gram149_run8Rows.map Grid.ofRows
private theorem box36653_8_gram149_run8_eq : (box36653_8_gram149_run0.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_8_gram149_run8 := by decide +kernel

private theorem box36653_8_gram149_run : box36653_8_gram148_left.bind (run row36653Orientation.signs 9 0x80a5a085a083a362a052a685a28565828250) = box36653_8_gram149_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80a5a085a083a362a052a685a28565828250 box36653_8_gram149_run0_eq (box36653_8_gram149_run8_eq)

def box36653_8_gram149 : Tree 11 := .close 9 0x80a5a085a083a362a052a685a28565828250
private theorem box36653_8_gram149_checked : box36653_8_gram149.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram148_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram149_run (by decide +kernel)

private def box36653_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram148_right.bind (run row36653Orientation.signs 8 0x80a5a083a352a05253805310321053a8a386a685a2856582318082508150))).map Grid.toRows)
private def box36653_8_gram150_run0 : Option (Grid 11) := box36653_8_gram150_run0Rows.map Grid.ofRows
private theorem box36653_8_gram150_run0_eq : (box36653_8_gram148_right.bind (run row36653Orientation.signs 8 0x80a5a083a352a05253805310321053a8a386a685a2856582318082508150)) = box36653_8_gram150_run0 := by decide +kernel

private def box36653_8_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram150_run0.bind (run row36653Orientation.signs 7 0x80a5a083a352a052538053103210))).map Grid.toRows)
private def box36653_8_gram150_run8 : Option (Grid 11) := box36653_8_gram150_run8Rows.map Grid.ofRows
private theorem box36653_8_gram150_run8_eq : (box36653_8_gram150_run0.bind (run row36653Orientation.signs 7 0x80a5a083a352a052538053103210)) = box36653_8_gram150_run8 := by decide +kernel

private theorem box36653_8_gram150_run : box36653_8_gram148_right.bind (run row36653Orientation.signs 15 0x80a5a083a352a05253805310321053a8a386a685a2856582318082508150) = box36653_8_gram150_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x80a5a083a352a05253805310321053a8a386a685a2856582318082508150 box36653_8_gram150_run0_eq (box36653_8_gram150_run8_eq)

def box36653_8_gram150 : Tree 11 := .close 15 0x80a5a083a352a05253805310321053a8a386a685a2856582318082508150
private theorem box36653_8_gram150_checked : box36653_8_gram150.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram148_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram150_run (by decide +kernel)

def box36653_8_gram148 : Tree 11 := .split 3 0x321031808150 5 8 (-122349429750259) box36653_8_gram149 box36653_8_gram150
private theorem box36653_8_gram148_checked : box36653_8_gram148.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram146_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram148_run box36653_8_gram148_left_eq box36653_8_gram148_right_eq box36653_8_gram149_checked box36653_8_gram150_checked

def box36653_8_gram146 : Tree 11 := .split 1 0x2150 0 8 (21366643384856) box36653_8_gram147 box36653_8_gram148
private theorem box36653_8_gram146_checked : box36653_8_gram146.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram140_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram146_run box36653_8_gram146_left_eq box36653_8_gram146_right_eq box36653_8_gram147_checked box36653_8_gram148_checked

def box36653_8_gram140 : Tree 11 := .split 1 0xa285 0 5 (122349429750258) box36653_8_gram141 box36653_8_gram146
private theorem box36653_8_gram140_checked : box36653_8_gram140.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram138_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram140_run box36653_8_gram140_left_eq box36653_8_gram140_right_eq box36653_8_gram141_checked box36653_8_gram146_checked

def box36653_8_gram138 : Tree 11 := .split 1 0xa083 5 8 (-147595126341609) box36653_8_gram139 box36653_8_gram140
private theorem box36653_8_gram138_checked : box36653_8_gram138.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram137_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram138_run box36653_8_gram138_left_eq box36653_8_gram138_right_eq box36653_8_gram139_checked box36653_8_gram140_checked

private def box36653_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram137_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_8_gram151_run0 : Option (Grid 11) := box36653_8_gram151_run0Rows.map Grid.ofRows
private theorem box36653_8_gram151_run0_eq : (box36653_8_gram137_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_8_gram151_run0 := by decide +kernel

private theorem box36653_8_gram151_run : box36653_8_gram137_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_8_gram151_run0 :=
  box36653_8_gram151_run0_eq

private def box36653_8_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram151_run0 0 0 5 8 (-147595126341609) false).map Grid.toRows)
private def box36653_8_gram151_left : Option (Grid 11) := box36653_8_gram151_leftRows.map Grid.ofRows
private theorem box36653_8_gram151_left_eq : splitChild? row36653Orientation.signs box36653_8_gram151_run0 0 0 5 8 (-147595126341609) false = box36653_8_gram151_left := by decide +kernel

private def box36653_8_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram151_run0 0 0 5 8 (-147595126341609) true).map Grid.toRows)
private def box36653_8_gram151_right : Option (Grid 11) := box36653_8_gram151_rightRows.map Grid.ofRows
private theorem box36653_8_gram151_right_eq : splitChild? row36653Orientation.signs box36653_8_gram151_run0 0 0 5 8 (-147595126341609) true = box36653_8_gram151_right := by decide +kernel

private def box36653_8_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram151_left.bind (run row36653Orientation.signs 8 0xa052a685a2856052821065a854a881a5))).map Grid.toRows)
private def box36653_8_gram152_run0 : Option (Grid 11) := box36653_8_gram152_run0Rows.map Grid.ofRows
private theorem box36653_8_gram152_run0_eq : (box36653_8_gram151_left.bind (run row36653Orientation.signs 8 0xa052a685a2856052821065a854a881a5)) = box36653_8_gram152_run0 := by decide +kernel

private theorem box36653_8_gram152_run : box36653_8_gram151_left.bind (run row36653Orientation.signs 8 0xa052a685a2856052821065a854a881a5) = box36653_8_gram152_run0 :=
  box36653_8_gram152_run0_eq

private def box36653_8_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram152_run0 0 0 0 5 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram152_left : Option (Grid 11) := box36653_8_gram152_leftRows.map Grid.ofRows
private theorem box36653_8_gram152_left_eq : splitChild? row36653Orientation.signs box36653_8_gram152_run0 0 0 0 5 (122349429750258) false = box36653_8_gram152_left := by decide +kernel

private def box36653_8_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram152_run0 0 0 0 5 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram152_right : Option (Grid 11) := box36653_8_gram152_rightRows.map Grid.ofRows
private theorem box36653_8_gram152_right_eq : splitChild? row36653Orientation.signs box36653_8_gram152_run0 0 0 0 5 (122349429750258) true = box36653_8_gram152_right := by decide +kernel

private def box36653_8_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram152_left.bind (run row36653Orientation.signs 4 0xa052a28582102150))).map Grid.toRows)
private def box36653_8_gram153_run0 : Option (Grid 11) := box36653_8_gram153_run0Rows.map Grid.ofRows
private theorem box36653_8_gram153_run0_eq : (box36653_8_gram152_left.bind (run row36653Orientation.signs 4 0xa052a28582102150)) = box36653_8_gram153_run0 := by decide +kernel

private theorem box36653_8_gram153_run : box36653_8_gram152_left.bind (run row36653Orientation.signs 4 0xa052a28582102150) = box36653_8_gram153_run0 :=
  box36653_8_gram153_run0_eq

private def box36653_8_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram153_run0 0 0 0 8 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram153_left : Option (Grid 11) := box36653_8_gram153_leftRows.map Grid.ofRows
private theorem box36653_8_gram153_left_eq : splitChild? row36653Orientation.signs box36653_8_gram153_run0 0 0 0 8 (71858036567557) false = box36653_8_gram153_left := by decide +kernel

private def box36653_8_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram153_run0 0 0 0 8 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram153_right : Option (Grid 11) := box36653_8_gram153_rightRows.map Grid.ofRows
private theorem box36653_8_gram153_right_eq : splitChild? row36653Orientation.signs box36653_8_gram153_run0 0 0 0 8 (71858036567557) true = box36653_8_gram153_right := by decide +kernel

private def box36653_8_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram153_left.bind (run row36653Orientation.signs 8 0x80a5a054a083a3605410408664a0a680))).map Grid.toRows)
private def box36653_8_gram154_run0 : Option (Grid 11) := box36653_8_gram154_run0Rows.map Grid.ofRows
private theorem box36653_8_gram154_run0_eq : (box36653_8_gram153_left.bind (run row36653Orientation.signs 8 0x80a5a054a083a3605410408664a0a680)) = box36653_8_gram154_run0 := by decide +kernel

private theorem box36653_8_gram154_run : box36653_8_gram153_left.bind (run row36653Orientation.signs 8 0x80a5a054a083a3605410408664a0a680) = box36653_8_gram154_run0 :=
  box36653_8_gram154_run0_eq

def box36653_8_gram154 : Tree 11 := .close 8 0x80a5a054a083a3605410408664a0a680
private theorem box36653_8_gram154_checked : box36653_8_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram153_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram154_run (by decide +kernel)

private def box36653_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram153_right.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a680a054a052a2858210))).map Grid.toRows)
private def box36653_8_gram155_run0 : Option (Grid 11) := box36653_8_gram155_run0Rows.map Grid.ofRows
private theorem box36653_8_gram155_run0_eq : (box36653_8_gram153_right.bind (run row36653Orientation.signs 8 0xa45040a5a083a360a680a054a052a2858210)) = box36653_8_gram155_run0 := by decide +kernel

private def box36653_8_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram155_run0.bind (run row36653Orientation.signs 1 0xa450))).map Grid.toRows)
private def box36653_8_gram155_run8 : Option (Grid 11) := box36653_8_gram155_run8Rows.map Grid.ofRows
private theorem box36653_8_gram155_run8_eq : (box36653_8_gram155_run0.bind (run row36653Orientation.signs 1 0xa450)) = box36653_8_gram155_run8 := by decide +kernel

private theorem box36653_8_gram155_run : box36653_8_gram153_right.bind (run row36653Orientation.signs 9 0xa45040a5a083a360a680a054a052a2858210) = box36653_8_gram155_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa45040a5a083a360a680a054a052a2858210 box36653_8_gram155_run0_eq (box36653_8_gram155_run8_eq)

def box36653_8_gram155 : Tree 11 := .close 9 0xa45040a5a083a360a680a054a052a2858210
private theorem box36653_8_gram155_checked : box36653_8_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram153_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram155_run (by decide +kernel)

def box36653_8_gram153 : Tree 11 := .split 4 0xa052a28582102150 0 8 (71858036567557) box36653_8_gram154 box36653_8_gram155
private theorem box36653_8_gram153_checked : box36653_8_gram153.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram152_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram153_run box36653_8_gram153_left_eq box36653_8_gram153_right_eq box36653_8_gram154_checked box36653_8_gram155_checked

private def box36653_8_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram152_right.bind (run row36653Orientation.signs 8 0xa680a650a64065206084a054a0836480a36054104086a05264a040a6a685a285a083a36065208210a6856052405181506520))).map Grid.toRows)
private def box36653_8_gram156_run0 : Option (Grid 11) := box36653_8_gram156_run0Rows.map Grid.ofRows
private theorem box36653_8_gram156_run0_eq : (box36653_8_gram152_right.bind (run row36653Orientation.signs 8 0xa680a650a64065206084a054a0836480a36054104086a05264a040a6a685a285a083a36065208210a6856052405181506520)) = box36653_8_gram156_run0 := by decide +kernel

private def box36653_8_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram156_run0.bind (run row36653Orientation.signs 8 0xa680a650a64065206084a054a0836480a36054104086a05264a040a6a685a285a083))).map Grid.toRows)
private def box36653_8_gram156_run8 : Option (Grid 11) := box36653_8_gram156_run8Rows.map Grid.ofRows
private theorem box36653_8_gram156_run8_eq : (box36653_8_gram156_run0.bind (run row36653Orientation.signs 8 0xa680a650a64065206084a054a0836480a36054104086a05264a040a6a685a285a083)) = box36653_8_gram156_run8 := by decide +kernel

private def box36653_8_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram156_run8.bind (run row36653Orientation.signs 8 0xa680a650a64065206084a054a0836480a360))).map Grid.toRows)
private def box36653_8_gram156_run16 : Option (Grid 11) := box36653_8_gram156_run16Rows.map Grid.ofRows
private theorem box36653_8_gram156_run16_eq : (box36653_8_gram156_run8.bind (run row36653Orientation.signs 8 0xa680a650a64065206084a054a0836480a360)) = box36653_8_gram156_run16 := by decide +kernel

private def box36653_8_gram156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram156_run16.bind (run row36653Orientation.signs 1 0xa680))).map Grid.toRows)
private def box36653_8_gram156_run24 : Option (Grid 11) := box36653_8_gram156_run24Rows.map Grid.ofRows
private theorem box36653_8_gram156_run24_eq : (box36653_8_gram156_run16.bind (run row36653Orientation.signs 1 0xa680)) = box36653_8_gram156_run24 := by decide +kernel

private theorem box36653_8_gram156_run : box36653_8_gram152_right.bind (run row36653Orientation.signs 25 0xa680a650a64065206084a054a0836480a36054104086a05264a040a6a685a285a083a36065208210a6856052405181506520) = box36653_8_gram156_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0xa680a650a64065206084a054a0836480a36054104086a05264a040a6a685a285a083a36065208210a6856052405181506520 box36653_8_gram156_run0_eq (run_from_eq row36653Orientation.signs 8 9 0xa680a650a64065206084a054a0836480a36054104086a05264a040a6a685a285a083 box36653_8_gram156_run8_eq (run_from_eq row36653Orientation.signs 8 1 0xa680a650a64065206084a054a0836480a360 box36653_8_gram156_run16_eq (box36653_8_gram156_run24_eq)))

def box36653_8_gram156 : Tree 11 := .close 25 0xa680a650a64065206084a054a0836480a36054104086a05264a040a6a685a285a083a36065208210a6856052405181506520
private theorem box36653_8_gram156_checked : box36653_8_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram152_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram156_run (by decide +kernel)

def box36653_8_gram152 : Tree 11 := .split 8 0xa052a685a2856052821065a854a881a5 0 5 (122349429750258) box36653_8_gram153 box36653_8_gram156
private theorem box36653_8_gram152_checked : box36653_8_gram152.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram151_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram152_run box36653_8_gram152_left_eq box36653_8_gram152_right_eq box36653_8_gram153_checked box36653_8_gram156_checked

private theorem box36653_8_gram157_run : box36653_8_gram151_right.bind (run row36653Orientation.signs 0 0x0) = box36653_8_gram151_right :=
  run_from_zero row36653Orientation.signs 0 box36653_8_gram151_right

private def box36653_8_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram151_right 0 0 0 5 (122349429750258) false).map Grid.toRows)
private def box36653_8_gram157_left : Option (Grid 11) := box36653_8_gram157_leftRows.map Grid.ofRows
private theorem box36653_8_gram157_left_eq : splitChild? row36653Orientation.signs box36653_8_gram151_right 0 0 0 5 (122349429750258) false = box36653_8_gram157_left := by decide +kernel

private def box36653_8_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram151_right 0 0 0 5 (122349429750258) true).map Grid.toRows)
private def box36653_8_gram157_right : Option (Grid 11) := box36653_8_gram157_rightRows.map Grid.ofRows
private theorem box36653_8_gram157_right_eq : splitChild? row36653Orientation.signs box36653_8_gram151_right 0 0 0 5 (122349429750258) true = box36653_8_gram157_right := by decide +kernel

private def box36653_8_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram157_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_8_gram158_run0 : Option (Grid 11) := box36653_8_gram158_run0Rows.map Grid.ofRows
private theorem box36653_8_gram158_run0_eq : (box36653_8_gram157_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_8_gram158_run0 := by decide +kernel

private theorem box36653_8_gram158_run : box36653_8_gram157_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_8_gram158_run0 :=
  box36653_8_gram158_run0_eq

private def box36653_8_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram158_run0 0 0 0 8 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram158_left : Option (Grid 11) := box36653_8_gram158_leftRows.map Grid.ofRows
private theorem box36653_8_gram158_left_eq : splitChild? row36653Orientation.signs box36653_8_gram158_run0 0 0 0 8 (71858036567557) false = box36653_8_gram158_left := by decide +kernel

private def box36653_8_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram158_run0 0 0 0 8 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram158_right : Option (Grid 11) := box36653_8_gram158_rightRows.map Grid.ofRows
private theorem box36653_8_gram158_right_eq : splitChild? row36653Orientation.signs box36653_8_gram158_run0 0 0 0 8 (71858036567557) true = box36653_8_gram158_right := by decide +kernel

private def box36653_8_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram158_left.bind (run row36653Orientation.signs 4 0x5310321031808150))).map Grid.toRows)
private def box36653_8_gram159_run0 : Option (Grid 11) := box36653_8_gram159_run0Rows.map Grid.ofRows
private theorem box36653_8_gram159_run0_eq : (box36653_8_gram158_left.bind (run row36653Orientation.signs 4 0x5310321031808150)) = box36653_8_gram159_run0 := by decide +kernel

private theorem box36653_8_gram159_run : box36653_8_gram158_left.bind (run row36653Orientation.signs 4 0x5310321031808150) = box36653_8_gram159_run0 :=
  box36653_8_gram159_run0_eq

private def box36653_8_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram159_run0 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram159_left : Option (Grid 11) := box36653_8_gram159_leftRows.map Grid.ofRows
private theorem box36653_8_gram159_left_eq : splitChild? row36653Orientation.signs box36653_8_gram159_run0 0 0 5 8 (-122349429750259) false = box36653_8_gram159_left := by decide +kernel

private def box36653_8_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram159_run0 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram159_right : Option (Grid 11) := box36653_8_gram159_rightRows.map Grid.ofRows
private theorem box36653_8_gram159_right_eq : splitChild? row36653Orientation.signs box36653_8_gram159_run0 0 0 5 8 (-122349429750259) true = box36653_8_gram159_right := by decide +kernel

private def box36653_8_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram159_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a362a052a685a28565828250))).map Grid.toRows)
private def box36653_8_gram160_run0 : Option (Grid 11) := box36653_8_gram160_run0Rows.map Grid.ofRows
private theorem box36653_8_gram160_run0_eq : (box36653_8_gram159_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a362a052a685a28565828250)) = box36653_8_gram160_run0 := by decide +kernel

private def box36653_8_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram160_run0.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_8_gram160_run8 : Option (Grid 11) := box36653_8_gram160_run8Rows.map Grid.ofRows
private theorem box36653_8_gram160_run8_eq : (box36653_8_gram160_run0.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_8_gram160_run8 := by decide +kernel

private theorem box36653_8_gram160_run : box36653_8_gram159_left.bind (run row36653Orientation.signs 9 0x80a5a085a083a362a052a685a28565828250) = box36653_8_gram160_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80a5a085a083a362a052a685a28565828250 box36653_8_gram160_run0_eq (box36653_8_gram160_run8_eq)

def box36653_8_gram160 : Tree 11 := .close 9 0x80a5a085a083a362a052a685a28565828250
private theorem box36653_8_gram160_checked : box36653_8_gram160.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram159_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram160_run (by decide +kernel)

private def box36653_8_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram159_right.bind (run row36653Orientation.signs 8 0xa583a36232508530321053a8a386a685a28565825380318082508150))).map Grid.toRows)
private def box36653_8_gram161_run0 : Option (Grid 11) := box36653_8_gram161_run0Rows.map Grid.ofRows
private theorem box36653_8_gram161_run0_eq : (box36653_8_gram159_right.bind (run row36653Orientation.signs 8 0xa583a36232508530321053a8a386a685a28565825380318082508150)) = box36653_8_gram161_run0 := by decide +kernel

private def box36653_8_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram161_run0.bind (run row36653Orientation.signs 6 0xa583a36232508530321053a8))).map Grid.toRows)
private def box36653_8_gram161_run8 : Option (Grid 11) := box36653_8_gram161_run8Rows.map Grid.ofRows
private theorem box36653_8_gram161_run8_eq : (box36653_8_gram161_run0.bind (run row36653Orientation.signs 6 0xa583a36232508530321053a8)) = box36653_8_gram161_run8 := by decide +kernel

private theorem box36653_8_gram161_run : box36653_8_gram159_right.bind (run row36653Orientation.signs 14 0xa583a36232508530321053a8a386a685a28565825380318082508150) = box36653_8_gram161_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa583a36232508530321053a8a386a685a28565825380318082508150 box36653_8_gram161_run0_eq (box36653_8_gram161_run8_eq)

def box36653_8_gram161 : Tree 11 := .close 14 0xa583a36232508530321053a8a386a685a28565825380318082508150
private theorem box36653_8_gram161_checked : box36653_8_gram161.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram159_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram161_run (by decide +kernel)

def box36653_8_gram159 : Tree 11 := .split 4 0x5310321031808150 5 8 (-122349429750259) box36653_8_gram160 box36653_8_gram161
private theorem box36653_8_gram159_checked : box36653_8_gram159.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram158_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram159_run box36653_8_gram159_left_eq box36653_8_gram159_right_eq box36653_8_gram160_checked box36653_8_gram161_checked

private def box36653_8_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram158_right.bind (run row36653Orientation.signs 1 0x8210))).map Grid.toRows)
private def box36653_8_gram162_run0 : Option (Grid 11) := box36653_8_gram162_run0Rows.map Grid.ofRows
private theorem box36653_8_gram162_run0_eq : (box36653_8_gram158_right.bind (run row36653Orientation.signs 1 0x8210)) = box36653_8_gram162_run0 := by decide +kernel

private theorem box36653_8_gram162_run : box36653_8_gram158_right.bind (run row36653Orientation.signs 1 0x8210) = box36653_8_gram162_run0 :=
  box36653_8_gram162_run0_eq

private def box36653_8_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram162_run0 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram162_left : Option (Grid 11) := box36653_8_gram162_leftRows.map Grid.ofRows
private theorem box36653_8_gram162_left_eq : splitChild? row36653Orientation.signs box36653_8_gram162_run0 0 0 5 8 (-122349429750259) false = box36653_8_gram162_left := by decide +kernel

private def box36653_8_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram162_run0 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram162_right : Option (Grid 11) := box36653_8_gram162_rightRows.map Grid.ofRows
private theorem box36653_8_gram162_right_eq : splitChild? row36653Orientation.signs box36653_8_gram162_run0 0 0 5 8 (-122349429750259) true = box36653_8_gram162_right := by decide +kernel

private def box36653_8_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram162_left.bind (run row36653Orientation.signs 8 0xa85050a880a5a085a083a386a6856582a052821065a8a2858150))).map Grid.toRows)
private def box36653_8_gram163_run0 : Option (Grid 11) := box36653_8_gram163_run0Rows.map Grid.ofRows
private theorem box36653_8_gram163_run0_eq : (box36653_8_gram162_left.bind (run row36653Orientation.signs 8 0xa85050a880a5a085a083a386a6856582a052821065a8a2858150)) = box36653_8_gram163_run0 := by decide +kernel

private def box36653_8_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram163_run0.bind (run row36653Orientation.signs 5 0xa85050a880a5a085a083))).map Grid.toRows)
private def box36653_8_gram163_run8 : Option (Grid 11) := box36653_8_gram163_run8Rows.map Grid.ofRows
private theorem box36653_8_gram163_run8_eq : (box36653_8_gram163_run0.bind (run row36653Orientation.signs 5 0xa85050a880a5a085a083)) = box36653_8_gram163_run8 := by decide +kernel

private theorem box36653_8_gram163_run : box36653_8_gram162_left.bind (run row36653Orientation.signs 13 0xa85050a880a5a085a083a386a6856582a052821065a8a2858150) = box36653_8_gram163_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa85050a880a5a085a083a386a6856582a052821065a8a2858150 box36653_8_gram163_run0_eq (box36653_8_gram163_run8_eq)

def box36653_8_gram163 : Tree 11 := .close 13 0xa85050a880a5a085a083a386a6856582a052821065a8a2858150
private theorem box36653_8_gram163_checked : box36653_8_gram163.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram162_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram163_run (by decide +kernel)

private def box36653_8_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram162_right.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_8_gram164_run0 : Option (Grid 11) := box36653_8_gram164_run0Rows.map Grid.ofRows
private theorem box36653_8_gram164_run0_eq : (box36653_8_gram162_right.bind (run row36653Orientation.signs 8 0xa083a350a085a05253805310a285318082508150)) = box36653_8_gram164_run0 := by decide +kernel

private def box36653_8_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram164_run0.bind (run row36653Orientation.signs 2 0xa083a350))).map Grid.toRows)
private def box36653_8_gram164_run8 : Option (Grid 11) := box36653_8_gram164_run8Rows.map Grid.ofRows
private theorem box36653_8_gram164_run8_eq : (box36653_8_gram164_run0.bind (run row36653Orientation.signs 2 0xa083a350)) = box36653_8_gram164_run8 := by decide +kernel

private theorem box36653_8_gram164_run : box36653_8_gram162_right.bind (run row36653Orientation.signs 10 0xa083a350a085a05253805310a285318082508150) = box36653_8_gram164_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a350a085a05253805310a285318082508150 box36653_8_gram164_run0_eq (box36653_8_gram164_run8_eq)

def box36653_8_gram164 : Tree 11 := .close 10 0xa083a350a085a05253805310a285318082508150
private theorem box36653_8_gram164_checked : box36653_8_gram164.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram162_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram164_run (by decide +kernel)

def box36653_8_gram162 : Tree 11 := .split 1 0x8210 5 8 (-122349429750259) box36653_8_gram163 box36653_8_gram164
private theorem box36653_8_gram162_checked : box36653_8_gram162.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram158_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram162_run box36653_8_gram162_left_eq box36653_8_gram162_right_eq box36653_8_gram163_checked box36653_8_gram164_checked

def box36653_8_gram158 : Tree 11 := .split 1 0x2150 0 8 (71858036567557) box36653_8_gram159 box36653_8_gram162
private theorem box36653_8_gram158_checked : box36653_8_gram158.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram157_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram158_run box36653_8_gram158_left_eq box36653_8_gram158_right_eq box36653_8_gram159_checked box36653_8_gram162_checked

private def box36653_8_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram157_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_8_gram165_run0 : Option (Grid 11) := box36653_8_gram165_run0Rows.map Grid.ofRows
private theorem box36653_8_gram165_run0_eq : (box36653_8_gram157_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_8_gram165_run0 := by decide +kernel

private theorem box36653_8_gram165_run : box36653_8_gram157_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_8_gram165_run0 :=
  box36653_8_gram165_run0_eq

private def box36653_8_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram165_run0 0 0 0 8 (71858036567557) false).map Grid.toRows)
private def box36653_8_gram165_left : Option (Grid 11) := box36653_8_gram165_leftRows.map Grid.ofRows
private theorem box36653_8_gram165_left_eq : splitChild? row36653Orientation.signs box36653_8_gram165_run0 0 0 0 8 (71858036567557) false = box36653_8_gram165_left := by decide +kernel

private def box36653_8_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram165_run0 0 0 0 8 (71858036567557) true).map Grid.toRows)
private def box36653_8_gram165_right : Option (Grid 11) := box36653_8_gram165_rightRows.map Grid.ofRows
private theorem box36653_8_gram165_right_eq : splitChild? row36653Orientation.signs box36653_8_gram165_run0 0 0 0 8 (71858036567557) true = box36653_8_gram165_right := by decide +kernel

private def box36653_8_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram165_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_8_gram166_run0 : Option (Grid 11) := box36653_8_gram166_run0Rows.map Grid.ofRows
private theorem box36653_8_gram166_run0_eq : (box36653_8_gram165_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_8_gram166_run0 := by decide +kernel

private theorem box36653_8_gram166_run : box36653_8_gram165_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_8_gram166_run0 :=
  box36653_8_gram166_run0_eq

private def box36653_8_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram166_run0 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram166_left : Option (Grid 11) := box36653_8_gram166_leftRows.map Grid.ofRows
private theorem box36653_8_gram166_left_eq : splitChild? row36653Orientation.signs box36653_8_gram166_run0 0 0 5 8 (-122349429750259) false = box36653_8_gram166_left := by decide +kernel

private def box36653_8_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram166_run0 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram166_right : Option (Grid 11) := box36653_8_gram166_rightRows.map Grid.ofRows
private theorem box36653_8_gram166_right_eq : splitChild? row36653Orientation.signs box36653_8_gram166_run0 0 0 5 8 (-122349429750259) true = box36653_8_gram166_right := by decide +kernel

private def box36653_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram166_left.bind (run row36653Orientation.signs 8 0x64a0a6856152a052605265a8a28531808150))).map Grid.toRows)
private def box36653_8_gram167_run0 : Option (Grid 11) := box36653_8_gram167_run0Rows.map Grid.ofRows
private theorem box36653_8_gram167_run0_eq : (box36653_8_gram166_left.bind (run row36653Orientation.signs 8 0x64a0a6856152a052605265a8a28531808150)) = box36653_8_gram167_run0 := by decide +kernel

private def box36653_8_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram167_run0.bind (run row36653Orientation.signs 1 0x64a0))).map Grid.toRows)
private def box36653_8_gram167_run8 : Option (Grid 11) := box36653_8_gram167_run8Rows.map Grid.ofRows
private theorem box36653_8_gram167_run8_eq : (box36653_8_gram167_run0.bind (run row36653Orientation.signs 1 0x64a0)) = box36653_8_gram167_run8 := by decide +kernel

private theorem box36653_8_gram167_run : box36653_8_gram166_left.bind (run row36653Orientation.signs 9 0x64a0a6856152a052605265a8a28531808150) = box36653_8_gram167_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x64a0a6856152a052605265a8a28531808150 box36653_8_gram167_run0_eq (box36653_8_gram167_run8_eq)

private def box36653_8_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram167_run8 0 0 0 5 (134972278045933) false).map Grid.toRows)
private def box36653_8_gram167_left : Option (Grid 11) := box36653_8_gram167_leftRows.map Grid.ofRows
private theorem box36653_8_gram167_left_eq : splitChild? row36653Orientation.signs box36653_8_gram167_run8 0 0 0 5 (134972278045933) false = box36653_8_gram167_left := by decide +kernel

private def box36653_8_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram167_run8 0 0 0 5 (134972278045933) true).map Grid.toRows)
private def box36653_8_gram167_right : Option (Grid 11) := box36653_8_gram167_rightRows.map Grid.ofRows
private theorem box36653_8_gram167_right_eq : splitChild? row36653Orientation.signs box36653_8_gram167_run8 0 0 0 5 (134972278045933) true = box36653_8_gram167_right := by decide +kernel

private def box36653_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram167_left.bind (run row36653Orientation.signs 8 0x632132506150321053a8a386a68561846582538031808250815021505310))).map Grid.toRows)
private def box36653_8_gram168_run0 : Option (Grid 11) := box36653_8_gram168_run0Rows.map Grid.ofRows
private theorem box36653_8_gram168_run0_eq : (box36653_8_gram167_left.bind (run row36653Orientation.signs 8 0x632132506150321053a8a386a68561846582538031808250815021505310)) = box36653_8_gram168_run0 := by decide +kernel

private def box36653_8_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram168_run0.bind (run row36653Orientation.signs 7 0x632132506150321053a8a386a685))).map Grid.toRows)
private def box36653_8_gram168_run8 : Option (Grid 11) := box36653_8_gram168_run8Rows.map Grid.ofRows
private theorem box36653_8_gram168_run8_eq : (box36653_8_gram168_run0.bind (run row36653Orientation.signs 7 0x632132506150321053a8a386a685)) = box36653_8_gram168_run8 := by decide +kernel

private theorem box36653_8_gram168_run : box36653_8_gram167_left.bind (run row36653Orientation.signs 15 0x632132506150321053a8a386a68561846582538031808250815021505310) = box36653_8_gram168_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x632132506150321053a8a386a68561846582538031808250815021505310 box36653_8_gram168_run0_eq (box36653_8_gram168_run8_eq)

def box36653_8_gram168 : Tree 11 := .close 15 0x632132506150321053a8a386a68561846582538031808250815021505310
private theorem box36653_8_gram168_checked : box36653_8_gram168.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram167_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram168_run (by decide +kernel)

private def box36653_8_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram167_right.bind (run row36653Orientation.signs 8 0x605260516580651061846582605282508150))).map Grid.toRows)
private def box36653_8_gram169_run0 : Option (Grid 11) := box36653_8_gram169_run0Rows.map Grid.ofRows
private theorem box36653_8_gram169_run0_eq : (box36653_8_gram167_right.bind (run row36653Orientation.signs 8 0x605260516580651061846582605282508150)) = box36653_8_gram169_run0 := by decide +kernel

private def box36653_8_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram169_run0.bind (run row36653Orientation.signs 1 0x6052))).map Grid.toRows)
private def box36653_8_gram169_run8 : Option (Grid 11) := box36653_8_gram169_run8Rows.map Grid.ofRows
private theorem box36653_8_gram169_run8_eq : (box36653_8_gram169_run0.bind (run row36653Orientation.signs 1 0x6052)) = box36653_8_gram169_run8 := by decide +kernel

private theorem box36653_8_gram169_run : box36653_8_gram167_right.bind (run row36653Orientation.signs 9 0x605260516580651061846582605282508150) = box36653_8_gram169_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x605260516580651061846582605282508150 box36653_8_gram169_run0_eq (box36653_8_gram169_run8_eq)

def box36653_8_gram169 : Tree 11 := .close 9 0x605260516580651061846582605282508150
private theorem box36653_8_gram169_checked : box36653_8_gram169.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram167_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram169_run (by decide +kernel)

def box36653_8_gram167 : Tree 11 := .split 9 0x64a0a6856152a052605265a8a28531808150 0 5 (134972278045933) box36653_8_gram168 box36653_8_gram169
private theorem box36653_8_gram167_checked : box36653_8_gram167.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram166_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram167_run box36653_8_gram167_left_eq box36653_8_gram167_right_eq box36653_8_gram168_checked box36653_8_gram169_checked

private def box36653_8_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram166_right.bind (run row36653Orientation.signs 8 0x853053a8a3655380531053a8a386a6856582318082508150))).map Grid.toRows)
private def box36653_8_gram170_run0 : Option (Grid 11) := box36653_8_gram170_run0Rows.map Grid.ofRows
private theorem box36653_8_gram170_run0_eq : (box36653_8_gram166_right.bind (run row36653Orientation.signs 8 0x853053a8a3655380531053a8a386a6856582318082508150)) = box36653_8_gram170_run0 := by decide +kernel

private def box36653_8_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram170_run0.bind (run row36653Orientation.signs 4 0x853053a8a3655380))).map Grid.toRows)
private def box36653_8_gram170_run8 : Option (Grid 11) := box36653_8_gram170_run8Rows.map Grid.ofRows
private theorem box36653_8_gram170_run8_eq : (box36653_8_gram170_run0.bind (run row36653Orientation.signs 4 0x853053a8a3655380)) = box36653_8_gram170_run8 := by decide +kernel

private theorem box36653_8_gram170_run : box36653_8_gram166_right.bind (run row36653Orientation.signs 12 0x853053a8a3655380531053a8a386a6856582318082508150) = box36653_8_gram170_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x853053a8a3655380531053a8a386a6856582318082508150 box36653_8_gram170_run0_eq (box36653_8_gram170_run8_eq)

def box36653_8_gram170 : Tree 11 := .close 12 0x853053a8a3655380531053a8a386a6856582318082508150
private theorem box36653_8_gram170_checked : box36653_8_gram170.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram166_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram170_run (by decide +kernel)

def box36653_8_gram166 : Tree 11 := .split 1 0xa083 5 8 (-122349429750259) box36653_8_gram167 box36653_8_gram170
private theorem box36653_8_gram166_checked : box36653_8_gram166.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram165_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram166_run box36653_8_gram166_left_eq box36653_8_gram166_right_eq box36653_8_gram167_checked box36653_8_gram170_checked

private def box36653_8_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram165_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_8_gram171_run0 : Option (Grid 11) := box36653_8_gram171_run0Rows.map Grid.ofRows
private theorem box36653_8_gram171_run0_eq : (box36653_8_gram165_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_8_gram171_run0 := by decide +kernel

private theorem box36653_8_gram171_run : box36653_8_gram165_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_8_gram171_run0 :=
  box36653_8_gram171_run0_eq

private def box36653_8_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram171_run0 0 0 5 8 (-122349429750259) false).map Grid.toRows)
private def box36653_8_gram171_left : Option (Grid 11) := box36653_8_gram171_leftRows.map Grid.ofRows
private theorem box36653_8_gram171_left_eq : splitChild? row36653Orientation.signs box36653_8_gram171_run0 0 0 5 8 (-122349429750259) false = box36653_8_gram171_left := by decide +kernel

private def box36653_8_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram171_run0 0 0 5 8 (-122349429750259) true).map Grid.toRows)
private def box36653_8_gram171_right : Option (Grid 11) := box36653_8_gram171_rightRows.map Grid.ofRows
private theorem box36653_8_gram171_right_eq : splitChild? row36653Orientation.signs box36653_8_gram171_run0 0 0 5 8 (-122349429750259) true = box36653_8_gram171_right := by decide +kernel

private def box36653_8_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram171_left.bind (run row36653Orientation.signs 8 0x64a0a052a685a28561526052821065a831808150))).map Grid.toRows)
private def box36653_8_gram172_run0 : Option (Grid 11) := box36653_8_gram172_run0Rows.map Grid.ofRows
private theorem box36653_8_gram172_run0_eq : (box36653_8_gram171_left.bind (run row36653Orientation.signs 8 0x64a0a052a685a28561526052821065a831808150)) = box36653_8_gram172_run0 := by decide +kernel

private def box36653_8_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram172_run0.bind (run row36653Orientation.signs 2 0x64a0a052))).map Grid.toRows)
private def box36653_8_gram172_run8 : Option (Grid 11) := box36653_8_gram172_run8Rows.map Grid.ofRows
private theorem box36653_8_gram172_run8_eq : (box36653_8_gram172_run0.bind (run row36653Orientation.signs 2 0x64a0a052)) = box36653_8_gram172_run8 := by decide +kernel

private theorem box36653_8_gram172_run : box36653_8_gram171_left.bind (run row36653Orientation.signs 10 0x64a0a052a685a28561526052821065a831808150) = box36653_8_gram172_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x64a0a052a685a28561526052821065a831808150 box36653_8_gram172_run0_eq (box36653_8_gram172_run8_eq)

private def box36653_8_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram172_run8 0 0 0 5 (134972278045933) false).map Grid.toRows)
private def box36653_8_gram172_left : Option (Grid 11) := box36653_8_gram172_leftRows.map Grid.ofRows
private theorem box36653_8_gram172_left_eq : splitChild? row36653Orientation.signs box36653_8_gram172_run8 0 0 0 5 (134972278045933) false = box36653_8_gram172_left := by decide +kernel

private def box36653_8_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram172_run8 0 0 0 5 (134972278045933) true).map Grid.toRows)
private def box36653_8_gram172_right : Option (Grid 11) := box36653_8_gram172_rightRows.map Grid.ofRows
private theorem box36653_8_gram172_right_eq : splitChild? row36653Orientation.signs box36653_8_gram172_run8 0 0 0 5 (134972278045933) true = box36653_8_gram172_right := by decide +kernel

private def box36653_8_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram172_left.bind (run row36653Orientation.signs 8 0xa853a380a360a35053a8a386a685a0856582a0525380536065108210a285618465828250815021505310))).map Grid.toRows)
private def box36653_8_gram173_run0 : Option (Grid 11) := box36653_8_gram173_run0Rows.map Grid.ofRows
private theorem box36653_8_gram173_run0_eq : (box36653_8_gram172_left.bind (run row36653Orientation.signs 8 0xa853a380a360a35053a8a386a685a0856582a0525380536065108210a285618465828250815021505310)) = box36653_8_gram173_run0 := by decide +kernel

private def box36653_8_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram173_run0.bind (run row36653Orientation.signs 8 0xa853a380a360a35053a8a386a685a0856582a052538053606510))).map Grid.toRows)
private def box36653_8_gram173_run8 : Option (Grid 11) := box36653_8_gram173_run8Rows.map Grid.ofRows
private theorem box36653_8_gram173_run8_eq : (box36653_8_gram173_run0.bind (run row36653Orientation.signs 8 0xa853a380a360a35053a8a386a685a0856582a052538053606510)) = box36653_8_gram173_run8 := by decide +kernel

private def box36653_8_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram173_run8.bind (run row36653Orientation.signs 5 0xa853a380a360a35053a8))).map Grid.toRows)
private def box36653_8_gram173_run16 : Option (Grid 11) := box36653_8_gram173_run16Rows.map Grid.ofRows
private theorem box36653_8_gram173_run16_eq : (box36653_8_gram173_run8.bind (run row36653Orientation.signs 5 0xa853a380a360a35053a8)) = box36653_8_gram173_run16 := by decide +kernel

private theorem box36653_8_gram173_run : box36653_8_gram172_left.bind (run row36653Orientation.signs 21 0xa853a380a360a35053a8a386a685a0856582a0525380536065108210a285618465828250815021505310) = box36653_8_gram173_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0xa853a380a360a35053a8a386a685a0856582a0525380536065108210a285618465828250815021505310 box36653_8_gram173_run0_eq (run_from_eq row36653Orientation.signs 8 5 0xa853a380a360a35053a8a386a685a0856582a052538053606510 box36653_8_gram173_run8_eq (box36653_8_gram173_run16_eq))

def box36653_8_gram173 : Tree 11 := .close 21 0xa853a380a360a35053a8a386a685a0856582a0525380536065108210a285618465828250815021505310
private theorem box36653_8_gram173_checked : box36653_8_gram173.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram172_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram173_run (by decide +kernel)

private def box36653_8_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram172_right.bind (run row36653Orientation.signs 8 0x6052608165218160652061206510618460526431438061206510618460524051318081502150))).map Grid.toRows)
private def box36653_8_gram174_run0 : Option (Grid 11) := box36653_8_gram174_run0Rows.map Grid.ofRows
private theorem box36653_8_gram174_run0_eq : (box36653_8_gram172_right.bind (run row36653Orientation.signs 8 0x6052608165218160652061206510618460526431438061206510618460524051318081502150)) = box36653_8_gram174_run0 := by decide +kernel

private def box36653_8_gram174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram174_run0.bind (run row36653Orientation.signs 8 0x60526081652181606520612065106184605264314380))).map Grid.toRows)
private def box36653_8_gram174_run8 : Option (Grid 11) := box36653_8_gram174_run8Rows.map Grid.ofRows
private theorem box36653_8_gram174_run8_eq : (box36653_8_gram174_run0.bind (run row36653Orientation.signs 8 0x60526081652181606520612065106184605264314380)) = box36653_8_gram174_run8 := by decide +kernel

private def box36653_8_gram174_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram174_run8.bind (run row36653Orientation.signs 3 0x605260816521))).map Grid.toRows)
private def box36653_8_gram174_run16 : Option (Grid 11) := box36653_8_gram174_run16Rows.map Grid.ofRows
private theorem box36653_8_gram174_run16_eq : (box36653_8_gram174_run8.bind (run row36653Orientation.signs 3 0x605260816521)) = box36653_8_gram174_run16 := by decide +kernel

private theorem box36653_8_gram174_run : box36653_8_gram172_right.bind (run row36653Orientation.signs 19 0x6052608165218160652061206510618460526431438061206510618460524051318081502150) = box36653_8_gram174_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6052608165218160652061206510618460526431438061206510618460524051318081502150 box36653_8_gram174_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x60526081652181606520612065106184605264314380 box36653_8_gram174_run8_eq (box36653_8_gram174_run16_eq))

def box36653_8_gram174 : Tree 11 := .close 19 0x6052608165218160652061206510618460526431438061206510618460524051318081502150
private theorem box36653_8_gram174_checked : box36653_8_gram174.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram172_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram174_run (by decide +kernel)

def box36653_8_gram172 : Tree 11 := .split 10 0x64a0a052a685a28561526052821065a831808150 0 5 (134972278045933) box36653_8_gram173 box36653_8_gram174
private theorem box36653_8_gram172_checked : box36653_8_gram172.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram171_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram172_run box36653_8_gram172_left_eq box36653_8_gram172_right_eq box36653_8_gram173_checked box36653_8_gram174_checked

private def box36653_8_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram171_right.bind (run row36653Orientation.signs 5 0x5310a285318082508150))).map Grid.toRows)
private def box36653_8_gram175_run0 : Option (Grid 11) := box36653_8_gram175_run0Rows.map Grid.ofRows
private theorem box36653_8_gram175_run0_eq : (box36653_8_gram171_right.bind (run row36653Orientation.signs 5 0x5310a285318082508150)) = box36653_8_gram175_run0 := by decide +kernel

private theorem box36653_8_gram175_run : box36653_8_gram171_right.bind (run row36653Orientation.signs 5 0x5310a285318082508150) = box36653_8_gram175_run0 :=
  box36653_8_gram175_run0_eq

private def box36653_8_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram175_run0 0 0 0 5 (134972278045933) false).map Grid.toRows)
private def box36653_8_gram175_left : Option (Grid 11) := box36653_8_gram175_leftRows.map Grid.ofRows
private theorem box36653_8_gram175_left_eq : splitChild? row36653Orientation.signs box36653_8_gram175_run0 0 0 0 5 (134972278045933) false = box36653_8_gram175_left := by decide +kernel

private def box36653_8_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_8_gram175_run0 0 0 0 5 (134972278045933) true).map Grid.toRows)
private def box36653_8_gram175_right : Option (Grid 11) := box36653_8_gram175_rightRows.map Grid.ofRows
private theorem box36653_8_gram175_right_eq : splitChild? row36653Orientation.signs box36653_8_gram175_run0 0 0 0 5 (134972278045933) true = box36653_8_gram175_right := by decide +kernel

private def box36653_8_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram175_left.bind (run row36653Orientation.signs 8 0x80535380853053a8a386a685658253808250))).map Grid.toRows)
private def box36653_8_gram176_run0 : Option (Grid 11) := box36653_8_gram176_run0Rows.map Grid.ofRows
private theorem box36653_8_gram176_run0_eq : (box36653_8_gram175_left.bind (run row36653Orientation.signs 8 0x80535380853053a8a386a685658253808250)) = box36653_8_gram176_run0 := by decide +kernel

private def box36653_8_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram176_run0.bind (run row36653Orientation.signs 1 0x8053))).map Grid.toRows)
private def box36653_8_gram176_run8 : Option (Grid 11) := box36653_8_gram176_run8Rows.map Grid.ofRows
private theorem box36653_8_gram176_run8_eq : (box36653_8_gram176_run0.bind (run row36653Orientation.signs 1 0x8053)) = box36653_8_gram176_run8 := by decide +kernel

private theorem box36653_8_gram176_run : box36653_8_gram175_left.bind (run row36653Orientation.signs 9 0x80535380853053a8a386a685658253808250) = box36653_8_gram176_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x80535380853053a8a386a685658253808250 box36653_8_gram176_run0_eq (box36653_8_gram176_run8_eq)

def box36653_8_gram176 : Tree 11 := .close 9 0x80535380853053a8a386a685658253808250
private theorem box36653_8_gram176_checked : box36653_8_gram176.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram175_left = true :=
  Tree.checkToFrom_close_eq box36653_8_gram176_run (by decide +kernel)

private def box36653_8_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_8_gram175_right.bind (run row36653Orientation.signs 6 0x80a5a083a350a085a0525380))).map Grid.toRows)
private def box36653_8_gram177_run0 : Option (Grid 11) := box36653_8_gram177_run0Rows.map Grid.ofRows
private theorem box36653_8_gram177_run0_eq : (box36653_8_gram175_right.bind (run row36653Orientation.signs 6 0x80a5a083a350a085a0525380)) = box36653_8_gram177_run0 := by decide +kernel

private theorem box36653_8_gram177_run : box36653_8_gram175_right.bind (run row36653Orientation.signs 6 0x80a5a083a350a085a0525380) = box36653_8_gram177_run0 :=
  box36653_8_gram177_run0_eq

def box36653_8_gram177 : Tree 11 := .close 6 0x80a5a083a350a085a0525380
private theorem box36653_8_gram177_checked : box36653_8_gram177.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram175_right = true :=
  Tree.checkToFrom_close_eq box36653_8_gram177_run (by decide +kernel)

def box36653_8_gram175 : Tree 11 := .split 5 0x5310a285318082508150 0 5 (134972278045933) box36653_8_gram176 box36653_8_gram177
private theorem box36653_8_gram175_checked : box36653_8_gram175.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram171_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram175_run box36653_8_gram175_left_eq box36653_8_gram175_right_eq box36653_8_gram176_checked box36653_8_gram177_checked

def box36653_8_gram171 : Tree 11 := .split 1 0xa083 5 8 (-122349429750259) box36653_8_gram172 box36653_8_gram175
private theorem box36653_8_gram171_checked : box36653_8_gram171.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram165_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram171_run box36653_8_gram171_left_eq box36653_8_gram171_right_eq box36653_8_gram172_checked box36653_8_gram175_checked

def box36653_8_gram165 : Tree 11 := .split 2 0x40512150 0 8 (71858036567557) box36653_8_gram166 box36653_8_gram171
private theorem box36653_8_gram165_checked : box36653_8_gram165.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram157_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram165_run box36653_8_gram165_left_eq box36653_8_gram165_right_eq box36653_8_gram166_checked box36653_8_gram171_checked

def box36653_8_gram157 : Tree 11 := .split 0 0x0 0 5 (122349429750258) box36653_8_gram158 box36653_8_gram165
private theorem box36653_8_gram157_checked : box36653_8_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram151_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram157_run box36653_8_gram157_left_eq box36653_8_gram157_right_eq box36653_8_gram158_checked box36653_8_gram165_checked

def box36653_8_gram151 : Tree 11 := .split 1 0xa083 5 8 (-147595126341609) box36653_8_gram152 box36653_8_gram157
private theorem box36653_8_gram151_checked : box36653_8_gram151.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram137_right = true :=
  Tree.checkToFrom_split_eq box36653_8_gram151_run box36653_8_gram151_left_eq box36653_8_gram151_right_eq box36653_8_gram152_checked box36653_8_gram157_checked

def box36653_8_gram137 : Tree 11 := .split 1 0x2150 0 8 (46612339976207) box36653_8_gram138 box36653_8_gram151
theorem box36653_8_gram137_checked : box36653_8_gram137.checkToFrom row36653Orientation.signs (fun _ => false) box36653_8_gram136_left = true :=
  Tree.checkToFrom_split_eq box36653_8_gram137_run box36653_8_gram137_left_eq box36653_8_gram137_right_eq box36653_8_gram138_checked box36653_8_gram151_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
