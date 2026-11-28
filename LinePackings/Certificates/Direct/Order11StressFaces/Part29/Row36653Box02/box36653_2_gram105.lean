module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box02.Bounds

/-! # Gram checks for row 36653 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram104_left.bind (run row36653Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box36653_2_gram105_run0 : Option (Grid 11) := box36653_2_gram105_run0Rows.map Grid.ofRows
private theorem box36653_2_gram105_run0_eq : (box36653_2_gram104_left.bind (run row36653Orientation.signs 2 0xa0512150)) = box36653_2_gram105_run0 := by decide +kernel

private theorem box36653_2_gram105_run : box36653_2_gram104_left.bind (run row36653Orientation.signs 2 0xa0512150) = box36653_2_gram105_run0 :=
  box36653_2_gram105_run0_eq

private def box36653_2_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram105_run0 0 0 0 8 (40569534647557) false).map Grid.toRows)
private def box36653_2_gram105_left : Option (Grid 11) := box36653_2_gram105_leftRows.map Grid.ofRows
private theorem box36653_2_gram105_left_eq : splitChild? row36653Orientation.signs box36653_2_gram105_run0 0 0 0 8 (40569534647557) false = box36653_2_gram105_left := by decide +kernel

private def box36653_2_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram105_run0 0 0 0 8 (40569534647557) true).map Grid.toRows)
private def box36653_2_gram105_right : Option (Grid 11) := box36653_2_gram105_rightRows.map Grid.ofRows
private theorem box36653_2_gram105_right_eq : splitChild? row36653Orientation.signs box36653_2_gram105_run0 0 0 0 8 (40569534647557) true = box36653_2_gram105_right := by decide +kernel

private def box36653_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram105_left.bind (run row36653Orientation.signs 3 0x6032a0836083))).map Grid.toRows)
private def box36653_2_gram106_run0 : Option (Grid 11) := box36653_2_gram106_run0Rows.map Grid.ofRows
private theorem box36653_2_gram106_run0_eq : (box36653_2_gram105_left.bind (run row36653Orientation.signs 3 0x6032a0836083)) = box36653_2_gram106_run0 := by decide +kernel

private theorem box36653_2_gram106_run : box36653_2_gram105_left.bind (run row36653Orientation.signs 3 0x6032a0836083) = box36653_2_gram106_run0 :=
  box36653_2_gram106_run0_eq

private def box36653_2_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram106_run0 0 0 5 8 (-143861397634744) false).map Grid.toRows)
private def box36653_2_gram106_left : Option (Grid 11) := box36653_2_gram106_leftRows.map Grid.ofRows
private theorem box36653_2_gram106_left_eq : splitChild? row36653Orientation.signs box36653_2_gram106_run0 0 0 5 8 (-143861397634744) false = box36653_2_gram106_left := by decide +kernel

private def box36653_2_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram106_run0 0 0 5 8 (-143861397634744) true).map Grid.toRows)
private def box36653_2_gram106_right : Option (Grid 11) := box36653_2_gram106_rightRows.map Grid.ofRows
private theorem box36653_2_gram106_right_eq : splitChild? row36653Orientation.signs box36653_2_gram106_run0 0 0 5 8 (-143861397634744) true = box36653_2_gram106_right := by decide +kernel

private def box36653_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram106_left.bind (run row36653Orientation.signs 8 0x1042425140512150541050a842a640a6428680a5a06364a0a680a065a052a6806520a685a285a08380636052821065a881a5))).map Grid.toRows)
private def box36653_2_gram107_run0 : Option (Grid 11) := box36653_2_gram107_run0Rows.map Grid.ofRows
private theorem box36653_2_gram107_run0_eq : (box36653_2_gram106_left.bind (run row36653Orientation.signs 8 0x1042425140512150541050a842a640a6428680a5a06364a0a680a065a052a6806520a685a285a08380636052821065a881a5)) = box36653_2_gram107_run0 := by decide +kernel

private def box36653_2_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram107_run0.bind (run row36653Orientation.signs 8 0x1042425140512150541050a842a640a6428680a5a06364a0a680a065a052a6806520))).map Grid.toRows)
private def box36653_2_gram107_run8 : Option (Grid 11) := box36653_2_gram107_run8Rows.map Grid.ofRows
private theorem box36653_2_gram107_run8_eq : (box36653_2_gram107_run0.bind (run row36653Orientation.signs 8 0x1042425140512150541050a842a640a6428680a5a06364a0a680a065a052a6806520)) = box36653_2_gram107_run8 := by decide +kernel

private def box36653_2_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram107_run8.bind (run row36653Orientation.signs 8 0x1042425140512150541050a842a640a64286))).map Grid.toRows)
private def box36653_2_gram107_run16 : Option (Grid 11) := box36653_2_gram107_run16Rows.map Grid.ofRows
private theorem box36653_2_gram107_run16_eq : (box36653_2_gram107_run8.bind (run row36653Orientation.signs 8 0x1042425140512150541050a842a640a64286)) = box36653_2_gram107_run16 := by decide +kernel

private def box36653_2_gram107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram107_run16.bind (run row36653Orientation.signs 1 0x1042))).map Grid.toRows)
private def box36653_2_gram107_run24 : Option (Grid 11) := box36653_2_gram107_run24Rows.map Grid.ofRows
private theorem box36653_2_gram107_run24_eq : (box36653_2_gram107_run16.bind (run row36653Orientation.signs 1 0x1042)) = box36653_2_gram107_run24 := by decide +kernel

private theorem box36653_2_gram107_run : box36653_2_gram106_left.bind (run row36653Orientation.signs 25 0x1042425140512150541050a842a640a6428680a5a06364a0a680a065a052a6806520a685a285a08380636052821065a881a5) = box36653_2_gram107_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x1042425140512150541050a842a640a6428680a5a06364a0a680a065a052a6806520a685a285a08380636052821065a881a5 box36653_2_gram107_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x1042425140512150541050a842a640a6428680a5a06364a0a680a065a052a6806520 box36653_2_gram107_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x1042425140512150541050a842a640a64286 box36653_2_gram107_run16_eq (box36653_2_gram107_run24_eq)))

def box36653_2_gram107 : Tree 11 := .close 25 0x1042425140512150541050a842a640a6428680a5a06364a0a680a065a052a6806520a685a285a08380636052821065a881a5
private theorem box36653_2_gram107_checked : box36653_2_gram107.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram106_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram107_run (by decide +kernel)

private def box36653_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram106_right.bind (run row36653Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box36653_2_gram108_run0 : Option (Grid 11) := box36653_2_gram108_run0Rows.map Grid.ofRows
private theorem box36653_2_gram108_run0_eq : (box36653_2_gram106_right.bind (run row36653Orientation.signs 2 0x53a8a285)) = box36653_2_gram108_run0 := by decide +kernel

private theorem box36653_2_gram108_run : box36653_2_gram106_right.bind (run row36653Orientation.signs 2 0x53a8a285) = box36653_2_gram108_run0 :=
  box36653_2_gram108_run0_eq

private def box36653_2_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram108_run0 0 0 0 5 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram108_left : Option (Grid 11) := box36653_2_gram108_leftRows.map Grid.ofRows
private theorem box36653_2_gram108_left_eq : splitChild? row36653Orientation.signs box36653_2_gram108_run0 0 0 0 5 (118038431887946) false = box36653_2_gram108_left := by decide +kernel

private def box36653_2_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram108_run0 0 0 0 5 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram108_right : Option (Grid 11) := box36653_2_gram108_rightRows.map Grid.ofRows
private theorem box36653_2_gram108_right_eq : splitChild? row36653Orientation.signs box36653_2_gram108_run0 0 0 0 5 (118038431887946) true = box36653_2_gram108_right := by decide +kernel

private def box36653_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram108_left.bind (run row36653Orientation.signs 8 0x85a6a685a65365325310321053a8a365316561846532325064a853a8a6856532a38065205320612031203210a0856085a052318081502150))).map Grid.toRows)
private def box36653_2_gram109_run0 : Option (Grid 11) := box36653_2_gram109_run0Rows.map Grid.ofRows
private theorem box36653_2_gram109_run0_eq : (box36653_2_gram108_left.bind (run row36653Orientation.signs 8 0x85a6a685a65365325310321053a8a365316561846532325064a853a8a6856532a38065205320612031203210a0856085a052318081502150)) = box36653_2_gram109_run0 := by decide +kernel

private def box36653_2_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram109_run0.bind (run row36653Orientation.signs 8 0x85a6a685a65365325310321053a8a365316561846532325064a853a8a6856532a380652053206120))).map Grid.toRows)
private def box36653_2_gram109_run8 : Option (Grid 11) := box36653_2_gram109_run8Rows.map Grid.ofRows
private theorem box36653_2_gram109_run8_eq : (box36653_2_gram109_run0.bind (run row36653Orientation.signs 8 0x85a6a685a65365325310321053a8a365316561846532325064a853a8a6856532a380652053206120)) = box36653_2_gram109_run8 := by decide +kernel

private def box36653_2_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram109_run8.bind (run row36653Orientation.signs 8 0x85a6a685a65365325310321053a8a3653165618465323250))).map Grid.toRows)
private def box36653_2_gram109_run16 : Option (Grid 11) := box36653_2_gram109_run16Rows.map Grid.ofRows
private theorem box36653_2_gram109_run16_eq : (box36653_2_gram109_run8.bind (run row36653Orientation.signs 8 0x85a6a685a65365325310321053a8a3653165618465323250)) = box36653_2_gram109_run16 := by decide +kernel

private def box36653_2_gram109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram109_run16.bind (run row36653Orientation.signs 4 0x85a6a685a6536532))).map Grid.toRows)
private def box36653_2_gram109_run24 : Option (Grid 11) := box36653_2_gram109_run24Rows.map Grid.ofRows
private theorem box36653_2_gram109_run24_eq : (box36653_2_gram109_run16.bind (run row36653Orientation.signs 4 0x85a6a685a6536532)) = box36653_2_gram109_run24 := by decide +kernel

private theorem box36653_2_gram109_run : box36653_2_gram108_left.bind (run row36653Orientation.signs 28 0x85a6a685a65365325310321053a8a365316561846532325064a853a8a6856532a38065205320612031203210a0856085a052318081502150) = box36653_2_gram109_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x85a6a685a65365325310321053a8a365316561846532325064a853a8a6856532a38065205320612031203210a0856085a052318081502150 box36653_2_gram109_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x85a6a685a65365325310321053a8a365316561846532325064a853a8a6856532a380652053206120 box36653_2_gram109_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x85a6a685a65365325310321053a8a3653165618465323250 box36653_2_gram109_run16_eq (box36653_2_gram109_run24_eq)))

def box36653_2_gram109 : Tree 11 := .close 28 0x85a6a685a65365325310321053a8a365316561846532325064a853a8a6856532a38065205320612031203210a0856085a052318081502150
private theorem box36653_2_gram109_checked : box36653_2_gram109.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram108_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram109_run (by decide +kernel)

private def box36653_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram108_right.bind (run row36653Orientation.signs 8 0xa64242a1a641a241612042104286a685a1656184a263645360536532325053a8a685a365653261326032325053a8a365653253a854a1a380a180a085a0526120a286a685658282505310821032104051318081502150))).map Grid.toRows)
private def box36653_2_gram110_run0 : Option (Grid 11) := box36653_2_gram110_run0Rows.map Grid.ofRows
private theorem box36653_2_gram110_run0_eq : (box36653_2_gram108_right.bind (run row36653Orientation.signs 8 0xa64242a1a641a241612042104286a685a1656184a263645360536532325053a8a685a365653261326032325053a8a365653253a854a1a380a180a085a0526120a286a685658282505310821032104051318081502150)) = box36653_2_gram110_run0 := by decide +kernel

private def box36653_2_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram110_run0.bind (run row36653Orientation.signs 8 0xa64242a1a641a241612042104286a685a1656184a263645360536532325053a8a685a365653261326032325053a8a365653253a854a1a380a180a085a0526120a286a6856582))).map Grid.toRows)
private def box36653_2_gram110_run8 : Option (Grid 11) := box36653_2_gram110_run8Rows.map Grid.ofRows
private theorem box36653_2_gram110_run8_eq : (box36653_2_gram110_run0.bind (run row36653Orientation.signs 8 0xa64242a1a641a241612042104286a685a1656184a263645360536532325053a8a685a365653261326032325053a8a365653253a854a1a380a180a085a0526120a286a6856582)) = box36653_2_gram110_run8 := by decide +kernel

private def box36653_2_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram110_run8.bind (run row36653Orientation.signs 8 0xa64242a1a641a241612042104286a685a1656184a263645360536532325053a8a685a365653261326032325053a8a365653253a854a1))).map Grid.toRows)
private def box36653_2_gram110_run16 : Option (Grid 11) := box36653_2_gram110_run16Rows.map Grid.ofRows
private theorem box36653_2_gram110_run16_eq : (box36653_2_gram110_run8.bind (run row36653Orientation.signs 8 0xa64242a1a641a241612042104286a685a1656184a263645360536532325053a8a685a365653261326032325053a8a365653253a854a1)) = box36653_2_gram110_run16 := by decide +kernel

private def box36653_2_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram110_run16.bind (run row36653Orientation.signs 8 0xa64242a1a641a241612042104286a685a1656184a263645360536532325053a8a685a3656532))).map Grid.toRows)
private def box36653_2_gram110_run24 : Option (Grid 11) := box36653_2_gram110_run24Rows.map Grid.ofRows
private theorem box36653_2_gram110_run24_eq : (box36653_2_gram110_run16.bind (run row36653Orientation.signs 8 0xa64242a1a641a241612042104286a685a1656184a263645360536532325053a8a685a3656532)) = box36653_2_gram110_run24 := by decide +kernel

private def box36653_2_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram110_run24.bind (run row36653Orientation.signs 8 0xa64242a1a641a241612042104286a685a1656184a263))).map Grid.toRows)
private def box36653_2_gram110_run32 : Option (Grid 11) := box36653_2_gram110_run32Rows.map Grid.ofRows
private theorem box36653_2_gram110_run32_eq : (box36653_2_gram110_run24.bind (run row36653Orientation.signs 8 0xa64242a1a641a241612042104286a685a1656184a263)) = box36653_2_gram110_run32 := by decide +kernel

private def box36653_2_gram110_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram110_run32.bind (run row36653Orientation.signs 3 0xa64242a1a641))).map Grid.toRows)
private def box36653_2_gram110_run40 : Option (Grid 11) := box36653_2_gram110_run40Rows.map Grid.ofRows
private theorem box36653_2_gram110_run40_eq : (box36653_2_gram110_run32.bind (run row36653Orientation.signs 3 0xa64242a1a641)) = box36653_2_gram110_run40 := by decide +kernel

private theorem box36653_2_gram110_run : box36653_2_gram108_right.bind (run row36653Orientation.signs 43 0xa64242a1a641a241612042104286a685a1656184a263645360536532325053a8a685a365653261326032325053a8a365653253a854a1a380a180a085a0526120a286a685658282505310821032104051318081502150) = box36653_2_gram110_run40 :=
  run_from_eq row36653Orientation.signs 8 35 0xa64242a1a641a241612042104286a685a1656184a263645360536532325053a8a685a365653261326032325053a8a365653253a854a1a380a180a085a0526120a286a685658282505310821032104051318081502150 box36653_2_gram110_run0_eq (run_from_eq row36653Orientation.signs 8 27 0xa64242a1a641a241612042104286a685a1656184a263645360536532325053a8a685a365653261326032325053a8a365653253a854a1a380a180a085a0526120a286a6856582 box36653_2_gram110_run8_eq (run_from_eq row36653Orientation.signs 8 19 0xa64242a1a641a241612042104286a685a1656184a263645360536532325053a8a685a365653261326032325053a8a365653253a854a1 box36653_2_gram110_run16_eq (run_from_eq row36653Orientation.signs 8 11 0xa64242a1a641a241612042104286a685a1656184a263645360536532325053a8a685a3656532 box36653_2_gram110_run24_eq (run_from_eq row36653Orientation.signs 8 3 0xa64242a1a641a241612042104286a685a1656184a263 box36653_2_gram110_run32_eq (box36653_2_gram110_run40_eq)))))

def box36653_2_gram110 : Tree 11 := .close 43 0xa64242a1a641a241612042104286a685a1656184a263645360536532325053a8a685a365653261326032325053a8a365653253a854a1a380a180a085a0526120a286a685658282505310821032104051318081502150
private theorem box36653_2_gram110_checked : box36653_2_gram110.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram108_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram110_run (by decide +kernel)

def box36653_2_gram108 : Tree 11 := .split 2 0x53a8a285 0 5 (118038431887946) box36653_2_gram109 box36653_2_gram110
private theorem box36653_2_gram108_checked : box36653_2_gram108.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram106_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram108_run box36653_2_gram108_left_eq box36653_2_gram108_right_eq box36653_2_gram109_checked box36653_2_gram110_checked

def box36653_2_gram106 : Tree 11 := .split 3 0x6032a0836083 5 8 (-143861397634744) box36653_2_gram107 box36653_2_gram108
private theorem box36653_2_gram106_checked : box36653_2_gram106.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram105_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram106_run box36653_2_gram106_left_eq box36653_2_gram106_right_eq box36653_2_gram107_checked box36653_2_gram108_checked

private theorem box36653_2_gram111_run : box36653_2_gram105_right.bind (run row36653Orientation.signs 0 0x0) = box36653_2_gram105_right :=
  run_from_zero row36653Orientation.signs 0 box36653_2_gram105_right

private def box36653_2_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram105_right 0 0 5 8 (-143861397634744) false).map Grid.toRows)
private def box36653_2_gram111_left : Option (Grid 11) := box36653_2_gram111_leftRows.map Grid.ofRows
private theorem box36653_2_gram111_left_eq : splitChild? row36653Orientation.signs box36653_2_gram105_right 0 0 5 8 (-143861397634744) false = box36653_2_gram111_left := by decide +kernel

private def box36653_2_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram105_right 0 0 5 8 (-143861397634744) true).map Grid.toRows)
private def box36653_2_gram111_right : Option (Grid 11) := box36653_2_gram111_rightRows.map Grid.ofRows
private theorem box36653_2_gram111_right_eq : splitChild? row36653Orientation.signs box36653_2_gram105_right 0 0 5 8 (-143861397634744) true = box36653_2_gram111_right := by decide +kernel

private def box36653_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram111_left.bind (run row36653Orientation.signs 8 0x53a864a0a360a083a360a083a052a685a28560523180821065a854a881a5))).map Grid.toRows)
private def box36653_2_gram112_run0 : Option (Grid 11) := box36653_2_gram112_run0Rows.map Grid.ofRows
private theorem box36653_2_gram112_run0_eq : (box36653_2_gram111_left.bind (run row36653Orientation.signs 8 0x53a864a0a360a083a360a083a052a685a28560523180821065a854a881a5)) = box36653_2_gram112_run0 := by decide +kernel

private def box36653_2_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram112_run0.bind (run row36653Orientation.signs 7 0x53a864a0a360a083a360a083a052))).map Grid.toRows)
private def box36653_2_gram112_run8 : Option (Grid 11) := box36653_2_gram112_run8Rows.map Grid.ofRows
private theorem box36653_2_gram112_run8_eq : (box36653_2_gram112_run0.bind (run row36653Orientation.signs 7 0x53a864a0a360a083a360a083a052)) = box36653_2_gram112_run8 := by decide +kernel

private theorem box36653_2_gram112_run : box36653_2_gram111_left.bind (run row36653Orientation.signs 15 0x53a864a0a360a083a360a083a052a685a28560523180821065a854a881a5) = box36653_2_gram112_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x53a864a0a360a083a360a083a052a685a28560523180821065a854a881a5 box36653_2_gram112_run0_eq (box36653_2_gram112_run8_eq)

private def box36653_2_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram112_run8 0 0 0 5 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram112_left : Option (Grid 11) := box36653_2_gram112_leftRows.map Grid.ofRows
private theorem box36653_2_gram112_left_eq : splitChild? row36653Orientation.signs box36653_2_gram112_run8 0 0 0 5 (118038431887946) false = box36653_2_gram112_left := by decide +kernel

private def box36653_2_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram112_run8 0 0 0 5 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram112_right : Option (Grid 11) := box36653_2_gram112_rightRows.map Grid.ofRows
private theorem box36653_2_gram112_right_eq : splitChild? row36653Orientation.signs box36653_2_gram112_run8 0 0 0 5 (118038431887946) true = box36653_2_gram112_right := by decide +kernel

private def box36653_2_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram112_left.bind (run row36653Orientation.signs 8 0xa054a083a360a45054104086a0526052405165305310))).map Grid.toRows)
private def box36653_2_gram113_run0 : Option (Grid 11) := box36653_2_gram113_run0Rows.map Grid.ofRows
private theorem box36653_2_gram113_run0_eq : (box36653_2_gram112_left.bind (run row36653Orientation.signs 8 0xa054a083a360a45054104086a0526052405165305310)) = box36653_2_gram113_run0 := by decide +kernel

private def box36653_2_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram113_run0.bind (run row36653Orientation.signs 3 0xa054a083a360))).map Grid.toRows)
private def box36653_2_gram113_run8 : Option (Grid 11) := box36653_2_gram113_run8Rows.map Grid.ofRows
private theorem box36653_2_gram113_run8_eq : (box36653_2_gram113_run0.bind (run row36653Orientation.signs 3 0xa054a083a360)) = box36653_2_gram113_run8 := by decide +kernel

private theorem box36653_2_gram113_run : box36653_2_gram112_left.bind (run row36653Orientation.signs 11 0xa054a083a360a45054104086a0526052405165305310) = box36653_2_gram113_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa054a083a360a45054104086a0526052405165305310 box36653_2_gram113_run0_eq (box36653_2_gram113_run8_eq)

def box36653_2_gram113 : Tree 11 := .close 11 0xa054a083a360a45054104086a0526052405165305310
private theorem box36653_2_gram113_checked : box36653_2_gram113.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram112_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram113_run (by decide +kernel)

private def box36653_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram112_right.bind (run row36653Orientation.signs 8 0xa054a0835041a360a45054104086a685a08364a0a360652060524051))).map Grid.toRows)
private def box36653_2_gram114_run0 : Option (Grid 11) := box36653_2_gram114_run0Rows.map Grid.ofRows
private theorem box36653_2_gram114_run0_eq : (box36653_2_gram112_right.bind (run row36653Orientation.signs 8 0xa054a0835041a360a45054104086a685a08364a0a360652060524051)) = box36653_2_gram114_run0 := by decide +kernel

private def box36653_2_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram114_run0.bind (run row36653Orientation.signs 6 0xa054a0835041a360a4505410))).map Grid.toRows)
private def box36653_2_gram114_run8 : Option (Grid 11) := box36653_2_gram114_run8Rows.map Grid.ofRows
private theorem box36653_2_gram114_run8_eq : (box36653_2_gram114_run0.bind (run row36653Orientation.signs 6 0xa054a0835041a360a4505410)) = box36653_2_gram114_run8 := by decide +kernel

private theorem box36653_2_gram114_run : box36653_2_gram112_right.bind (run row36653Orientation.signs 14 0xa054a0835041a360a45054104086a685a08364a0a360652060524051) = box36653_2_gram114_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa054a0835041a360a45054104086a685a08364a0a360652060524051 box36653_2_gram114_run0_eq (box36653_2_gram114_run8_eq)

def box36653_2_gram114 : Tree 11 := .close 14 0xa054a0835041a360a45054104086a685a08364a0a360652060524051
private theorem box36653_2_gram114_checked : box36653_2_gram114.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram112_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram114_run (by decide +kernel)

def box36653_2_gram112 : Tree 11 := .split 15 0x53a864a0a360a083a360a083a052a685a28560523180821065a854a881a5 0 5 (118038431887946) box36653_2_gram113 box36653_2_gram114
private theorem box36653_2_gram112_checked : box36653_2_gram112.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram111_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram112_run box36653_2_gram112_left_eq box36653_2_gram112_right_eq box36653_2_gram113_checked box36653_2_gram114_checked

private def box36653_2_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram111_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_2_gram115_run0 : Option (Grid 11) := box36653_2_gram115_run0Rows.map Grid.ofRows
private theorem box36653_2_gram115_run0_eq : (box36653_2_gram111_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_2_gram115_run0 := by decide +kernel

private theorem box36653_2_gram115_run : box36653_2_gram111_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_2_gram115_run0 :=
  box36653_2_gram115_run0_eq

private def box36653_2_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram115_run0 0 0 0 5 (118038431887946) false).map Grid.toRows)
private def box36653_2_gram115_left : Option (Grid 11) := box36653_2_gram115_leftRows.map Grid.ofRows
private theorem box36653_2_gram115_left_eq : splitChild? row36653Orientation.signs box36653_2_gram115_run0 0 0 0 5 (118038431887946) false = box36653_2_gram115_left := by decide +kernel

private def box36653_2_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram115_run0 0 0 0 5 (118038431887946) true).map Grid.toRows)
private def box36653_2_gram115_right : Option (Grid 11) := box36653_2_gram115_rightRows.map Grid.ofRows
private theorem box36653_2_gram115_right_eq : splitChild? row36653Orientation.signs box36653_2_gram115_run0 0 0 0 5 (118038431887946) true = box36653_2_gram115_right := by decide +kernel

private def box36653_2_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram115_left.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_2_gram116_run0 : Option (Grid 11) := box36653_2_gram116_run0Rows.map Grid.ofRows
private theorem box36653_2_gram116_run0_eq : (box36653_2_gram115_left.bind (run row36653Orientation.signs 1 0xa052)) = box36653_2_gram116_run0 := by decide +kernel

private theorem box36653_2_gram116_run : box36653_2_gram115_left.bind (run row36653Orientation.signs 1 0xa052) = box36653_2_gram116_run0 :=
  box36653_2_gram116_run0_eq

private def box36653_2_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram116_run0 0 0 0 8 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram116_left : Option (Grid 11) := box36653_2_gram116_leftRows.map Grid.ofRows
private theorem box36653_2_gram116_left_eq : splitChild? row36653Orientation.signs box36653_2_gram116_run0 0 0 0 8 (66392500394353) false = box36653_2_gram116_left := by decide +kernel

private def box36653_2_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram116_run0 0 0 0 8 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram116_right : Option (Grid 11) := box36653_2_gram116_rightRows.map Grid.ofRows
private theorem box36653_2_gram116_right_eq : splitChild? row36653Orientation.signs box36653_2_gram116_run0 0 0 0 8 (66392500394353) true = box36653_2_gram116_right := by decide +kernel

private def box36653_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram116_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_2_gram117_run0 : Option (Grid 11) := box36653_2_gram117_run0Rows.map Grid.ofRows
private theorem box36653_2_gram117_run0_eq : (box36653_2_gram116_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_2_gram117_run0 := by decide +kernel

private theorem box36653_2_gram117_run : box36653_2_gram116_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_2_gram117_run0 :=
  box36653_2_gram117_run0_eq

private def box36653_2_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram117_run0 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram117_left : Option (Grid 11) := box36653_2_gram117_leftRows.map Grid.ofRows
private theorem box36653_2_gram117_left_eq : splitChild? row36653Orientation.signs box36653_2_gram117_run0 0 0 5 8 (-118038431887948) false = box36653_2_gram117_left := by decide +kernel

private def box36653_2_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram117_run0 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram117_right : Option (Grid 11) := box36653_2_gram117_rightRows.map Grid.ofRows
private theorem box36653_2_gram117_right_eq : splitChild? row36653Orientation.signs box36653_2_gram117_run0 0 0 5 8 (-118038431887948) true = box36653_2_gram117_right := by decide +kernel

private def box36653_2_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram117_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_2_gram118_run0 : Option (Grid 11) := box36653_2_gram118_run0Rows.map Grid.ofRows
private theorem box36653_2_gram118_run0_eq : (box36653_2_gram117_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_2_gram118_run0 := by decide +kernel

private theorem box36653_2_gram118_run : box36653_2_gram117_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_2_gram118_run0 :=
  box36653_2_gram118_run0_eq

def box36653_2_gram118 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_2_gram118_checked : box36653_2_gram118.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram117_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram118_run (by decide +kernel)

private def box36653_2_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram117_right.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_2_gram119_run0 : Option (Grid 11) := box36653_2_gram119_run0Rows.map Grid.ofRows
private theorem box36653_2_gram119_run0_eq : (box36653_2_gram117_right.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_2_gram119_run0 := by decide +kernel

private theorem box36653_2_gram119_run : box36653_2_gram117_right.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_2_gram119_run0 :=
  box36653_2_gram119_run0_eq

def box36653_2_gram119 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_2_gram119_checked : box36653_2_gram119.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram117_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram119_run (by decide +kernel)

def box36653_2_gram117 : Tree 11 := .split 1 0xa083 5 8 (-118038431887948) box36653_2_gram118 box36653_2_gram119
private theorem box36653_2_gram117_checked : box36653_2_gram117.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram116_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram117_run box36653_2_gram117_left_eq box36653_2_gram117_right_eq box36653_2_gram118_checked box36653_2_gram119_checked

private def box36653_2_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram116_right.bind (run row36653Orientation.signs 4 0x5310a08331808150))).map Grid.toRows)
private def box36653_2_gram120_run0 : Option (Grid 11) := box36653_2_gram120_run0Rows.map Grid.ofRows
private theorem box36653_2_gram120_run0_eq : (box36653_2_gram116_right.bind (run row36653Orientation.signs 4 0x5310a08331808150)) = box36653_2_gram120_run0 := by decide +kernel

private theorem box36653_2_gram120_run : box36653_2_gram116_right.bind (run row36653Orientation.signs 4 0x5310a08331808150) = box36653_2_gram120_run0 :=
  box36653_2_gram120_run0_eq

private def box36653_2_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram120_run0 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram120_left : Option (Grid 11) := box36653_2_gram120_leftRows.map Grid.ofRows
private theorem box36653_2_gram120_left_eq : splitChild? row36653Orientation.signs box36653_2_gram120_run0 0 0 5 8 (-118038431887948) false = box36653_2_gram120_left := by decide +kernel

private def box36653_2_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram120_run0 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram120_right : Option (Grid 11) := box36653_2_gram120_rightRows.map Grid.ofRows
private theorem box36653_2_gram120_right_eq : splitChild? row36653Orientation.signs box36653_2_gram120_run0 0 0 5 8 (-118038431887948) true = box36653_2_gram120_right := by decide +kernel

private def box36653_2_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram120_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285))).map Grid.toRows)
private def box36653_2_gram121_run0 : Option (Grid 11) := box36653_2_gram121_run0Rows.map Grid.ofRows
private theorem box36653_2_gram121_run0_eq : (box36653_2_gram120_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285)) = box36653_2_gram121_run0 := by decide +kernel

private theorem box36653_2_gram121_run : box36653_2_gram120_left.bind (run row36653Orientation.signs 4 0x80a5a085a052a285) = box36653_2_gram121_run0 :=
  box36653_2_gram121_run0_eq

def box36653_2_gram121 : Tree 11 := .close 4 0x80a5a085a052a285
private theorem box36653_2_gram121_checked : box36653_2_gram121.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram120_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram121_run (by decide +kernel)

private def box36653_2_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram120_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250))).map Grid.toRows)
private def box36653_2_gram122_run0 : Option (Grid 11) := box36653_2_gram122_run0Rows.map Grid.ofRows
private theorem box36653_2_gram122_run0_eq : (box36653_2_gram120_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250)) = box36653_2_gram122_run0 := by decide +kernel

private theorem box36653_2_gram122_run : box36653_2_gram120_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250) = box36653_2_gram122_run0 :=
  box36653_2_gram122_run0_eq

def box36653_2_gram122 : Tree 11 := .close 7 0x853053a8a386a685658253808250
private theorem box36653_2_gram122_checked : box36653_2_gram122.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram120_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram122_run (by decide +kernel)

def box36653_2_gram120 : Tree 11 := .split 4 0x5310a08331808150 5 8 (-118038431887948) box36653_2_gram121 box36653_2_gram122
private theorem box36653_2_gram120_checked : box36653_2_gram120.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram116_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram120_run box36653_2_gram120_left_eq box36653_2_gram120_right_eq box36653_2_gram121_checked box36653_2_gram122_checked

def box36653_2_gram116 : Tree 11 := .split 1 0xa052 0 8 (66392500394353) box36653_2_gram117 box36653_2_gram120
private theorem box36653_2_gram116_checked : box36653_2_gram116.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram115_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram116_run box36653_2_gram116_left_eq box36653_2_gram116_right_eq box36653_2_gram117_checked box36653_2_gram120_checked

private def box36653_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram115_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_2_gram123_run0 : Option (Grid 11) := box36653_2_gram123_run0Rows.map Grid.ofRows
private theorem box36653_2_gram123_run0_eq : (box36653_2_gram115_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_2_gram123_run0 := by decide +kernel

private theorem box36653_2_gram123_run : box36653_2_gram115_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_2_gram123_run0 :=
  box36653_2_gram123_run0_eq

private def box36653_2_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram123_run0 0 0 0 8 (66392500394353) false).map Grid.toRows)
private def box36653_2_gram123_left : Option (Grid 11) := box36653_2_gram123_leftRows.map Grid.ofRows
private theorem box36653_2_gram123_left_eq : splitChild? row36653Orientation.signs box36653_2_gram123_run0 0 0 0 8 (66392500394353) false = box36653_2_gram123_left := by decide +kernel

private def box36653_2_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram123_run0 0 0 0 8 (66392500394353) true).map Grid.toRows)
private def box36653_2_gram123_right : Option (Grid 11) := box36653_2_gram123_rightRows.map Grid.ofRows
private theorem box36653_2_gram123_right_eq : splitChild? row36653Orientation.signs box36653_2_gram123_run0 0 0 0 8 (66392500394353) true = box36653_2_gram123_right := by decide +kernel

private def box36653_2_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram123_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_2_gram124_run0 : Option (Grid 11) := box36653_2_gram124_run0Rows.map Grid.ofRows
private theorem box36653_2_gram124_run0_eq : (box36653_2_gram123_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_2_gram124_run0 := by decide +kernel

private theorem box36653_2_gram124_run : box36653_2_gram123_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_2_gram124_run0 :=
  box36653_2_gram124_run0_eq

private def box36653_2_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram124_run0 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram124_left : Option (Grid 11) := box36653_2_gram124_leftRows.map Grid.ofRows
private theorem box36653_2_gram124_left_eq : splitChild? row36653Orientation.signs box36653_2_gram124_run0 0 0 5 8 (-118038431887948) false = box36653_2_gram124_left := by decide +kernel

private def box36653_2_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram124_run0 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram124_right : Option (Grid 11) := box36653_2_gram124_rightRows.map Grid.ofRows
private theorem box36653_2_gram124_right_eq : splitChild? row36653Orientation.signs box36653_2_gram124_run0 0 0 5 8 (-118038431887948) true = box36653_2_gram124_right := by decide +kernel

private def box36653_2_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram124_left.bind (run row36653Orientation.signs 8 0x80a5a085a065a083a052605265a8a386a68565828250))).map Grid.toRows)
private def box36653_2_gram125_run0 : Option (Grid 11) := box36653_2_gram125_run0Rows.map Grid.ofRows
private theorem box36653_2_gram125_run0_eq : (box36653_2_gram124_left.bind (run row36653Orientation.signs 8 0x80a5a085a065a083a052605265a8a386a68565828250)) = box36653_2_gram125_run0 := by decide +kernel

private def box36653_2_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram125_run0.bind (run row36653Orientation.signs 3 0x80a5a085a065))).map Grid.toRows)
private def box36653_2_gram125_run8 : Option (Grid 11) := box36653_2_gram125_run8Rows.map Grid.ofRows
private theorem box36653_2_gram125_run8_eq : (box36653_2_gram125_run0.bind (run row36653Orientation.signs 3 0x80a5a085a065)) = box36653_2_gram125_run8 := by decide +kernel

private theorem box36653_2_gram125_run : box36653_2_gram124_left.bind (run row36653Orientation.signs 11 0x80a5a085a065a083a052605265a8a386a68565828250) = box36653_2_gram125_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a085a065a083a052605265a8a386a68565828250 box36653_2_gram125_run0_eq (box36653_2_gram125_run8_eq)

def box36653_2_gram125 : Tree 11 := .close 11 0x80a5a085a065a083a052605265a8a386a68565828250
private theorem box36653_2_gram125_checked : box36653_2_gram125.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram124_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram125_run (by decide +kernel)

private def box36653_2_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram124_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250))).map Grid.toRows)
private def box36653_2_gram126_run0 : Option (Grid 11) := box36653_2_gram126_run0Rows.map Grid.ofRows
private theorem box36653_2_gram126_run0_eq : (box36653_2_gram124_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250)) = box36653_2_gram126_run0 := by decide +kernel

private theorem box36653_2_gram126_run : box36653_2_gram124_right.bind (run row36653Orientation.signs 7 0x853053a8a386a685658253808250) = box36653_2_gram126_run0 :=
  box36653_2_gram126_run0_eq

def box36653_2_gram126 : Tree 11 := .close 7 0x853053a8a386a685658253808250
private theorem box36653_2_gram126_checked : box36653_2_gram126.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram124_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram126_run (by decide +kernel)

def box36653_2_gram124 : Tree 11 := .split 3 0x531031808150 5 8 (-118038431887948) box36653_2_gram125 box36653_2_gram126
private theorem box36653_2_gram124_checked : box36653_2_gram124.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram123_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram124_run box36653_2_gram124_left_eq box36653_2_gram124_right_eq box36653_2_gram125_checked box36653_2_gram126_checked

private def box36653_2_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram123_right.bind (run row36653Orientation.signs 2 0xa0834380))).map Grid.toRows)
private def box36653_2_gram127_run0 : Option (Grid 11) := box36653_2_gram127_run0Rows.map Grid.ofRows
private theorem box36653_2_gram127_run0_eq : (box36653_2_gram123_right.bind (run row36653Orientation.signs 2 0xa0834380)) = box36653_2_gram127_run0 := by decide +kernel

private theorem box36653_2_gram127_run : box36653_2_gram123_right.bind (run row36653Orientation.signs 2 0xa0834380) = box36653_2_gram127_run0 :=
  box36653_2_gram127_run0_eq

private def box36653_2_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram127_run0 0 0 5 8 (-118038431887948) false).map Grid.toRows)
private def box36653_2_gram127_left : Option (Grid 11) := box36653_2_gram127_leftRows.map Grid.ofRows
private theorem box36653_2_gram127_left_eq : splitChild? row36653Orientation.signs box36653_2_gram127_run0 0 0 5 8 (-118038431887948) false = box36653_2_gram127_left := by decide +kernel

private def box36653_2_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_2_gram127_run0 0 0 5 8 (-118038431887948) true).map Grid.toRows)
private def box36653_2_gram127_right : Option (Grid 11) := box36653_2_gram127_rightRows.map Grid.ofRows
private theorem box36653_2_gram127_right_eq : splitChild? row36653Orientation.signs box36653_2_gram127_run0 0 0 5 8 (-118038431887948) true = box36653_2_gram127_right := by decide +kernel

private def box36653_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram127_left.bind (run row36653Orientation.signs 8 0x8064406360524361648043806180316064306120651040a6a68560526510618464a0a6856152a052605265a8a2858150))).map Grid.toRows)
private def box36653_2_gram128_run0 : Option (Grid 11) := box36653_2_gram128_run0Rows.map Grid.ofRows
private theorem box36653_2_gram128_run0_eq : (box36653_2_gram127_left.bind (run row36653Orientation.signs 8 0x8064406360524361648043806180316064306120651040a6a68560526510618464a0a6856152a052605265a8a2858150)) = box36653_2_gram128_run0 := by decide +kernel

private def box36653_2_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram128_run0.bind (run row36653Orientation.signs 8 0x8064406360524361648043806180316064306120651040a6a685605265106184))).map Grid.toRows)
private def box36653_2_gram128_run8 : Option (Grid 11) := box36653_2_gram128_run8Rows.map Grid.ofRows
private theorem box36653_2_gram128_run8_eq : (box36653_2_gram128_run0.bind (run row36653Orientation.signs 8 0x8064406360524361648043806180316064306120651040a6a685605265106184)) = box36653_2_gram128_run8 := by decide +kernel

private def box36653_2_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram128_run8.bind (run row36653Orientation.signs 8 0x80644063605243616480438061803160))).map Grid.toRows)
private def box36653_2_gram128_run16 : Option (Grid 11) := box36653_2_gram128_run16Rows.map Grid.ofRows
private theorem box36653_2_gram128_run16_eq : (box36653_2_gram128_run8.bind (run row36653Orientation.signs 8 0x80644063605243616480438061803160)) = box36653_2_gram128_run16 := by decide +kernel

private theorem box36653_2_gram128_run : box36653_2_gram127_left.bind (run row36653Orientation.signs 24 0x8064406360524361648043806180316064306120651040a6a68560526510618464a0a6856152a052605265a8a2858150) = box36653_2_gram128_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x8064406360524361648043806180316064306120651040a6a68560526510618464a0a6856152a052605265a8a2858150 box36653_2_gram128_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x8064406360524361648043806180316064306120651040a6a685605265106184 box36653_2_gram128_run8_eq (box36653_2_gram128_run16_eq))

def box36653_2_gram128 : Tree 11 := .close 24 0x8064406360524361648043806180316064306120651040a6a68560526510618464a0a6856152a052605265a8a2858150
private theorem box36653_2_gram128_checked : box36653_2_gram128.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram127_left = true :=
  Tree.checkToFrom_close_eq box36653_2_gram128_run (by decide +kernel)

private def box36653_2_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram127_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150))).map Grid.toRows)
private def box36653_2_gram129_run0 : Option (Grid 11) := box36653_2_gram129_run0Rows.map Grid.ofRows
private theorem box36653_2_gram129_run0_eq : (box36653_2_gram127_right.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a05253805310a285318082508150)) = box36653_2_gram129_run0 := by decide +kernel

private def box36653_2_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_2_gram129_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_2_gram129_run8 : Option (Grid 11) := box36653_2_gram129_run8Rows.map Grid.ofRows
private theorem box36653_2_gram129_run8_eq : (box36653_2_gram129_run0.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_2_gram129_run8 := by decide +kernel

private theorem box36653_2_gram129_run : box36653_2_gram127_right.bind (run row36653Orientation.signs 11 0x80a5a083a350a085a05253805310a285318082508150) = box36653_2_gram129_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a350a085a05253805310a285318082508150 box36653_2_gram129_run0_eq (box36653_2_gram129_run8_eq)

def box36653_2_gram129 : Tree 11 := .close 11 0x80a5a083a350a085a05253805310a285318082508150
private theorem box36653_2_gram129_checked : box36653_2_gram129.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram127_right = true :=
  Tree.checkToFrom_close_eq box36653_2_gram129_run (by decide +kernel)

def box36653_2_gram127 : Tree 11 := .split 2 0xa0834380 5 8 (-118038431887948) box36653_2_gram128 box36653_2_gram129
private theorem box36653_2_gram127_checked : box36653_2_gram127.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram123_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram127_run box36653_2_gram127_left_eq box36653_2_gram127_right_eq box36653_2_gram128_checked box36653_2_gram129_checked

def box36653_2_gram123 : Tree 11 := .split 2 0x40512150 0 8 (66392500394353) box36653_2_gram124 box36653_2_gram127
private theorem box36653_2_gram123_checked : box36653_2_gram123.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram115_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram123_run box36653_2_gram123_left_eq box36653_2_gram123_right_eq box36653_2_gram124_checked box36653_2_gram127_checked

def box36653_2_gram115 : Tree 11 := .split 1 0xa285 0 5 (118038431887946) box36653_2_gram116 box36653_2_gram123
private theorem box36653_2_gram115_checked : box36653_2_gram115.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram111_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram115_run box36653_2_gram115_left_eq box36653_2_gram115_right_eq box36653_2_gram116_checked box36653_2_gram123_checked

def box36653_2_gram111 : Tree 11 := .split 0 0x0 5 8 (-143861397634744) box36653_2_gram112 box36653_2_gram115
private theorem box36653_2_gram111_checked : box36653_2_gram111.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram105_right = true :=
  Tree.checkToFrom_split_eq box36653_2_gram111_run box36653_2_gram111_left_eq box36653_2_gram111_right_eq box36653_2_gram112_checked box36653_2_gram115_checked

def box36653_2_gram105 : Tree 11 := .split 2 0xa0512150 0 8 (40569534647557) box36653_2_gram106 box36653_2_gram111
theorem box36653_2_gram105_checked : box36653_2_gram105.checkToFrom row36653Orientation.signs (fun _ => false) box36653_2_gram104_left = true :=
  Tree.checkToFrom_split_eq box36653_2_gram105_run box36653_2_gram105_left_eq box36653_2_gram105_right_eq box36653_2_gram106_checked box36653_2_gram111_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
