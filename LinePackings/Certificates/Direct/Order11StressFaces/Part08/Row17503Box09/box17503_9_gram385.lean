module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram385_run : box17503_9_gram384_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram384_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram384_left

private def box17503_9_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram384_left 0 0 1 8 (149737229246834) false).map Grid.toRows)
private def box17503_9_gram385_left : Option (Grid 11) := box17503_9_gram385_leftRows.map Grid.ofRows
private theorem box17503_9_gram385_left_eq : splitChild? row17503Orientation.signs box17503_9_gram384_left 0 0 1 8 (149737229246834) false = box17503_9_gram385_left := by decide +kernel

private def box17503_9_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram384_left 0 0 1 8 (149737229246834) true).map Grid.toRows)
private def box17503_9_gram385_right : Option (Grid 11) := box17503_9_gram385_rightRows.map Grid.ofRows
private theorem box17503_9_gram385_right_eq : splitChild? row17503Orientation.signs box17503_9_gram384_left 0 0 1 8 (149737229246834) true = box17503_9_gram385_right := by decide +kernel

private def box17503_9_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram385_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_9_gram386_run0 : Option (Grid 11) := box17503_9_gram386_run0Rows.map Grid.ofRows
private theorem box17503_9_gram386_run0_eq : (box17503_9_gram385_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_9_gram386_run0 := by decide +kernel

private theorem box17503_9_gram386_run : box17503_9_gram385_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_9_gram386_run0 :=
  box17503_9_gram386_run0_eq

def box17503_9_gram386 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_9_gram386_checked : box17503_9_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram385_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram386_run (by decide +kernel)

private theorem box17503_9_gram387_run : box17503_9_gram385_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram385_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram385_right

private def box17503_9_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram385_right 0 0 8 10 (-72774703502951) false).map Grid.toRows)
private def box17503_9_gram387_left : Option (Grid 11) := box17503_9_gram387_leftRows.map Grid.ofRows
private theorem box17503_9_gram387_left_eq : splitChild? row17503Orientation.signs box17503_9_gram385_right 0 0 8 10 (-72774703502951) false = box17503_9_gram387_left := by decide +kernel

private def box17503_9_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram385_right 0 0 8 10 (-72774703502951) true).map Grid.toRows)
private def box17503_9_gram387_right : Option (Grid 11) := box17503_9_gram387_rightRows.map Grid.ofRows
private theorem box17503_9_gram387_right_eq : splitChild? row17503Orientation.signs box17503_9_gram385_right 0 0 8 10 (-72774703502951) true = box17503_9_gram387_right := by decide +kernel

private def box17503_9_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram387_left.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_9_gram388_run0 : Option (Grid 11) := box17503_9_gram388_run0Rows.map Grid.ofRows
private theorem box17503_9_gram388_run0_eq : (box17503_9_gram387_left.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_9_gram388_run0 := by decide +kernel

private theorem box17503_9_gram388_run : box17503_9_gram387_left.bind (run row17503Orientation.signs 3 0x518353a8a381) = box17503_9_gram388_run0 :=
  box17503_9_gram388_run0_eq

private def box17503_9_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram388_run0 0 0 1 10 (22478031068008) false).map Grid.toRows)
private def box17503_9_gram388_left : Option (Grid 11) := box17503_9_gram388_leftRows.map Grid.ofRows
private theorem box17503_9_gram388_left_eq : splitChild? row17503Orientation.signs box17503_9_gram388_run0 0 0 1 10 (22478031068008) false = box17503_9_gram388_left := by decide +kernel

private def box17503_9_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram388_run0 0 0 1 10 (22478031068008) true).map Grid.toRows)
private def box17503_9_gram388_right : Option (Grid 11) := box17503_9_gram388_rightRows.map Grid.ofRows
private theorem box17503_9_gram388_right_eq : splitChild? row17503Orientation.signs box17503_9_gram388_run0 0 0 1 10 (22478031068008) true = box17503_9_gram388_right := by decide +kernel

private def box17503_9_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram388_left.bind (run row17503Orientation.signs 8 0x7642643274a172a142a1748143813271a2517251425121a0a25075a854a851a850a884a763a7a387a187a0877083807387a1a8718731843171a881a787a575a1))).map Grid.toRows)
private def box17503_9_gram389_run0 : Option (Grid 11) := box17503_9_gram389_run0Rows.map Grid.ofRows
private theorem box17503_9_gram389_run0_eq : (box17503_9_gram388_left.bind (run row17503Orientation.signs 8 0x7642643274a172a142a1748143813271a2517251425121a0a25075a854a851a850a884a763a7a387a187a0877083807387a1a8718731843171a881a787a575a1)) = box17503_9_gram389_run0 := by decide +kernel

private def box17503_9_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram389_run0.bind (run row17503Orientation.signs 8 0x7642643274a172a142a1748143813271a2517251425121a0a25075a854a851a850a884a763a7a387a187a08770838073))).map Grid.toRows)
private def box17503_9_gram389_run8 : Option (Grid 11) := box17503_9_gram389_run8Rows.map Grid.ofRows
private theorem box17503_9_gram389_run8_eq : (box17503_9_gram389_run0.bind (run row17503Orientation.signs 8 0x7642643274a172a142a1748143813271a2517251425121a0a25075a854a851a850a884a763a7a387a187a08770838073)) = box17503_9_gram389_run8 := by decide +kernel

private def box17503_9_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram389_run8.bind (run row17503Orientation.signs 8 0x7642643274a172a142a1748143813271a2517251425121a0a25075a854a851a8))).map Grid.toRows)
private def box17503_9_gram389_run16 : Option (Grid 11) := box17503_9_gram389_run16Rows.map Grid.ofRows
private theorem box17503_9_gram389_run16_eq : (box17503_9_gram389_run8.bind (run row17503Orientation.signs 8 0x7642643274a172a142a1748143813271a2517251425121a0a25075a854a851a8)) = box17503_9_gram389_run16 := by decide +kernel

private def box17503_9_gram389_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram389_run16.bind (run row17503Orientation.signs 8 0x7642643274a172a142a1748143813271))).map Grid.toRows)
private def box17503_9_gram389_run24 : Option (Grid 11) := box17503_9_gram389_run24Rows.map Grid.ofRows
private theorem box17503_9_gram389_run24_eq : (box17503_9_gram389_run16.bind (run row17503Orientation.signs 8 0x7642643274a172a142a1748143813271)) = box17503_9_gram389_run24 := by decide +kernel

private theorem box17503_9_gram389_run : box17503_9_gram388_left.bind (run row17503Orientation.signs 32 0x7642643274a172a142a1748143813271a2517251425121a0a25075a854a851a850a884a763a7a387a187a0877083807387a1a8718731843171a881a787a575a1) = box17503_9_gram389_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x7642643274a172a142a1748143813271a2517251425121a0a25075a854a851a850a884a763a7a387a187a0877083807387a1a8718731843171a881a787a575a1 box17503_9_gram389_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x7642643274a172a142a1748143813271a2517251425121a0a25075a854a851a850a884a763a7a387a187a08770838073 box17503_9_gram389_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x7642643274a172a142a1748143813271a2517251425121a0a25075a854a851a8 box17503_9_gram389_run16_eq (box17503_9_gram389_run24_eq)))

def box17503_9_gram389 : Tree 11 := .close 32 0x7642643274a172a142a1748143813271a2517251425121a0a25075a854a851a850a884a763a7a387a187a0877083807387a1a8718731843171a881a787a575a1
private theorem box17503_9_gram389_checked : box17503_9_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram388_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram389_run (by decide +kernel)

private def box17503_9_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram388_right.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_9_gram390_run0 : Option (Grid 11) := box17503_9_gram390_run0Rows.map Grid.ofRows
private theorem box17503_9_gram390_run0_eq : (box17503_9_gram388_right.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_9_gram390_run0 := by decide +kernel

private theorem box17503_9_gram390_run : box17503_9_gram388_right.bind (run row17503Orientation.signs 3 0x518353a8a381) = box17503_9_gram390_run0 :=
  box17503_9_gram390_run0_eq

private def box17503_9_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram390_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram390_left : Option (Grid 11) := box17503_9_gram390_leftRows.map Grid.ofRows
private theorem box17503_9_gram390_left_eq : splitChild? row17503Orientation.signs box17503_9_gram390_run0 0 0 1 8 (174126806918569) false = box17503_9_gram390_left := by decide +kernel

private def box17503_9_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram390_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram390_right : Option (Grid 11) := box17503_9_gram390_rightRows.map Grid.ofRows
private theorem box17503_9_gram390_right_eq : splitChild? row17503Orientation.signs box17503_9_gram390_run0 0 0 1 8 (174126806918569) true = box17503_9_gram390_right := by decide +kernel

private def box17503_9_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram390_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_9_gram391_run0 : Option (Grid 11) := box17503_9_gram391_run0Rows.map Grid.ofRows
private theorem box17503_9_gram391_run0_eq : (box17503_9_gram390_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_9_gram391_run0 := by decide +kernel

private theorem box17503_9_gram391_run : box17503_9_gram390_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_9_gram391_run0 :=
  box17503_9_gram391_run0_eq

def box17503_9_gram391 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_9_gram391_checked : box17503_9_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram390_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram391_run (by decide +kernel)

private def box17503_9_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram390_right.bind (run row17503Orientation.signs 8 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276918375a174a172a1978193817451a2519041403121a071a85187a0879183708387a175a154a193814381a081a25171a851a887a39183a08384a1a38184318031))).map Grid.toRows)
private def box17503_9_gram392_run0 : Option (Grid 11) := box17503_9_gram392_run0Rows.map Grid.ofRows
private theorem box17503_9_gram392_run0_eq : (box17503_9_gram390_right.bind (run row17503Orientation.signs 8 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276918375a174a172a1978193817451a2519041403121a071a85187a0879183708387a175a154a193814381a081a25171a851a887a39183a08384a1a38184318031)) = box17503_9_gram392_run0 := by decide +kernel

private def box17503_9_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram392_run0.bind (run row17503Orientation.signs 8 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276918375a174a172a1978193817451a2519041403121a071a85187a0879183708387a175a154a193814381a081a25171a8))).map Grid.toRows)
private def box17503_9_gram392_run8 : Option (Grid 11) := box17503_9_gram392_run8Rows.map Grid.ofRows
private theorem box17503_9_gram392_run8_eq : (box17503_9_gram392_run0.bind (run row17503Orientation.signs 8 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276918375a174a172a1978193817451a2519041403121a071a85187a0879183708387a175a154a193814381a081a25171a8)) = box17503_9_gram392_run8 := by decide +kernel

private def box17503_9_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram392_run8.bind (run row17503Orientation.signs 8 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276918375a174a172a1978193817451a2519041403121a071a85187a08791837083))).map Grid.toRows)
private def box17503_9_gram392_run16 : Option (Grid 11) := box17503_9_gram392_run16Rows.map Grid.ofRows
private theorem box17503_9_gram392_run16_eq : (box17503_9_gram392_run8.bind (run row17503Orientation.signs 8 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276918375a174a172a1978193817451a2519041403121a071a85187a08791837083)) = box17503_9_gram392_run16 := by decide +kernel

private def box17503_9_gram392_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram392_run16.bind (run row17503Orientation.signs 8 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276918375a174a172a1978193817451a251))).map Grid.toRows)
private def box17503_9_gram392_run24 : Option (Grid 11) := box17503_9_gram392_run24Rows.map Grid.ofRows
private theorem box17503_9_gram392_run24_eq : (box17503_9_gram392_run16.bind (run row17503Orientation.signs 8 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276918375a174a172a1978193817451a251)) = box17503_9_gram392_run24 := by decide +kernel

private def box17503_9_gram392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram392_run24.bind (run row17503Orientation.signs 8 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276))).map Grid.toRows)
private def box17503_9_gram392_run32 : Option (Grid 11) := box17503_9_gram392_run32Rows.map Grid.ofRows
private theorem box17503_9_gram392_run32_eq : (box17503_9_gram392_run24.bind (run row17503Orientation.signs 8 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276)) = box17503_9_gram392_run32 := by decide +kernel

private def box17503_9_gram392_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram392_run32.bind (run row17503Orientation.signs 6 0x92a4a974976292a142a19781))).map Grid.toRows)
private def box17503_9_gram392_run40 : Option (Grid 11) := box17503_9_gram392_run40Rows.map Grid.ofRows
private theorem box17503_9_gram392_run40_eq : (box17503_9_gram392_run32.bind (run row17503Orientation.signs 6 0x92a4a974976292a142a19781)) = box17503_9_gram392_run40 := by decide +kernel

private theorem box17503_9_gram392_run : box17503_9_gram390_right.bind (run row17503Orientation.signs 46 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276918375a174a172a1978193817451a2519041403121a071a85187a0879183708387a175a154a193814381a081a25171a851a887a39183a08384a1a38184318031) = box17503_9_gram392_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276918375a174a172a1978193817451a2519041403121a071a85187a0879183708387a175a154a193814381a081a25171a851a887a39183a08384a1a38184318031 box17503_9_gram392_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276918375a174a172a1978193817451a2519041403121a071a85187a0879183708387a175a154a193814381a081a25171a8 box17503_9_gram392_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276918375a174a172a1978193817451a2519041403121a071a85187a08791837083 box17503_9_gram392_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276918375a174a172a1978193817451a251 box17503_9_gram392_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276 box17503_9_gram392_run32_eq (box17503_9_gram392_run40_eq)))))

def box17503_9_gram392 : Tree 11 := .close 46 0x92a4a974976292a142a19781a25172514251a92121a0a98051879276918375a174a172a1978193817451a2519041403121a071a85187a0879183708387a175a154a193814381a081a25171a851a887a39183a08384a1a38184318031
private theorem box17503_9_gram392_checked : box17503_9_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram390_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram392_run (by decide +kernel)

def box17503_9_gram390 : Tree 11 := .split 3 0x518353a8a381 1 8 (174126806918569) box17503_9_gram391 box17503_9_gram392
private theorem box17503_9_gram390_checked : box17503_9_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram388_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram390_run box17503_9_gram390_left_eq box17503_9_gram390_right_eq box17503_9_gram391_checked box17503_9_gram392_checked

def box17503_9_gram388 : Tree 11 := .split 3 0x518353a8a381 1 10 (22478031068008) box17503_9_gram389 box17503_9_gram390
private theorem box17503_9_gram388_checked : box17503_9_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram387_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram388_run box17503_9_gram388_left_eq box17503_9_gram388_right_eq box17503_9_gram389_checked box17503_9_gram390_checked

private def box17503_9_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram387_right.bind (run row17503Orientation.signs 8 0x7642643274a143a142a1a37132717451a2517251425154a021a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871873171a887a575a1518353a851a8a381))).map Grid.toRows)
private def box17503_9_gram393_run0 : Option (Grid 11) := box17503_9_gram393_run0Rows.map Grid.ofRows
private theorem box17503_9_gram393_run0_eq : (box17503_9_gram387_right.bind (run row17503Orientation.signs 8 0x7642643274a143a142a1a37132717451a2517251425154a021a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871873171a887a575a1518353a851a8a381)) = box17503_9_gram393_run0 := by decide +kernel

private def box17503_9_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram393_run0.bind (run row17503Orientation.signs 8 0x7642643274a143a142a1a37132717451a2517251425154a021a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871))).map Grid.toRows)
private def box17503_9_gram393_run8 : Option (Grid 11) := box17503_9_gram393_run8Rows.map Grid.ofRows
private theorem box17503_9_gram393_run8_eq : (box17503_9_gram393_run0.bind (run row17503Orientation.signs 8 0x7642643274a143a142a1a37132717451a2517251425154a021a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871)) = box17503_9_gram393_run8 := by decide +kernel

private def box17503_9_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram393_run8.bind (run row17503Orientation.signs 8 0x7642643274a143a142a1a37132717451a2517251425154a021a0a25075a871a851a850a863a7))).map Grid.toRows)
private def box17503_9_gram393_run16 : Option (Grid 11) := box17503_9_gram393_run16Rows.map Grid.ofRows
private theorem box17503_9_gram393_run16_eq : (box17503_9_gram393_run8.bind (run row17503Orientation.signs 8 0x7642643274a143a142a1a37132717451a2517251425154a021a0a25075a871a851a850a863a7)) = box17503_9_gram393_run16 := by decide +kernel

private def box17503_9_gram393_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram393_run16.bind (run row17503Orientation.signs 8 0x7642643274a143a142a1a37132717451a25172514251))).map Grid.toRows)
private def box17503_9_gram393_run24 : Option (Grid 11) := box17503_9_gram393_run24Rows.map Grid.ofRows
private theorem box17503_9_gram393_run24_eq : (box17503_9_gram393_run16.bind (run row17503Orientation.signs 8 0x7642643274a143a142a1a37132717451a25172514251)) = box17503_9_gram393_run24 := by decide +kernel

private def box17503_9_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram393_run24.bind (run row17503Orientation.signs 3 0x7642643274a1))).map Grid.toRows)
private def box17503_9_gram393_run32 : Option (Grid 11) := box17503_9_gram393_run32Rows.map Grid.ofRows
private theorem box17503_9_gram393_run32_eq : (box17503_9_gram393_run24.bind (run row17503Orientation.signs 3 0x7642643274a1)) = box17503_9_gram393_run32 := by decide +kernel

private theorem box17503_9_gram393_run : box17503_9_gram387_right.bind (run row17503Orientation.signs 35 0x7642643274a143a142a1a37132717451a2517251425154a021a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871873171a887a575a1518353a851a8a381) = box17503_9_gram393_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x7642643274a143a142a1a37132717451a2517251425154a021a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871873171a887a575a1518353a851a8a381 box17503_9_gram393_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x7642643274a143a142a1a37132717451a2517251425154a021a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871 box17503_9_gram393_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x7642643274a143a142a1a37132717451a2517251425154a021a0a25075a871a851a850a863a7 box17503_9_gram393_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x7642643274a143a142a1a37132717451a25172514251 box17503_9_gram393_run24_eq (box17503_9_gram393_run32_eq))))

def box17503_9_gram393 : Tree 11 := .close 35 0x7642643274a143a142a1a37132717451a2517251425154a021a0a25075a871a851a850a863a781a7a387a187a0877083807387a1a871873171a887a575a1518353a851a8a381
private theorem box17503_9_gram393_checked : box17503_9_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram387_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram393_run (by decide +kernel)

def box17503_9_gram387 : Tree 11 := .split 0 0x0 8 10 (-72774703502951) box17503_9_gram388 box17503_9_gram393
private theorem box17503_9_gram387_checked : box17503_9_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram385_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram387_run box17503_9_gram387_left_eq box17503_9_gram387_right_eq box17503_9_gram388_checked box17503_9_gram393_checked

def box17503_9_gram385 : Tree 11 := .split 0 0x0 1 8 (149737229246834) box17503_9_gram386 box17503_9_gram387
theorem box17503_9_gram385_checked : box17503_9_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram384_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram385_run box17503_9_gram385_left_eq box17503_9_gram385_right_eq box17503_9_gram386_checked box17503_9_gram387_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
