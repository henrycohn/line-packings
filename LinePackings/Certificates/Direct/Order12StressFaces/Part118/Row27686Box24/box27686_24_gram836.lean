module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram835_left.bind (run row27686Orientation.signs 8 0x32102130321021303210917432717531))).map Grid.toRows)
private def box27686_24_gram836_run0 : Option (Grid 12) := box27686_24_gram836_run0Rows.map Grid.ofRows
private theorem box27686_24_gram836_run0_eq : (box27686_24_gram835_left.bind (run row27686Orientation.signs 8 0x32102130321021303210917432717531)) = box27686_24_gram836_run0 := by decide +kernel

private theorem box27686_24_gram836_run : box27686_24_gram835_left.bind (run row27686Orientation.signs 8 0x32102130321021303210917432717531) = box27686_24_gram836_run0 :=
  box27686_24_gram836_run0_eq

private def box27686_24_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram836_run0 0 0 1 10 (117496996729815) false).map Grid.toRows)
private def box27686_24_gram836_left : Option (Grid 12) := box27686_24_gram836_leftRows.map Grid.ofRows
private theorem box27686_24_gram836_left_eq : splitChild? row27686Orientation.signs box27686_24_gram836_run0 0 0 1 10 (117496996729815) false = box27686_24_gram836_left := by decide +kernel

private def box27686_24_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram836_run0 0 0 1 10 (117496996729815) true).map Grid.toRows)
private def box27686_24_gram836_right : Option (Grid 12) := box27686_24_gram836_rightRows.map Grid.ofRows
private theorem box27686_24_gram836_right_eq : splitChild? row27686Orientation.signs box27686_24_gram836_run0 0 0 1 10 (117496996729815) true = box27686_24_gram836_right := by decide +kernel

private theorem box27686_24_gram837_run : box27686_24_gram836_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram836_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram836_left

private def box27686_24_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram836_left 0 0 3 7 (66548568056155) false).map Grid.toRows)
private def box27686_24_gram837_left : Option (Grid 12) := box27686_24_gram837_leftRows.map Grid.ofRows
private theorem box27686_24_gram837_left_eq : splitChild? row27686Orientation.signs box27686_24_gram836_left 0 0 3 7 (66548568056155) false = box27686_24_gram837_left := by decide +kernel

private def box27686_24_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram836_left 0 0 3 7 (66548568056155) true).map Grid.toRows)
private def box27686_24_gram837_right : Option (Grid 12) := box27686_24_gram837_rightRows.map Grid.ofRows
private theorem box27686_24_gram837_right_eq : splitChild? row27686Orientation.signs box27686_24_gram836_left 0 0 3 7 (66548568056155) true = box27686_24_gram837_right := by decide +kernel

private theorem box27686_24_gram838_run : box27686_24_gram837_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram837_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram837_left

private def box27686_24_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram837_left 0 0 1 10 (72042579107136) false).map Grid.toRows)
private def box27686_24_gram838_left : Option (Grid 12) := box27686_24_gram838_leftRows.map Grid.ofRows
private theorem box27686_24_gram838_left_eq : splitChild? row27686Orientation.signs box27686_24_gram837_left 0 0 1 10 (72042579107136) false = box27686_24_gram838_left := by decide +kernel

private def box27686_24_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram837_left 0 0 1 10 (72042579107136) true).map Grid.toRows)
private def box27686_24_gram838_right : Option (Grid 12) := box27686_24_gram838_rightRows.map Grid.ofRows
private theorem box27686_24_gram838_right_eq : splitChild? row27686Orientation.signs box27686_24_gram837_left 0 0 1 10 (72042579107136) true = box27686_24_gram838_right := by decide +kernel

private theorem box27686_24_gram839_run : box27686_24_gram838_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram838_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram838_left

private def box27686_24_gram839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram838_left 0 0 1 7 (-149737280970261) false).map Grid.toRows)
private def box27686_24_gram839_left : Option (Grid 12) := box27686_24_gram839_leftRows.map Grid.ofRows
private theorem box27686_24_gram839_left_eq : splitChild? row27686Orientation.signs box27686_24_gram838_left 0 0 1 7 (-149737280970261) false = box27686_24_gram839_left := by decide +kernel

private def box27686_24_gram839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram838_left 0 0 1 7 (-149737280970261) true).map Grid.toRows)
private def box27686_24_gram839_right : Option (Grid 12) := box27686_24_gram839_rightRows.map Grid.ofRows
private theorem box27686_24_gram839_right_eq : splitChild? row27686Orientation.signs box27686_24_gram838_left 0 0 1 7 (-149737280970261) true = box27686_24_gram839_right := by decide +kernel

private def box27686_24_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram839_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_24_gram840_run0 : Option (Grid 12) := box27686_24_gram840_run0Rows.map Grid.ofRows
private theorem box27686_24_gram840_run0_eq : (box27686_24_gram839_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_24_gram840_run0 := by decide +kernel

private theorem box27686_24_gram840_run : box27686_24_gram839_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_24_gram840_run0 :=
  box27686_24_gram840_run0_eq

def box27686_24_gram840 : Tree 12 := .close 3 0x321021733271
private theorem box27686_24_gram840_checked : box27686_24_gram840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram839_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram840_run (by decide +kernel)

private def box27686_24_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram839_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_24_gram841_run0 : Option (Grid 12) := box27686_24_gram841_run0Rows.map Grid.ofRows
private theorem box27686_24_gram841_run0_eq : (box27686_24_gram839_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_24_gram841_run0 := by decide +kernel

private theorem box27686_24_gram841_run : box27686_24_gram839_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_24_gram841_run0 :=
  box27686_24_gram841_run0_eq

private def box27686_24_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram841_run0 0 0 3 7 (42905690736319) false).map Grid.toRows)
private def box27686_24_gram841_left : Option (Grid 12) := box27686_24_gram841_leftRows.map Grid.ofRows
private theorem box27686_24_gram841_left_eq : splitChild? row27686Orientation.signs box27686_24_gram841_run0 0 0 3 7 (42905690736319) false = box27686_24_gram841_left := by decide +kernel

private def box27686_24_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram841_run0 0 0 3 7 (42905690736319) true).map Grid.toRows)
private def box27686_24_gram841_right : Option (Grid 12) := box27686_24_gram841_rightRows.map Grid.ofRows
private theorem box27686_24_gram841_right_eq : splitChild? row27686Orientation.signs box27686_24_gram841_run0 0 0 3 7 (42905690736319) true = box27686_24_gram841_right := by decide +kernel

private def box27686_24_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram841_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_24_gram842_run0 : Option (Grid 12) := box27686_24_gram842_run0Rows.map Grid.ofRows
private theorem box27686_24_gram842_run0_eq : (box27686_24_gram841_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_24_gram842_run0 := by decide +kernel

private theorem box27686_24_gram842_run : box27686_24_gram841_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_24_gram842_run0 :=
  box27686_24_gram842_run0_eq

private def box27686_24_gram842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram842_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram842_left : Option (Grid 12) := box27686_24_gram842_leftRows.map Grid.ofRows
private theorem box27686_24_gram842_left_eq : splitChild? row27686Orientation.signs box27686_24_gram842_run0 0 0 1 10 (49315370295797) false = box27686_24_gram842_left := by decide +kernel

private def box27686_24_gram842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram842_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram842_right : Option (Grid 12) := box27686_24_gram842_rightRows.map Grid.ofRows
private theorem box27686_24_gram842_right_eq : splitChild? row27686Orientation.signs box27686_24_gram842_run0 0 0 1 10 (49315370295797) true = box27686_24_gram842_right := by decide +kernel

private def box27686_24_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram842_left.bind (run row27686Orientation.signs 25 0x4376645164a561a5a67563756173756376535471637063757563765363706320637576536072765275a154a152a1a4716320))).map Grid.toRows)
private def box27686_24_gram843_run0 : Option (Grid 12) := box27686_24_gram843_run0Rows.map Grid.ofRows
private theorem box27686_24_gram843_run0_eq : (box27686_24_gram842_left.bind (run row27686Orientation.signs 25 0x4376645164a561a5a67563756173756376535471637063757563765363706320637576536072765275a154a152a1a4716320)) = box27686_24_gram843_run0 := by decide +kernel

private theorem box27686_24_gram843_run : box27686_24_gram842_left.bind (run row27686Orientation.signs 25 0x4376645164a561a5a67563756173756376535471637063757563765363706320637576536072765275a154a152a1a4716320) = box27686_24_gram843_run0 :=
  box27686_24_gram843_run0_eq

private def box27686_24_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram843_run0 0 0 1 7 (-133617138850039) false).map Grid.toRows)
private def box27686_24_gram843_left : Option (Grid 12) := box27686_24_gram843_leftRows.map Grid.ofRows
private theorem box27686_24_gram843_left_eq : splitChild? row27686Orientation.signs box27686_24_gram843_run0 0 0 1 7 (-133617138850039) false = box27686_24_gram843_left := by decide +kernel

private def box27686_24_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram843_run0 0 0 1 7 (-133617138850039) true).map Grid.toRows)
private def box27686_24_gram843_right : Option (Grid 12) := box27686_24_gram843_rightRows.map Grid.ofRows
private theorem box27686_24_gram843_right_eq : splitChild? row27686Orientation.signs box27686_24_gram843_run0 0 0 1 7 (-133617138850039) true = box27686_24_gram843_right := by decide +kernel

private def box27686_24_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram843_left.bind (run row27686Orientation.signs 23 0x987387a2985282a152a1a271a251954192318521974082302130321021a79276a27591749573527375a132717031))).map Grid.toRows)
private def box27686_24_gram844_run0 : Option (Grid 12) := box27686_24_gram844_run0Rows.map Grid.ofRows
private theorem box27686_24_gram844_run0_eq : (box27686_24_gram843_left.bind (run row27686Orientation.signs 23 0x987387a2985282a152a1a271a251954192318521974082302130321021a79276a27591749573527375a132717031)) = box27686_24_gram844_run0 := by decide +kernel

private theorem box27686_24_gram844_run : box27686_24_gram843_left.bind (run row27686Orientation.signs 23 0x987387a2985282a152a1a271a251954192318521974082302130321021a79276a27591749573527375a132717031) = box27686_24_gram844_run0 :=
  box27686_24_gram844_run0_eq

def box27686_24_gram844 : Tree 12 := .close 23 0x987387a2985282a152a1a271a251954192318521974082302130321021a79276a27591749573527375a132717031
private theorem box27686_24_gram844_checked : box27686_24_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram843_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram844_run (by decide +kernel)

private def box27686_24_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram843_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a380a3a341a0414031a47143717031))).map Grid.toRows)
private def box27686_24_gram845_run0 : Option (Grid 12) := box27686_24_gram845_run0Rows.map Grid.ofRows
private theorem box27686_24_gram845_run0_eq : (box27686_24_gram843_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a380a3a341a0414031a47143717031)) = box27686_24_gram845_run0 := by decide +kernel

private theorem box27686_24_gram845_run : box27686_24_gram843_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a380a3a341a0414031a47143717031) = box27686_24_gram845_run0 :=
  box27686_24_gram845_run0_eq

def box27686_24_gram845 : Tree 12 := .close 12 0x987387a19870974087a380a3a341a0414031a47143717031
private theorem box27686_24_gram845_checked : box27686_24_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram843_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram845_run (by decide +kernel)

def box27686_24_gram843 : Tree 12 := .split 25 0x4376645164a561a5a67563756173756376535471637063757563765363706320637576536072765275a154a152a1a4716320 1 7 (-133617138850039) box27686_24_gram844 box27686_24_gram845
private theorem box27686_24_gram843_checked : box27686_24_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram842_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram843_run box27686_24_gram843_left_eq box27686_24_gram843_right_eq box27686_24_gram844_checked box27686_24_gram845_checked

private theorem box27686_24_gram846_run : box27686_24_gram842_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram842_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram842_right

private def box27686_24_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram842_right 0 0 1 7 (-133617138850039) false).map Grid.toRows)
private def box27686_24_gram846_left : Option (Grid 12) := box27686_24_gram846_leftRows.map Grid.ofRows
private theorem box27686_24_gram846_left_eq : splitChild? row27686Orientation.signs box27686_24_gram842_right 0 0 1 7 (-133617138850039) false = box27686_24_gram846_left := by decide +kernel

private def box27686_24_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram842_right 0 0 1 7 (-133617138850039) true).map Grid.toRows)
private def box27686_24_gram846_right : Option (Grid 12) := box27686_24_gram846_rightRows.map Grid.ofRows
private theorem box27686_24_gram846_right_eq : splitChild? row27686Orientation.signs box27686_24_gram842_right 0 0 1 7 (-133617138850039) true = box27686_24_gram846_right := by decide +kernel

private def box27686_24_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram846_left.bind (run row27686Orientation.signs 12 0x987387a1987087a390738073a341437143709740a4717031))).map Grid.toRows)
private def box27686_24_gram847_run0 : Option (Grid 12) := box27686_24_gram847_run0Rows.map Grid.ofRows
private theorem box27686_24_gram847_run0_eq : (box27686_24_gram846_left.bind (run row27686Orientation.signs 12 0x987387a1987087a390738073a341437143709740a4717031)) = box27686_24_gram847_run0 := by decide +kernel

private theorem box27686_24_gram847_run : box27686_24_gram846_left.bind (run row27686Orientation.signs 12 0x987387a1987087a390738073a341437143709740a4717031) = box27686_24_gram847_run0 :=
  box27686_24_gram847_run0_eq

def box27686_24_gram847 : Tree 12 := .close 12 0x987387a1987087a390738073a341437143709740a4717031
private theorem box27686_24_gram847_checked : box27686_24_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram846_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram847_run (by decide +kernel)

private def box27686_24_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram846_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031))).map Grid.toRows)
private def box27686_24_gram848_run0 : Option (Grid 12) := box27686_24_gram848_run0Rows.map Grid.ofRows
private theorem box27686_24_gram848_run0_eq : (box27686_24_gram846_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031)) = box27686_24_gram848_run0 := by decide +kernel

private theorem box27686_24_gram848_run : box27686_24_gram846_right.bind (run row27686Orientation.signs 12 0x987387a19870974087a3a34140314371435154a1a4717031) = box27686_24_gram848_run0 :=
  box27686_24_gram848_run0_eq

def box27686_24_gram848 : Tree 12 := .close 12 0x987387a19870974087a3a34140314371435154a1a4717031
private theorem box27686_24_gram848_checked : box27686_24_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram846_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram848_run (by decide +kernel)

def box27686_24_gram846 : Tree 12 := .split 0 0x0 1 7 (-133617138850039) box27686_24_gram847 box27686_24_gram848
private theorem box27686_24_gram846_checked : box27686_24_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram842_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram846_run box27686_24_gram846_left_eq box27686_24_gram846_right_eq box27686_24_gram847_checked box27686_24_gram848_checked

def box27686_24_gram842 : Tree 12 := .split 1 0x7031 1 10 (49315370295797) box27686_24_gram843 box27686_24_gram846
private theorem box27686_24_gram842_checked : box27686_24_gram842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram841_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram842_run box27686_24_gram842_left_eq box27686_24_gram842_right_eq box27686_24_gram843_checked box27686_24_gram846_checked

private def box27686_24_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram841_right.bind (run row27686Orientation.signs 11 0x70329231213032108273213032109273917321733271))).map Grid.toRows)
private def box27686_24_gram849_run0 : Option (Grid 12) := box27686_24_gram849_run0Rows.map Grid.ofRows
private theorem box27686_24_gram849_run0_eq : (box27686_24_gram841_right.bind (run row27686Orientation.signs 11 0x70329231213032108273213032109273917321733271)) = box27686_24_gram849_run0 := by decide +kernel

private theorem box27686_24_gram849_run : box27686_24_gram841_right.bind (run row27686Orientation.signs 11 0x70329231213032108273213032109273917321733271) = box27686_24_gram849_run0 :=
  box27686_24_gram849_run0_eq

private def box27686_24_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram849_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram849_left : Option (Grid 12) := box27686_24_gram849_leftRows.map Grid.ofRows
private theorem box27686_24_gram849_left_eq : splitChild? row27686Orientation.signs box27686_24_gram849_run0 0 0 1 10 (49315370295797) false = box27686_24_gram849_left := by decide +kernel

private def box27686_24_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram849_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram849_right : Option (Grid 12) := box27686_24_gram849_rightRows.map Grid.ofRows
private theorem box27686_24_gram849_right_eq : splitChild? row27686Orientation.signs box27686_24_gram849_run0 0 0 1 10 (49315370295797) true = box27686_24_gram849_right := by decide +kernel

private def box27686_24_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram849_left.bind (run row27686Orientation.signs 7 0x917497839832873282a1a271a251))).map Grid.toRows)
private def box27686_24_gram850_run0 : Option (Grid 12) := box27686_24_gram850_run0Rows.map Grid.ofRows
private theorem box27686_24_gram850_run0_eq : (box27686_24_gram849_left.bind (run row27686Orientation.signs 7 0x917497839832873282a1a271a251)) = box27686_24_gram850_run0 := by decide +kernel

private theorem box27686_24_gram850_run : box27686_24_gram849_left.bind (run row27686Orientation.signs 7 0x917497839832873282a1a271a251) = box27686_24_gram850_run0 :=
  box27686_24_gram850_run0_eq

def box27686_24_gram850 : Tree 12 := .close 7 0x917497839832873282a1a271a251
private theorem box27686_24_gram850_checked : box27686_24_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram849_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram850_run (by decide +kernel)

private def box27686_24_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram849_right.bind (run row27686Orientation.signs 3 0x42a1a471a251))).map Grid.toRows)
private def box27686_24_gram851_run0 : Option (Grid 12) := box27686_24_gram851_run0Rows.map Grid.ofRows
private theorem box27686_24_gram851_run0_eq : (box27686_24_gram849_right.bind (run row27686Orientation.signs 3 0x42a1a471a251)) = box27686_24_gram851_run0 := by decide +kernel

private theorem box27686_24_gram851_run : box27686_24_gram849_right.bind (run row27686Orientation.signs 3 0x42a1a471a251) = box27686_24_gram851_run0 :=
  box27686_24_gram851_run0_eq

private def box27686_24_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram851_run0 0 0 1 7 (-132216802571301) false).map Grid.toRows)
private def box27686_24_gram851_left : Option (Grid 12) := box27686_24_gram851_leftRows.map Grid.ofRows
private theorem box27686_24_gram851_left_eq : splitChild? row27686Orientation.signs box27686_24_gram851_run0 0 0 1 7 (-132216802571301) false = box27686_24_gram851_left := by decide +kernel

private def box27686_24_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram851_run0 0 0 1 7 (-132216802571301) true).map Grid.toRows)
private def box27686_24_gram851_right : Option (Grid 12) := box27686_24_gram851_rightRows.map Grid.ofRows
private theorem box27686_24_gram851_right_eq : splitChild? row27686Orientation.signs box27686_24_gram851_run0 0 0 1 7 (-132216802571301) true = box27686_24_gram851_right := by decide +kernel

private def box27686_24_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram851_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_24_gram852_run0 : Option (Grid 12) := box27686_24_gram852_run0Rows.map Grid.ofRows
private theorem box27686_24_gram852_run0_eq : (box27686_24_gram851_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_24_gram852_run0 := by decide +kernel

private theorem box27686_24_gram852_run : box27686_24_gram851_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_24_gram852_run0 :=
  box27686_24_gram852_run0_eq

def box27686_24_gram852 : Tree 12 := .close 1 0x3271
private theorem box27686_24_gram852_checked : box27686_24_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram851_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram852_run (by decide +kernel)

private def box27686_24_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram851_right.bind (run row27686Orientation.signs 15 0x987387a19871974087a3a3414031a3214372a4714371a271427187317031))).map Grid.toRows)
private def box27686_24_gram853_run0 : Option (Grid 12) := box27686_24_gram853_run0Rows.map Grid.ofRows
private theorem box27686_24_gram853_run0_eq : (box27686_24_gram851_right.bind (run row27686Orientation.signs 15 0x987387a19871974087a3a3414031a3214372a4714371a271427187317031)) = box27686_24_gram853_run0 := by decide +kernel

private theorem box27686_24_gram853_run : box27686_24_gram851_right.bind (run row27686Orientation.signs 15 0x987387a19871974087a3a3414031a3214372a4714371a271427187317031) = box27686_24_gram853_run0 :=
  box27686_24_gram853_run0_eq

def box27686_24_gram853 : Tree 12 := .close 15 0x987387a19871974087a3a3414031a3214372a4714371a271427187317031
private theorem box27686_24_gram853_checked : box27686_24_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram851_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram853_run (by decide +kernel)

def box27686_24_gram851 : Tree 12 := .split 3 0x42a1a471a251 1 7 (-132216802571301) box27686_24_gram852 box27686_24_gram853
private theorem box27686_24_gram851_checked : box27686_24_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram849_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram851_run box27686_24_gram851_left_eq box27686_24_gram851_right_eq box27686_24_gram852_checked box27686_24_gram853_checked

def box27686_24_gram849 : Tree 12 := .split 11 0x70329231213032108273213032109273917321733271 1 10 (49315370295797) box27686_24_gram850 box27686_24_gram851
private theorem box27686_24_gram849_checked : box27686_24_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram841_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram849_run box27686_24_gram849_left_eq box27686_24_gram849_right_eq box27686_24_gram850_checked box27686_24_gram851_checked

def box27686_24_gram841 : Tree 12 := .split 1 0x9741 3 7 (42905690736319) box27686_24_gram842 box27686_24_gram849
private theorem box27686_24_gram841_checked : box27686_24_gram841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram839_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram841_run box27686_24_gram841_left_eq box27686_24_gram841_right_eq box27686_24_gram842_checked box27686_24_gram849_checked

def box27686_24_gram839 : Tree 12 := .split 0 0x0 1 7 (-149737280970261) box27686_24_gram840 box27686_24_gram841
private theorem box27686_24_gram839_checked : box27686_24_gram839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram838_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram839_run box27686_24_gram839_left_eq box27686_24_gram839_right_eq box27686_24_gram840_checked box27686_24_gram841_checked

private theorem box27686_24_gram854_run : box27686_24_gram838_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram838_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram838_right

private def box27686_24_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram838_right 0 0 1 7 (-149737280970261) false).map Grid.toRows)
private def box27686_24_gram854_left : Option (Grid 12) := box27686_24_gram854_leftRows.map Grid.ofRows
private theorem box27686_24_gram854_left_eq : splitChild? row27686Orientation.signs box27686_24_gram838_right 0 0 1 7 (-149737280970261) false = box27686_24_gram854_left := by decide +kernel

private def box27686_24_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram838_right 0 0 1 7 (-149737280970261) true).map Grid.toRows)
private def box27686_24_gram854_right : Option (Grid 12) := box27686_24_gram854_rightRows.map Grid.ofRows
private theorem box27686_24_gram854_right_eq : splitChild? row27686Orientation.signs box27686_24_gram838_right 0 0 1 7 (-149737280970261) true = box27686_24_gram854_right := by decide +kernel

private def box27686_24_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram854_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_24_gram855_run0 : Option (Grid 12) := box27686_24_gram855_run0Rows.map Grid.ofRows
private theorem box27686_24_gram855_run0_eq : (box27686_24_gram854_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_24_gram855_run0 := by decide +kernel

private theorem box27686_24_gram855_run : box27686_24_gram854_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_24_gram855_run0 :=
  box27686_24_gram855_run0_eq

def box27686_24_gram855 : Tree 12 := .close 3 0x321021733271
private theorem box27686_24_gram855_checked : box27686_24_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram854_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram855_run (by decide +kernel)

private def box27686_24_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram854_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_24_gram856_run0 : Option (Grid 12) := box27686_24_gram856_run0Rows.map Grid.ofRows
private theorem box27686_24_gram856_run0_eq : (box27686_24_gram854_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_24_gram856_run0 := by decide +kernel

private theorem box27686_24_gram856_run : box27686_24_gram854_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_24_gram856_run0 :=
  box27686_24_gram856_run0_eq

private def box27686_24_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram856_run0 0 0 3 7 (42905690736319) false).map Grid.toRows)
private def box27686_24_gram856_left : Option (Grid 12) := box27686_24_gram856_leftRows.map Grid.ofRows
private theorem box27686_24_gram856_left_eq : splitChild? row27686Orientation.signs box27686_24_gram856_run0 0 0 3 7 (42905690736319) false = box27686_24_gram856_left := by decide +kernel

private def box27686_24_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram856_run0 0 0 3 7 (42905690736319) true).map Grid.toRows)
private def box27686_24_gram856_right : Option (Grid 12) := box27686_24_gram856_rightRows.map Grid.ofRows
private theorem box27686_24_gram856_right_eq : splitChild? row27686Orientation.signs box27686_24_gram856_run0 0 0 3 7 (42905690736319) true = box27686_24_gram856_right := by decide +kernel

private def box27686_24_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram856_left.bind (run row27686Orientation.signs 2 0x91737031))).map Grid.toRows)
private def box27686_24_gram857_run0 : Option (Grid 12) := box27686_24_gram857_run0Rows.map Grid.ofRows
private theorem box27686_24_gram857_run0_eq : (box27686_24_gram856_left.bind (run row27686Orientation.signs 2 0x91737031)) = box27686_24_gram857_run0 := by decide +kernel

private theorem box27686_24_gram857_run : box27686_24_gram856_left.bind (run row27686Orientation.signs 2 0x91737031) = box27686_24_gram857_run0 :=
  box27686_24_gram857_run0_eq

private def box27686_24_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram857_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram857_left : Option (Grid 12) := box27686_24_gram857_leftRows.map Grid.ofRows
private theorem box27686_24_gram857_left_eq : splitChild? row27686Orientation.signs box27686_24_gram857_run0 0 0 1 10 (94769787918475) false = box27686_24_gram857_left := by decide +kernel

private def box27686_24_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram857_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram857_right : Option (Grid 12) := box27686_24_gram857_rightRows.map Grid.ofRows
private theorem box27686_24_gram857_right_eq : splitChild? row27686Orientation.signs box27686_24_gram857_run0 0 0 1 10 (94769787918475) true = box27686_24_gram857_right := by decide +kernel

private def box27686_24_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram857_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_24_gram858_run0 : Option (Grid 12) := box27686_24_gram858_run0Rows.map Grid.ofRows
private theorem box27686_24_gram858_run0_eq : (box27686_24_gram857_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_24_gram858_run0 := by decide +kernel

private theorem box27686_24_gram858_run : box27686_24_gram857_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_24_gram858_run0 :=
  box27686_24_gram858_run0_eq

private def box27686_24_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram858_run0 0 0 1 7 (-133617138850039) false).map Grid.toRows)
private def box27686_24_gram858_left : Option (Grid 12) := box27686_24_gram858_leftRows.map Grid.ofRows
private theorem box27686_24_gram858_left_eq : splitChild? row27686Orientation.signs box27686_24_gram858_run0 0 0 1 7 (-133617138850039) false = box27686_24_gram858_left := by decide +kernel

private def box27686_24_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram858_run0 0 0 1 7 (-133617138850039) true).map Grid.toRows)
private def box27686_24_gram858_right : Option (Grid 12) := box27686_24_gram858_rightRows.map Grid.ofRows
private theorem box27686_24_gram858_right_eq : splitChild? row27686Orientation.signs box27686_24_gram858_run0 0 0 1 7 (-133617138850039) true = box27686_24_gram858_right := by decide +kernel

private def box27686_24_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram858_left.bind (run row27686Orientation.signs 15 0xa094a98390739870974087a380a3a0739073a34140319740a47143717031))).map Grid.toRows)
private def box27686_24_gram859_run0 : Option (Grid 12) := box27686_24_gram859_run0Rows.map Grid.ofRows
private theorem box27686_24_gram859_run0_eq : (box27686_24_gram858_left.bind (run row27686Orientation.signs 15 0xa094a98390739870974087a380a3a0739073a34140319740a47143717031)) = box27686_24_gram859_run0 := by decide +kernel

private theorem box27686_24_gram859_run : box27686_24_gram858_left.bind (run row27686Orientation.signs 15 0xa094a98390739870974087a380a3a0739073a34140319740a47143717031) = box27686_24_gram859_run0 :=
  box27686_24_gram859_run0_eq

def box27686_24_gram859 : Tree 12 := .close 15 0xa094a98390739870974087a380a3a0739073a34140319740a47143717031
private theorem box27686_24_gram859_checked : box27686_24_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram858_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram859_run (by decide +kernel)

private def box27686_24_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram858_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031))).map Grid.toRows)
private def box27686_24_gram860_run0 : Option (Grid 12) := box27686_24_gram860_run0Rows.map Grid.ofRows
private theorem box27686_24_gram860_run0_eq : (box27686_24_gram858_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031)) = box27686_24_gram860_run0 := by decide +kernel

private theorem box27686_24_gram860_run : box27686_24_gram858_right.bind (run row27686Orientation.signs 11 0x987387a19870974087a380a3a073a341403143717031) = box27686_24_gram860_run0 :=
  box27686_24_gram860_run0_eq

def box27686_24_gram860 : Tree 12 := .close 11 0x987387a19870974087a380a3a073a341403143717031
private theorem box27686_24_gram860_checked : box27686_24_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram858_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram860_run (by decide +kernel)

def box27686_24_gram858 : Tree 12 := .split 3 0x435154a1a471 1 7 (-133617138850039) box27686_24_gram859 box27686_24_gram860
private theorem box27686_24_gram858_checked : box27686_24_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram857_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram858_run box27686_24_gram858_left_eq box27686_24_gram858_right_eq box27686_24_gram859_checked box27686_24_gram860_checked

private def box27686_24_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram857_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_24_gram861_run0 : Option (Grid 12) := box27686_24_gram861_run0Rows.map Grid.ofRows
private theorem box27686_24_gram861_run0_eq : (box27686_24_gram857_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941)) = box27686_24_gram861_run0 := by decide +kernel

private theorem box27686_24_gram861_run : box27686_24_gram857_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941) = box27686_24_gram861_run0 :=
  box27686_24_gram861_run0_eq

private def box27686_24_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram861_run0 0 0 1 7 (-133617138850039) false).map Grid.toRows)
private def box27686_24_gram861_left : Option (Grid 12) := box27686_24_gram861_leftRows.map Grid.ofRows
private theorem box27686_24_gram861_left_eq : splitChild? row27686Orientation.signs box27686_24_gram861_run0 0 0 1 7 (-133617138850039) false = box27686_24_gram861_left := by decide +kernel

private def box27686_24_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram861_run0 0 0 1 7 (-133617138850039) true).map Grid.toRows)
private def box27686_24_gram861_right : Option (Grid 12) := box27686_24_gram861_rightRows.map Grid.ofRows
private theorem box27686_24_gram861_right_eq : splitChild? row27686Orientation.signs box27686_24_gram861_run0 0 0 1 7 (-133617138850039) true = box27686_24_gram861_right := by decide +kernel

private def box27686_24_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram861_left.bind (run row27686Orientation.signs 29 0xa094a9839073a321987097402130321087a380a3a273a0739073a2714031a321974021303210a273a2714351a3412130a4715471437132717031))).map Grid.toRows)
private def box27686_24_gram862_run0 : Option (Grid 12) := box27686_24_gram862_run0Rows.map Grid.ofRows
private theorem box27686_24_gram862_run0_eq : (box27686_24_gram861_left.bind (run row27686Orientation.signs 29 0xa094a9839073a321987097402130321087a380a3a273a0739073a2714031a321974021303210a273a2714351a3412130a4715471437132717031)) = box27686_24_gram862_run0 := by decide +kernel

private theorem box27686_24_gram862_run : box27686_24_gram861_left.bind (run row27686Orientation.signs 29 0xa094a9839073a321987097402130321087a380a3a273a0739073a2714031a321974021303210a273a2714351a3412130a4715471437132717031) = box27686_24_gram862_run0 :=
  box27686_24_gram862_run0_eq

def box27686_24_gram862 : Tree 12 := .close 29 0xa094a9839073a321987097402130321087a380a3a273a0739073a2714031a321974021303210a273a2714351a3412130a4715471437132717031
private theorem box27686_24_gram862_checked : box27686_24_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram861_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram862_run (by decide +kernel)

private def box27686_24_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram861_right.bind (run row27686Orientation.signs 13 0xa094a9839870a940974087a380a3a073a3414031a47143717031))).map Grid.toRows)
private def box27686_24_gram863_run0 : Option (Grid 12) := box27686_24_gram863_run0Rows.map Grid.ofRows
private theorem box27686_24_gram863_run0_eq : (box27686_24_gram861_right.bind (run row27686Orientation.signs 13 0xa094a9839870a940974087a380a3a073a3414031a47143717031)) = box27686_24_gram863_run0 := by decide +kernel

private theorem box27686_24_gram863_run : box27686_24_gram861_right.bind (run row27686Orientation.signs 13 0xa094a9839870a940974087a380a3a073a3414031a47143717031) = box27686_24_gram863_run0 :=
  box27686_24_gram863_run0_eq

def box27686_24_gram863 : Tree 12 := .close 13 0xa094a9839870a940974087a380a3a073a3414031a47143717031
private theorem box27686_24_gram863_checked : box27686_24_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram861_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram863_run (by decide +kernel)

def box27686_24_gram861 : Tree 12 := .split 7 0x4351a051507375a154a1a471a941 1 7 (-133617138850039) box27686_24_gram862 box27686_24_gram863
private theorem box27686_24_gram861_checked : box27686_24_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram857_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram861_run box27686_24_gram861_left_eq box27686_24_gram861_right_eq box27686_24_gram862_checked box27686_24_gram863_checked

def box27686_24_gram857 : Tree 12 := .split 2 0x91737031 1 10 (94769787918475) box27686_24_gram858 box27686_24_gram861
private theorem box27686_24_gram857_checked : box27686_24_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram856_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram857_run box27686_24_gram857_left_eq box27686_24_gram857_right_eq box27686_24_gram858_checked box27686_24_gram861_checked

private def box27686_24_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram856_right.bind (run row27686Orientation.signs 21 0x7031213032107132703254a1a47143715021213032107132213032102130321021303210917321733271))).map Grid.toRows)
private def box27686_24_gram864_run0 : Option (Grid 12) := box27686_24_gram864_run0Rows.map Grid.ofRows
private theorem box27686_24_gram864_run0_eq : (box27686_24_gram856_right.bind (run row27686Orientation.signs 21 0x7031213032107132703254a1a47143715021213032107132213032102130321021303210917321733271)) = box27686_24_gram864_run0 := by decide +kernel

private theorem box27686_24_gram864_run : box27686_24_gram856_right.bind (run row27686Orientation.signs 21 0x7031213032107132703254a1a47143715021213032107132213032102130321021303210917321733271) = box27686_24_gram864_run0 :=
  box27686_24_gram864_run0_eq

private def box27686_24_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram864_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram864_left : Option (Grid 12) := box27686_24_gram864_leftRows.map Grid.ofRows
private theorem box27686_24_gram864_left_eq : splitChild? row27686Orientation.signs box27686_24_gram864_run0 0 0 1 10 (94769787918475) false = box27686_24_gram864_left := by decide +kernel

private def box27686_24_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram864_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram864_right : Option (Grid 12) := box27686_24_gram864_rightRows.map Grid.ofRows
private theorem box27686_24_gram864_right_eq : splitChild? row27686Orientation.signs box27686_24_gram864_run0 0 0 1 10 (94769787918475) true = box27686_24_gram864_right := by decide +kernel

private def box27686_24_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram864_left.bind (run row27686Orientation.signs 32 0x987387a19741872191a4a98382a198a0a490987087a3a9838273a0738073a321987087a3a2738073a321974087a3a273a3414031a321a2734351a941a341a321a27354a1a471a2714351a051a341))).map Grid.toRows)
private def box27686_24_gram865_run0 : Option (Grid 12) := box27686_24_gram865_run0Rows.map Grid.ofRows
private theorem box27686_24_gram865_run0_eq : (box27686_24_gram864_left.bind (run row27686Orientation.signs 32 0x987387a19741872191a4a98382a198a0a490987087a3a9838273a0738073a321987087a3a2738073a321974087a3a273a3414031a321a2734351a941a341a321a27354a1a471a2714351a051a341)) = box27686_24_gram865_run0 := by decide +kernel

private def box27686_24_gram865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram865_run0.bind (run row27686Orientation.signs 7 0x987387a19741872191a4a98382a1))).map Grid.toRows)
private def box27686_24_gram865_run32 : Option (Grid 12) := box27686_24_gram865_run32Rows.map Grid.ofRows
private theorem box27686_24_gram865_run32_eq : (box27686_24_gram865_run0.bind (run row27686Orientation.signs 7 0x987387a19741872191a4a98382a1)) = box27686_24_gram865_run32 := by decide +kernel

private theorem box27686_24_gram865_run : box27686_24_gram864_left.bind (run row27686Orientation.signs 39 0x987387a19741872191a4a98382a198a0a490987087a3a9838273a0738073a321987087a3a2738073a321974087a3a273a3414031a321a2734351a941a341a321a27354a1a471a2714351a051a341) = box27686_24_gram865_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x987387a19741872191a4a98382a198a0a490987087a3a9838273a0738073a321987087a3a2738073a321974087a3a273a3414031a321a2734351a941a341a321a27354a1a471a2714351a051a341 box27686_24_gram865_run0_eq (box27686_24_gram865_run32_eq)

def box27686_24_gram865 : Tree 12 := .close 39 0x987387a19741872191a4a98382a198a0a490987087a3a9838273a0738073a321987087a3a2738073a321974087a3a273a3414031a321a2734351a941a341a321a27354a1a471a2714351a051a341
private theorem box27686_24_gram865_checked : box27686_24_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram864_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram865_run (by decide +kernel)

private def box27686_24_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram864_right.bind (run row27686Orientation.signs 32 0xa741a490a98071a890a88094a084a174807384a1a48187a084a0a4908490879384938193a9839873807398a087a09870a983807387a09870807387a3a321a9409740a273a073a3414031a321a2734351a341a321a27354a1a4714351a051a941a341))).map Grid.toRows)
private def box27686_24_gram866_run0 : Option (Grid 12) := box27686_24_gram866_run0Rows.map Grid.ofRows
private theorem box27686_24_gram866_run0_eq : (box27686_24_gram864_right.bind (run row27686Orientation.signs 32 0xa741a490a98071a890a88094a084a174807384a1a48187a084a0a4908490879384938193a9839873807398a087a09870a983807387a09870807387a3a321a9409740a273a073a3414031a321a2734351a341a321a27354a1a4714351a051a941a341)) = box27686_24_gram866_run0 := by decide +kernel

private def box27686_24_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram866_run0.bind (run row27686Orientation.signs 17 0xa741a490a98071a890a88094a084a174807384a1a48187a084a0a490849087938493))).map Grid.toRows)
private def box27686_24_gram866_run32 : Option (Grid 12) := box27686_24_gram866_run32Rows.map Grid.ofRows
private theorem box27686_24_gram866_run32_eq : (box27686_24_gram866_run0.bind (run row27686Orientation.signs 17 0xa741a490a98071a890a88094a084a174807384a1a48187a084a0a490849087938493)) = box27686_24_gram866_run32 := by decide +kernel

private theorem box27686_24_gram866_run : box27686_24_gram864_right.bind (run row27686Orientation.signs 49 0xa741a490a98071a890a88094a084a174807384a1a48187a084a0a4908490879384938193a9839873807398a087a09870a983807387a09870807387a3a321a9409740a273a073a3414031a321a2734351a341a321a27354a1a4714351a051a941a341) = box27686_24_gram866_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa741a490a98071a890a88094a084a174807384a1a48187a084a0a4908490879384938193a9839873807398a087a09870a983807387a09870807387a3a321a9409740a273a073a3414031a321a2734351a341a321a27354a1a4714351a051a941a341 box27686_24_gram866_run0_eq (box27686_24_gram866_run32_eq)

def box27686_24_gram866 : Tree 12 := .close 49 0xa741a490a98071a890a88094a084a174807384a1a48187a084a0a4908490879384938193a9839873807398a087a09870a983807387a09870807387a3a321a9409740a273a073a3414031a321a2734351a341a321a27354a1a4714351a051a941a341
private theorem box27686_24_gram866_checked : box27686_24_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram864_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram866_run (by decide +kernel)

def box27686_24_gram864 : Tree 12 := .split 21 0x7031213032107132703254a1a47143715021213032107132213032102130321021303210917321733271 1 10 (94769787918475) box27686_24_gram865 box27686_24_gram866
private theorem box27686_24_gram864_checked : box27686_24_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram856_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram864_run box27686_24_gram864_left_eq box27686_24_gram864_right_eq box27686_24_gram865_checked box27686_24_gram866_checked

def box27686_24_gram856 : Tree 12 := .split 1 0x9741 3 7 (42905690736319) box27686_24_gram857 box27686_24_gram864
private theorem box27686_24_gram856_checked : box27686_24_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram854_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram856_run box27686_24_gram856_left_eq box27686_24_gram856_right_eq box27686_24_gram857_checked box27686_24_gram864_checked

def box27686_24_gram854 : Tree 12 := .split 0 0x0 1 7 (-149737280970261) box27686_24_gram855 box27686_24_gram856
private theorem box27686_24_gram854_checked : box27686_24_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram838_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram854_run box27686_24_gram854_left_eq box27686_24_gram854_right_eq box27686_24_gram855_checked box27686_24_gram856_checked

def box27686_24_gram838 : Tree 12 := .split 0 0x0 1 10 (72042579107136) box27686_24_gram839 box27686_24_gram854
private theorem box27686_24_gram838_checked : box27686_24_gram838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram837_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram838_run box27686_24_gram838_left_eq box27686_24_gram838_right_eq box27686_24_gram839_checked box27686_24_gram854_checked

private def box27686_24_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram837_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_24_gram867_run0 : Option (Grid 12) := box27686_24_gram867_run0Rows.map Grid.ofRows
private theorem box27686_24_gram867_run0_eq : (box27686_24_gram837_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_24_gram867_run0 := by decide +kernel

private theorem box27686_24_gram867_run : box27686_24_gram837_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_24_gram867_run0 :=
  box27686_24_gram867_run0_eq

def box27686_24_gram867 : Tree 12 := .close 3 0x321021733271
private theorem box27686_24_gram867_checked : box27686_24_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram837_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram867_run (by decide +kernel)

def box27686_24_gram837 : Tree 12 := .split 0 0x0 3 7 (66548568056155) box27686_24_gram838 box27686_24_gram867
private theorem box27686_24_gram837_checked : box27686_24_gram837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram836_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram837_run box27686_24_gram837_left_eq box27686_24_gram837_right_eq box27686_24_gram838_checked box27686_24_gram867_checked

private theorem box27686_24_gram868_run : box27686_24_gram836_right.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram836_right :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram836_right

private def box27686_24_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram836_right 0 0 3 7 (66548568056155) false).map Grid.toRows)
private def box27686_24_gram868_left : Option (Grid 12) := box27686_24_gram868_leftRows.map Grid.ofRows
private theorem box27686_24_gram868_left_eq : splitChild? row27686Orientation.signs box27686_24_gram836_right 0 0 3 7 (66548568056155) false = box27686_24_gram868_left := by decide +kernel

private def box27686_24_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram836_right 0 0 3 7 (66548568056155) true).map Grid.toRows)
private def box27686_24_gram868_right : Option (Grid 12) := box27686_24_gram868_rightRows.map Grid.ofRows
private theorem box27686_24_gram868_right_eq : splitChild? row27686Orientation.signs box27686_24_gram836_right 0 0 3 7 (66548568056155) true = box27686_24_gram868_right := by decide +kernel

private def box27686_24_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram868_left.bind (run row27686Orientation.signs 2 0x71307031))).map Grid.toRows)
private def box27686_24_gram869_run0 : Option (Grid 12) := box27686_24_gram869_run0Rows.map Grid.ofRows
private theorem box27686_24_gram869_run0_eq : (box27686_24_gram868_left.bind (run row27686Orientation.signs 2 0x71307031)) = box27686_24_gram869_run0 := by decide +kernel

private theorem box27686_24_gram869_run : box27686_24_gram868_left.bind (run row27686Orientation.signs 2 0x71307031) = box27686_24_gram869_run0 :=
  box27686_24_gram869_run0_eq

private def box27686_24_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram869_run0 0 0 1 10 (162951414352494) false).map Grid.toRows)
private def box27686_24_gram869_left : Option (Grid 12) := box27686_24_gram869_leftRows.map Grid.ofRows
private theorem box27686_24_gram869_left_eq : splitChild? row27686Orientation.signs box27686_24_gram869_run0 0 0 1 10 (162951414352494) false = box27686_24_gram869_left := by decide +kernel

private def box27686_24_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram869_run0 0 0 1 10 (162951414352494) true).map Grid.toRows)
private def box27686_24_gram869_right : Option (Grid 12) := box27686_24_gram869_rightRows.map Grid.ofRows
private theorem box27686_24_gram869_right_eq : splitChild? row27686Orientation.signs box27686_24_gram869_run0 0 0 1 10 (162951414352494) true = box27686_24_gram869_right := by decide +kernel

private theorem box27686_24_gram870_run : box27686_24_gram869_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram869_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram869_left

private def box27686_24_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram869_left 0 0 1 7 (-149737280970261) false).map Grid.toRows)
private def box27686_24_gram870_left : Option (Grid 12) := box27686_24_gram870_leftRows.map Grid.ofRows
private theorem box27686_24_gram870_left_eq : splitChild? row27686Orientation.signs box27686_24_gram869_left 0 0 1 7 (-149737280970261) false = box27686_24_gram870_left := by decide +kernel

private def box27686_24_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram869_left 0 0 1 7 (-149737280970261) true).map Grid.toRows)
private def box27686_24_gram870_right : Option (Grid 12) := box27686_24_gram870_rightRows.map Grid.ofRows
private theorem box27686_24_gram870_right_eq : splitChild? row27686Orientation.signs box27686_24_gram869_left 0 0 1 7 (-149737280970261) true = box27686_24_gram870_right := by decide +kernel

private def box27686_24_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram870_left.bind (run row27686Orientation.signs 6 0x71a5713275a1327175317321))).map Grid.toRows)
private def box27686_24_gram871_run0 : Option (Grid 12) := box27686_24_gram871_run0Rows.map Grid.ofRows
private theorem box27686_24_gram871_run0_eq : (box27686_24_gram870_left.bind (run row27686Orientation.signs 6 0x71a5713275a1327175317321)) = box27686_24_gram871_run0 := by decide +kernel

private theorem box27686_24_gram871_run : box27686_24_gram870_left.bind (run row27686Orientation.signs 6 0x71a5713275a1327175317321) = box27686_24_gram871_run0 :=
  box27686_24_gram871_run0_eq

def box27686_24_gram871 : Tree 12 := .close 6 0x71a5713275a1327175317321
private theorem box27686_24_gram871_checked : box27686_24_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram870_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram871_run (by decide +kernel)

private def box27686_24_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram870_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741))).map Grid.toRows)
private def box27686_24_gram872_run0 : Option (Grid 12) := box27686_24_gram872_run0Rows.map Grid.ofRows
private theorem box27686_24_gram872_run0_eq : (box27686_24_gram870_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741)) = box27686_24_gram872_run0 := by decide +kernel

private theorem box27686_24_gram872_run : box27686_24_gram870_right.bind (run row27686Orientation.signs 4 0xa94175a1a4719741) = box27686_24_gram872_run0 :=
  box27686_24_gram872_run0_eq

private def box27686_24_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram872_run0 0 0 3 7 (42905690736319) false).map Grid.toRows)
private def box27686_24_gram872_left : Option (Grid 12) := box27686_24_gram872_leftRows.map Grid.ofRows
private theorem box27686_24_gram872_left_eq : splitChild? row27686Orientation.signs box27686_24_gram872_run0 0 0 3 7 (42905690736319) false = box27686_24_gram872_left := by decide +kernel

private def box27686_24_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram872_run0 0 0 3 7 (42905690736319) true).map Grid.toRows)
private def box27686_24_gram872_right : Option (Grid 12) := box27686_24_gram872_rightRows.map Grid.ofRows
private theorem box27686_24_gram872_right_eq : splitChild? row27686Orientation.signs box27686_24_gram872_run0 0 0 3 7 (42905690736319) true = box27686_24_gram872_right := by decide +kernel

private def box27686_24_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram872_left.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_24_gram873_run0 : Option (Grid 12) := box27686_24_gram873_run0Rows.map Grid.ofRows
private theorem box27686_24_gram873_run0_eq : (box27686_24_gram872_left.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_24_gram873_run0 := by decide +kernel

private theorem box27686_24_gram873_run : box27686_24_gram872_left.bind (run row27686Orientation.signs 2 0x50737031) = box27686_24_gram873_run0 :=
  box27686_24_gram873_run0_eq

private def box27686_24_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram873_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
private def box27686_24_gram873_left : Option (Grid 12) := box27686_24_gram873_leftRows.map Grid.ofRows
private theorem box27686_24_gram873_left_eq : splitChild? row27686Orientation.signs box27686_24_gram873_run0 0 0 1 10 (140224205541154) false = box27686_24_gram873_left := by decide +kernel

private def box27686_24_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram873_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
private def box27686_24_gram873_right : Option (Grid 12) := box27686_24_gram873_rightRows.map Grid.ofRows
private theorem box27686_24_gram873_right_eq : splitChild? row27686Orientation.signs box27686_24_gram873_run0 0 0 1 10 (140224205541154) true = box27686_24_gram873_right := by decide +kernel

private def box27686_24_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram873_left.bind (run row27686Orientation.signs 4 0x435175a154a1a051))).map Grid.toRows)
private def box27686_24_gram874_run0 : Option (Grid 12) := box27686_24_gram874_run0Rows.map Grid.ofRows
private theorem box27686_24_gram874_run0_eq : (box27686_24_gram873_left.bind (run row27686Orientation.signs 4 0x435175a154a1a051)) = box27686_24_gram874_run0 := by decide +kernel

private theorem box27686_24_gram874_run : box27686_24_gram873_left.bind (run row27686Orientation.signs 4 0x435175a154a1a051) = box27686_24_gram874_run0 :=
  box27686_24_gram874_run0_eq

private def box27686_24_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram874_run0 0 0 1 7 (-133617138850039) false).map Grid.toRows)
private def box27686_24_gram874_left : Option (Grid 12) := box27686_24_gram874_leftRows.map Grid.ofRows
private theorem box27686_24_gram874_left_eq : splitChild? row27686Orientation.signs box27686_24_gram874_run0 0 0 1 7 (-133617138850039) false = box27686_24_gram874_left := by decide +kernel

private def box27686_24_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram874_run0 0 0 1 7 (-133617138850039) true).map Grid.toRows)
private def box27686_24_gram874_right : Option (Grid 12) := box27686_24_gram874_rightRows.map Grid.ofRows
private theorem box27686_24_gram874_right_eq : splitChild? row27686Orientation.signs box27686_24_gram874_run0 0 0 1 7 (-133617138850039) true = box27686_24_gram874_right := by decide +kernel

private def box27686_24_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram874_left.bind (run row27686Orientation.signs 32 0xa983a34198a0a490a940a094a9839073435140319870a9409740a37587a380a3a0739073547153714351a34140319740a37575a1a47154715371437175317031))).map Grid.toRows)
private def box27686_24_gram875_run0 : Option (Grid 12) := box27686_24_gram875_run0Rows.map Grid.ofRows
private theorem box27686_24_gram875_run0_eq : (box27686_24_gram874_left.bind (run row27686Orientation.signs 32 0xa983a34198a0a490a940a094a9839073435140319870a9409740a37587a380a3a0739073547153714351a34140319740a37575a1a47154715371437175317031)) = box27686_24_gram875_run0 := by decide +kernel

private theorem box27686_24_gram875_run : box27686_24_gram874_left.bind (run row27686Orientation.signs 32 0xa983a34198a0a490a940a094a9839073435140319870a9409740a37587a380a3a0739073547153714351a34140319740a37575a1a47154715371437175317031) = box27686_24_gram875_run0 :=
  box27686_24_gram875_run0_eq

def box27686_24_gram875 : Tree 12 := .close 32 0xa983a34198a0a490a940a094a9839073435140319870a9409740a37587a380a3a0739073547153714351a34140319740a37575a1a47154715371437175317031
private theorem box27686_24_gram875_checked : box27686_24_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram874_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram875_run (by decide +kernel)

private def box27686_24_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram874_right.bind (run row27686Orientation.signs 7 0x87a3a3415041403175a1a4714371))).map Grid.toRows)
private def box27686_24_gram876_run0 : Option (Grid 12) := box27686_24_gram876_run0Rows.map Grid.ofRows
private theorem box27686_24_gram876_run0_eq : (box27686_24_gram874_right.bind (run row27686Orientation.signs 7 0x87a3a3415041403175a1a4714371)) = box27686_24_gram876_run0 := by decide +kernel

private theorem box27686_24_gram876_run : box27686_24_gram874_right.bind (run row27686Orientation.signs 7 0x87a3a3415041403175a1a4714371) = box27686_24_gram876_run0 :=
  box27686_24_gram876_run0_eq

private def box27686_24_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram876_run0 0 0 3 7 (31084252076401) false).map Grid.toRows)
private def box27686_24_gram876_left : Option (Grid 12) := box27686_24_gram876_leftRows.map Grid.ofRows
private theorem box27686_24_gram876_left_eq : splitChild? row27686Orientation.signs box27686_24_gram876_run0 0 0 3 7 (31084252076401) false = box27686_24_gram876_left := by decide +kernel

private def box27686_24_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram876_run0 0 0 3 7 (31084252076401) true).map Grid.toRows)
private def box27686_24_gram876_right : Option (Grid 12) := box27686_24_gram876_rightRows.map Grid.ofRows
private theorem box27686_24_gram876_right_eq : splitChild? row27686Orientation.signs box27686_24_gram876_run0 0 0 3 7 (31084252076401) true = box27686_24_gram876_right := by decide +kernel

private def box27686_24_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram876_left.bind (run row27686Orientation.signs 22 0x73a88793a34198a0a490a9409840974084a787938493a983a07390738073a3419870974087a3807343717031))).map Grid.toRows)
private def box27686_24_gram877_run0 : Option (Grid 12) := box27686_24_gram877_run0Rows.map Grid.ofRows
private theorem box27686_24_gram877_run0_eq : (box27686_24_gram876_left.bind (run row27686Orientation.signs 22 0x73a88793a34198a0a490a9409840974084a787938493a983a07390738073a3419870974087a3807343717031)) = box27686_24_gram877_run0 := by decide +kernel

private theorem box27686_24_gram877_run : box27686_24_gram876_left.bind (run row27686Orientation.signs 22 0x73a88793a34198a0a490a9409840974084a787938493a983a07390738073a3419870974087a3807343717031) = box27686_24_gram877_run0 :=
  box27686_24_gram877_run0_eq

def box27686_24_gram877 : Tree 12 := .close 22 0x73a88793a34198a0a490a9409840974084a787938493a983a07390738073a3419870974087a3807343717031
private theorem box27686_24_gram877_checked : box27686_24_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram876_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram877_run (by decide +kernel)

private def box27686_24_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram876_right.bind (run row27686Orientation.signs 29 0xa094a98390737051a341a4909740a983a0739073a34198a0a490a9409740a983a0739073a34140319870974087a3807350734371705175317031))).map Grid.toRows)
private def box27686_24_gram878_run0 : Option (Grid 12) := box27686_24_gram878_run0Rows.map Grid.ofRows
private theorem box27686_24_gram878_run0_eq : (box27686_24_gram876_right.bind (run row27686Orientation.signs 29 0xa094a98390737051a341a4909740a983a0739073a34198a0a490a9409740a983a0739073a34140319870974087a3807350734371705175317031)) = box27686_24_gram878_run0 := by decide +kernel

private theorem box27686_24_gram878_run : box27686_24_gram876_right.bind (run row27686Orientation.signs 29 0xa094a98390737051a341a4909740a983a0739073a34198a0a490a9409740a983a0739073a34140319870974087a3807350734371705175317031) = box27686_24_gram878_run0 :=
  box27686_24_gram878_run0_eq

def box27686_24_gram878 : Tree 12 := .close 29 0xa094a98390737051a341a4909740a983a0739073a34198a0a490a9409740a983a0739073a34140319870974087a3807350734371705175317031
private theorem box27686_24_gram878_checked : box27686_24_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram876_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram878_run (by decide +kernel)

def box27686_24_gram876 : Tree 12 := .split 7 0x87a3a3415041403175a1a4714371 3 7 (31084252076401) box27686_24_gram877 box27686_24_gram878
private theorem box27686_24_gram876_checked : box27686_24_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram874_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram876_run box27686_24_gram876_left_eq box27686_24_gram876_right_eq box27686_24_gram877_checked box27686_24_gram878_checked

def box27686_24_gram874 : Tree 12 := .split 4 0x435175a154a1a051 1 7 (-133617138850039) box27686_24_gram875 box27686_24_gram876
private theorem box27686_24_gram874_checked : box27686_24_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram873_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram874_run box27686_24_gram874_left_eq box27686_24_gram874_right_eq box27686_24_gram875_checked box27686_24_gram876_checked

private def box27686_24_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram873_right.bind (run row27686Orientation.signs 2 0x435154a1))).map Grid.toRows)
private def box27686_24_gram879_run0 : Option (Grid 12) := box27686_24_gram879_run0Rows.map Grid.ofRows
private theorem box27686_24_gram879_run0_eq : (box27686_24_gram873_right.bind (run row27686Orientation.signs 2 0x435154a1)) = box27686_24_gram879_run0 := by decide +kernel

private theorem box27686_24_gram879_run : box27686_24_gram873_right.bind (run row27686Orientation.signs 2 0x435154a1) = box27686_24_gram879_run0 :=
  box27686_24_gram879_run0_eq

private def box27686_24_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram879_run0 0 0 1 7 (-133617138850039) false).map Grid.toRows)
private def box27686_24_gram879_left : Option (Grid 12) := box27686_24_gram879_leftRows.map Grid.ofRows
private theorem box27686_24_gram879_left_eq : splitChild? row27686Orientation.signs box27686_24_gram879_run0 0 0 1 7 (-133617138850039) false = box27686_24_gram879_left := by decide +kernel

private def box27686_24_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram879_run0 0 0 1 7 (-133617138850039) true).map Grid.toRows)
private def box27686_24_gram879_right : Option (Grid 12) := box27686_24_gram879_rightRows.map Grid.ofRows
private theorem box27686_24_gram879_right_eq : splitChild? row27686Orientation.signs box27686_24_gram879_run0 0 0 1 7 (-133617138850039) true = box27686_24_gram879_right := by decide +kernel

private def box27686_24_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram879_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_24_gram880_run0 : Option (Grid 12) := box27686_24_gram880_run0Rows.map Grid.ofRows
private theorem box27686_24_gram880_run0_eq : (box27686_24_gram879_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_24_gram880_run0 := by decide +kernel

private theorem box27686_24_gram880_run : box27686_24_gram879_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_24_gram880_run0 :=
  box27686_24_gram880_run0_eq

def box27686_24_gram880 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_24_gram880_checked : box27686_24_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram879_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram880_run (by decide +kernel)

private def box27686_24_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram879_right.bind (run row27686Orientation.signs 28 0x84a787938493984084a787938493984084a7849398a370515031a940974087a375a380a3a07353717051a3414031507375a1a47143717031))).map Grid.toRows)
private def box27686_24_gram881_run0 : Option (Grid 12) := box27686_24_gram881_run0Rows.map Grid.ofRows
private theorem box27686_24_gram881_run0_eq : (box27686_24_gram879_right.bind (run row27686Orientation.signs 28 0x84a787938493984084a787938493984084a7849398a370515031a940974087a375a380a3a07353717051a3414031507375a1a47143717031)) = box27686_24_gram881_run0 := by decide +kernel

private theorem box27686_24_gram881_run : box27686_24_gram879_right.bind (run row27686Orientation.signs 28 0x84a787938493984084a787938493984084a7849398a370515031a940974087a375a380a3a07353717051a3414031507375a1a47143717031) = box27686_24_gram881_run0 :=
  box27686_24_gram881_run0_eq

private def box27686_24_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram881_run0 0 0 3 7 (31084252076401) false).map Grid.toRows)
private def box27686_24_gram881_left : Option (Grid 12) := box27686_24_gram881_leftRows.map Grid.ofRows
private theorem box27686_24_gram881_left_eq : splitChild? row27686Orientation.signs box27686_24_gram881_run0 0 0 3 7 (31084252076401) false = box27686_24_gram881_left := by decide +kernel

private def box27686_24_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram881_run0 0 0 3 7 (31084252076401) true).map Grid.toRows)
private def box27686_24_gram881_right : Option (Grid 12) := box27686_24_gram881_rightRows.map Grid.ofRows
private theorem box27686_24_gram881_right_eq : splitChild? row27686Orientation.signs box27686_24_gram881_run0 0 0 3 7 (31084252076401) true = box27686_24_gram881_right := by decide +kernel

private def box27686_24_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram881_left.bind (run row27686Orientation.signs 11 0x987391739073974087939073403187a3437170319840))).map Grid.toRows)
private def box27686_24_gram882_run0 : Option (Grid 12) := box27686_24_gram882_run0Rows.map Grid.ofRows
private theorem box27686_24_gram882_run0_eq : (box27686_24_gram881_left.bind (run row27686Orientation.signs 11 0x987391739073974087939073403187a3437170319840)) = box27686_24_gram882_run0 := by decide +kernel

private theorem box27686_24_gram882_run : box27686_24_gram881_left.bind (run row27686Orientation.signs 11 0x987391739073974087939073403187a3437170319840) = box27686_24_gram882_run0 :=
  box27686_24_gram882_run0_eq

private def box27686_24_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram882_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram882_left : Option (Grid 12) := box27686_24_gram882_leftRows.map Grid.ofRows
private theorem box27686_24_gram882_left_eq : splitChild? row27686Orientation.signs box27686_24_gram882_run0 0 0 1 10 (151587809946824) false = box27686_24_gram882_left := by decide +kernel

private def box27686_24_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram882_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram882_right : Option (Grid 12) := box27686_24_gram882_rightRows.map Grid.ofRows
private theorem box27686_24_gram882_right_eq : splitChild? row27686Orientation.signs box27686_24_gram882_run0 0 0 1 10 (151587809946824) true = box27686_24_gram882_right := by decide +kernel

private def box27686_24_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram882_left.bind (run row27686Orientation.signs 21 0x913090a4917497a390a3a9839173a073a341a49097a3a983a073a341a490a940a983a073a471a051a341))).map Grid.toRows)
private def box27686_24_gram883_run0 : Option (Grid 12) := box27686_24_gram883_run0Rows.map Grid.ofRows
private theorem box27686_24_gram883_run0_eq : (box27686_24_gram882_left.bind (run row27686Orientation.signs 21 0x913090a4917497a390a3a9839173a073a341a49097a3a983a073a341a490a940a983a073a471a051a341)) = box27686_24_gram883_run0 := by decide +kernel

private theorem box27686_24_gram883_run : box27686_24_gram882_left.bind (run row27686Orientation.signs 21 0x913090a4917497a390a3a9839173a073a341a49097a3a983a073a341a490a940a983a073a471a051a341) = box27686_24_gram883_run0 :=
  box27686_24_gram883_run0_eq

def box27686_24_gram883 : Tree 12 := .close 21 0x913090a4917497a390a3a9839173a073a341a49097a3a983a073a341a490a940a983a073a471a051a341
private theorem box27686_24_gram883_checked : box27686_24_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram882_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram883_run (by decide +kernel)

private def box27686_24_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram882_right.bind (run row27686Orientation.signs 32 0xb753b732b26132a0b3a9a9b8b7a8b198b1a561a5ba659873b573a2732173b732a62132a0a9409740b7a8b39861a5a675b375b2658193ba739873b573a273527321739073b7924031a62192a032a0a9409740b7a8b3984375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793ba83b7839873a27352732173907354715371403132a09740b398437587a375a370a387939873a273a34132a09270974087a370a3a273a07354a1a471a051a341))).map Grid.toRows)
private def box27686_24_gram884_run0 : Option (Grid 12) := box27686_24_gram884_run0Rows.map Grid.ofRows
private theorem box27686_24_gram884_run0_eq : (box27686_24_gram882_right.bind (run row27686Orientation.signs 32 0xb753b732b26132a0b3a9a9b8b7a8b198b1a561a5ba659873b573a2732173b732a62132a0a9409740b7a8b39861a5a675b375b2658193ba739873b573a273527321739073b7924031a62192a032a0a9409740b7a8b3984375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793ba83b7839873a27352732173907354715371403132a09740b398437587a375a370a387939873a273a34132a09270974087a370a3a273a07354a1a471a051a341)) = box27686_24_gram884_run0 := by decide +kernel

private def box27686_24_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram884_run0.bind (run row27686Orientation.signs 32 0xb753b732b26132a0b3a9a9b8b7a8b198b1a561a5ba659873b573a2732173b732a62132a0a9409740b7a8b39861a5a675b375b2658193ba739873b573a273527321739073b7924031a62192a032a0a9409740b7a8b3984375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793))).map Grid.toRows)
private def box27686_24_gram884_run32 : Option (Grid 12) := box27686_24_gram884_run32Rows.map Grid.ofRows
private theorem box27686_24_gram884_run32_eq : (box27686_24_gram884_run0.bind (run row27686Orientation.signs 32 0xb753b732b26132a0b3a9a9b8b7a8b198b1a561a5ba659873b573a2732173b732a62132a0a9409740b7a8b39861a5a675b375b2658193ba739873b573a273527321739073b7924031a62192a032a0a9409740b7a8b3984375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793)) = box27686_24_gram884_run32 := by decide +kernel

private def box27686_24_gram884_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram884_run32.bind (run row27686Orientation.signs 32 0xb753b732b26132a0b3a9a9b8b7a8b198b1a561a5ba659873b573a2732173b732a62132a0a9409740b7a8b39861a5a675b375b2658193ba739873b573a273527321739073b7924031a621))).map Grid.toRows)
private def box27686_24_gram884_run64 : Option (Grid 12) := box27686_24_gram884_run64Rows.map Grid.ofRows
private theorem box27686_24_gram884_run64_eq : (box27686_24_gram884_run32.bind (run row27686Orientation.signs 32 0xb753b732b26132a0b3a9a9b8b7a8b198b1a561a5ba659873b573a2732173b732a62132a0a9409740b7a8b39861a5a675b375b2658193ba739873b573a273527321739073b7924031a621)) = box27686_24_gram884_run64 := by decide +kernel

private def box27686_24_gram884_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram884_run64.bind (run row27686Orientation.signs 5 0xb753b732b26132a0b3a9))).map Grid.toRows)
private def box27686_24_gram884_run96 : Option (Grid 12) := box27686_24_gram884_run96Rows.map Grid.ofRows
private theorem box27686_24_gram884_run96_eq : (box27686_24_gram884_run64.bind (run row27686Orientation.signs 5 0xb753b732b26132a0b3a9)) = box27686_24_gram884_run96 := by decide +kernel

private theorem box27686_24_gram884_run : box27686_24_gram882_right.bind (run row27686Orientation.signs 101 0xb753b732b26132a0b3a9a9b8b7a8b198b1a561a5ba659873b573a2732173b732a62132a0a9409740b7a8b39861a5a675b375b2658193ba739873b573a273527321739073b7924031a62192a032a0a9409740b7a8b3984375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793ba83b7839873a27352732173907354715371403132a09740b398437587a375a370a387939873a273a34132a09270974087a370a3a273a07354a1a471a051a341) = box27686_24_gram884_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0xb753b732b26132a0b3a9a9b8b7a8b198b1a561a5ba659873b573a2732173b732a62132a0a9409740b7a8b39861a5a675b375b2658193ba739873b573a273527321739073b7924031a62192a032a0a9409740b7a8b3984375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793ba83b7839873a27352732173907354715371403132a09740b398437587a375a370a387939873a273a34132a09270974087a370a3a273a07354a1a471a051a341 box27686_24_gram884_run0_eq (run_from_eq row27686Orientation.signs 32 37 0xb753b732b26132a0b3a9a9b8b7a8b198b1a561a5ba659873b573a2732173b732a62132a0a9409740b7a8b39861a5a675b375b2658193ba739873b573a273527321739073b7924031a62192a032a0a9409740b7a8b3984375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793 box27686_24_gram884_run32_eq (run_from_eq row27686Orientation.signs 32 5 0xb753b732b26132a0b3a9a9b8b7a8b198b1a561a5ba659873b573a2732173b732a62132a0a9409740b7a8b39861a5a675b375b2658193ba739873b573a273527321739073b7924031a621 box27686_24_gram884_run64_eq (box27686_24_gram884_run96_eq)))

def box27686_24_gram884 : Tree 12 := .close 101 0xb753b732b26132a0b3a9a9b8b7a8b198b1a561a5ba659873b573a2732173b732a62132a0a9409740b7a8b39861a5a675b375b2658193ba739873b573a273527321739073b7924031a62192a032a0a9409740b7a8b3984375b26575a38793ba739873b573a27392735273217390736152547153715431403192a032a0a9409740b7a8b398437575a38793ba83b7839873a27352732173907354715371403132a09740b398437587a375a370a387939873a273a34132a09270974087a370a3a273a07354a1a471a051a341
private theorem box27686_24_gram884_checked : box27686_24_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram882_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram884_run (by decide +kernel)

def box27686_24_gram882 : Tree 12 := .split 11 0x987391739073974087939073403187a3437170319840 1 10 (151587809946824) box27686_24_gram883 box27686_24_gram884
private theorem box27686_24_gram882_checked : box27686_24_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram881_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram882_run box27686_24_gram882_left_eq box27686_24_gram882_right_eq box27686_24_gram883_checked box27686_24_gram884_checked

private def box27686_24_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram881_right.bind (run row27686Orientation.signs 19 0xa983a97398737351a341974071a5a375a17587a375a387939073537143717051753170319840))).map Grid.toRows)
private def box27686_24_gram885_run0 : Option (Grid 12) := box27686_24_gram885_run0Rows.map Grid.ofRows
private theorem box27686_24_gram885_run0_eq : (box27686_24_gram881_right.bind (run row27686Orientation.signs 19 0xa983a97398737351a341974071a5a375a17587a375a387939073537143717051753170319840)) = box27686_24_gram885_run0 := by decide +kernel

private theorem box27686_24_gram885_run : box27686_24_gram881_right.bind (run row27686Orientation.signs 19 0xa983a97398737351a341974071a5a375a17587a375a387939073537143717051753170319840) = box27686_24_gram885_run0 :=
  box27686_24_gram885_run0_eq

def box27686_24_gram885 : Tree 12 := .close 19 0xa983a97398737351a341974071a5a375a17587a375a387939073537143717051753170319840
private theorem box27686_24_gram885_checked : box27686_24_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram881_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram885_run (by decide +kernel)

def box27686_24_gram881 : Tree 12 := .split 28 0x84a787938493984084a787938493984084a7849398a370515031a940974087a375a380a3a07353717051a3414031507375a1a47143717031 3 7 (31084252076401) box27686_24_gram882 box27686_24_gram885
private theorem box27686_24_gram881_checked : box27686_24_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram879_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram881_run box27686_24_gram881_left_eq box27686_24_gram881_right_eq box27686_24_gram882_checked box27686_24_gram885_checked

def box27686_24_gram879 : Tree 12 := .split 2 0x435154a1 1 7 (-133617138850039) box27686_24_gram880 box27686_24_gram881
private theorem box27686_24_gram879_checked : box27686_24_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram873_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram879_run box27686_24_gram879_left_eq box27686_24_gram879_right_eq box27686_24_gram880_checked box27686_24_gram881_checked

def box27686_24_gram873 : Tree 12 := .split 2 0x50737031 1 10 (140224205541154) box27686_24_gram874 box27686_24_gram879
private theorem box27686_24_gram873_checked : box27686_24_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram872_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram873_run box27686_24_gram873_left_eq box27686_24_gram873_right_eq box27686_24_gram874_checked box27686_24_gram879_checked

private def box27686_24_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram872_right.bind (run row27686Orientation.signs 13 0x73212130321071a5753171a57531213071a53271753171a57531))).map Grid.toRows)
private def box27686_24_gram886_run0 : Option (Grid 12) := box27686_24_gram886_run0Rows.map Grid.ofRows
private theorem box27686_24_gram886_run0_eq : (box27686_24_gram872_right.bind (run row27686Orientation.signs 13 0x73212130321071a5753171a57531213071a53271753171a57531)) = box27686_24_gram886_run0 := by decide +kernel

private theorem box27686_24_gram886_run : box27686_24_gram872_right.bind (run row27686Orientation.signs 13 0x73212130321071a5753171a57531213071a53271753171a57531) = box27686_24_gram886_run0 :=
  box27686_24_gram886_run0_eq

def box27686_24_gram886 : Tree 12 := .close 13 0x73212130321071a5753171a57531213071a53271753171a57531
private theorem box27686_24_gram886_checked : box27686_24_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram872_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram886_run (by decide +kernel)

def box27686_24_gram872 : Tree 12 := .split 4 0xa94175a1a4719741 3 7 (42905690736319) box27686_24_gram873 box27686_24_gram886
private theorem box27686_24_gram872_checked : box27686_24_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram870_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram872_run box27686_24_gram872_left_eq box27686_24_gram872_right_eq box27686_24_gram873_checked box27686_24_gram886_checked

def box27686_24_gram870 : Tree 12 := .split 0 0x0 1 7 (-149737280970261) box27686_24_gram871 box27686_24_gram872
private theorem box27686_24_gram870_checked : box27686_24_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram869_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram870_run box27686_24_gram870_left_eq box27686_24_gram870_right_eq box27686_24_gram871_checked box27686_24_gram872_checked

private def box27686_24_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram869_right.bind (run row27686Orientation.signs 32 0x31a771a5a375a17575a371535371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a35173517153537175a37153735175a3a351))).map Grid.toRows)
private def box27686_24_gram887_run0 : Option (Grid 12) := box27686_24_gram887_run0Rows.map Grid.ofRows
private theorem box27686_24_gram887_run0_eq : (box27686_24_gram869_right.bind (run row27686Orientation.signs 32 0x31a771a5a375a17575a371535371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a35173517153537175a37153735175a3a351)) = box27686_24_gram887_run0 := by decide +kernel

private def box27686_24_gram887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram887_run0.bind (run row27686Orientation.signs 25 0x31a771a5a375a17575a371535371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a3517351))).map Grid.toRows)
private def box27686_24_gram887_run32 : Option (Grid 12) := box27686_24_gram887_run32Rows.map Grid.ofRows
private theorem box27686_24_gram887_run32_eq : (box27686_24_gram887_run0.bind (run row27686Orientation.signs 25 0x31a771a5a375a17575a371535371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a3517351)) = box27686_24_gram887_run32 := by decide +kernel

private theorem box27686_24_gram887_run : box27686_24_gram869_right.bind (run row27686Orientation.signs 57 0x31a771a5a375a17575a371535371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a35173517153537175a37153735175a3a351) = box27686_24_gram887_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x31a771a5a375a17575a371535371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a35173517153537175a37153735175a3a351 box27686_24_gram887_run0_eq (box27686_24_gram887_run32_eq)

def box27686_24_gram887 : Tree 12 := .close 57 0x31a771a5a375a17575a371535371a3517351753171a5a17575a371535371a3517351753171a5a17575a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a35173517153537175a37153735175a3a351
private theorem box27686_24_gram887_checked : box27686_24_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram869_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram887_run (by decide +kernel)

def box27686_24_gram869 : Tree 12 := .split 2 0x71307031 1 10 (162951414352494) box27686_24_gram870 box27686_24_gram887
private theorem box27686_24_gram869_checked : box27686_24_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram868_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram869_run box27686_24_gram869_left_eq box27686_24_gram869_right_eq box27686_24_gram870_checked box27686_24_gram887_checked

private def box27686_24_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram868_right.bind (run row27686Orientation.signs 3 0x71a571327531))).map Grid.toRows)
private def box27686_24_gram888_run0 : Option (Grid 12) := box27686_24_gram888_run0Rows.map Grid.ofRows
private theorem box27686_24_gram888_run0_eq : (box27686_24_gram868_right.bind (run row27686Orientation.signs 3 0x71a571327531)) = box27686_24_gram888_run0 := by decide +kernel

private theorem box27686_24_gram888_run : box27686_24_gram868_right.bind (run row27686Orientation.signs 3 0x71a571327531) = box27686_24_gram888_run0 :=
  box27686_24_gram888_run0_eq

def box27686_24_gram888 : Tree 12 := .close 3 0x71a571327531
private theorem box27686_24_gram888_checked : box27686_24_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram868_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram888_run (by decide +kernel)

def box27686_24_gram868 : Tree 12 := .split 0 0x0 3 7 (66548568056155) box27686_24_gram869 box27686_24_gram888
private theorem box27686_24_gram868_checked : box27686_24_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram836_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram868_run box27686_24_gram868_left_eq box27686_24_gram868_right_eq box27686_24_gram869_checked box27686_24_gram888_checked

def box27686_24_gram836 : Tree 12 := .split 8 0x32102130321021303210917432717531 1 10 (117496996729815) box27686_24_gram837 box27686_24_gram868
theorem box27686_24_gram836_checked : box27686_24_gram836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram835_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram836_run box27686_24_gram836_left_eq box27686_24_gram836_right_eq box27686_24_gram837_checked box27686_24_gram868_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
