module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram1811_run : box27686_21_gram1810_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram1810_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram1810_left

private def box27686_21_gram1811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1810_left 0 0 1 7 (-53920385570491) false).map Grid.toRows)
private def box27686_21_gram1811_left : Option (Grid 12) := box27686_21_gram1811_leftRows.map Grid.ofRows
private theorem box27686_21_gram1811_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1810_left 0 0 1 7 (-53920385570491) false = box27686_21_gram1811_left := by decide +kernel

private def box27686_21_gram1811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1810_left 0 0 1 7 (-53920385570491) true).map Grid.toRows)
private def box27686_21_gram1811_right : Option (Grid 12) := box27686_21_gram1811_rightRows.map Grid.ofRows
private theorem box27686_21_gram1811_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1810_left 0 0 1 7 (-53920385570491) true = box27686_21_gram1811_right := by decide +kernel

private def box27686_21_gram1812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1811_left.bind (run row27686Orientation.signs 3 0x71a881a78731))).map Grid.toRows)
private def box27686_21_gram1812_run0 : Option (Grid 12) := box27686_21_gram1812_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1812_run0_eq : (box27686_21_gram1811_left.bind (run row27686Orientation.signs 3 0x71a881a78731)) = box27686_21_gram1812_run0 := by decide +kernel

private theorem box27686_21_gram1812_run : box27686_21_gram1811_left.bind (run row27686Orientation.signs 3 0x71a881a78731) = box27686_21_gram1812_run0 :=
  box27686_21_gram1812_run0_eq

def box27686_21_gram1812 : Tree 12 := .close 3 0x71a881a78731
private theorem box27686_21_gram1812_checked : box27686_21_gram1812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1811_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1812_run (by decide +kernel)

private def box27686_21_gram1813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1811_right.bind (run row27686Orientation.signs 10 0x9871a387a287718382738173914387a143719731))).map Grid.toRows)
private def box27686_21_gram1813_run0 : Option (Grid 12) := box27686_21_gram1813_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1813_run0_eq : (box27686_21_gram1811_right.bind (run row27686Orientation.signs 10 0x9871a387a287718382738173914387a143719731)) = box27686_21_gram1813_run0 := by decide +kernel

private theorem box27686_21_gram1813_run : box27686_21_gram1811_right.bind (run row27686Orientation.signs 10 0x9871a387a287718382738173914387a143719731) = box27686_21_gram1813_run0 :=
  box27686_21_gram1813_run0_eq

private def box27686_21_gram1813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1813_run0 0 0 3 7 (136658976288950) false).map Grid.toRows)
private def box27686_21_gram1813_left : Option (Grid 12) := box27686_21_gram1813_leftRows.map Grid.ofRows
private theorem box27686_21_gram1813_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1813_run0 0 0 3 7 (136658976288950) false = box27686_21_gram1813_left := by decide +kernel

private def box27686_21_gram1813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1813_run0 0 0 3 7 (136658976288950) true).map Grid.toRows)
private def box27686_21_gram1813_right : Option (Grid 12) := box27686_21_gram1813_rightRows.map Grid.ofRows
private theorem box27686_21_gram1813_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1813_run0 0 0 3 7 (136658976288950) true = box27686_21_gram1813_right := by decide +kernel

private def box27686_21_gram1814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1813_left.bind (run row27686Orientation.signs 15 0xb183b398b7839831b3989273817387a198319183b0838173a07380737031))).map Grid.toRows)
private def box27686_21_gram1814_run0 : Option (Grid 12) := box27686_21_gram1814_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1814_run0_eq : (box27686_21_gram1813_left.bind (run row27686Orientation.signs 15 0xb183b398b7839831b3989273817387a198319183b0838173a07380737031)) = box27686_21_gram1814_run0 := by decide +kernel

private theorem box27686_21_gram1814_run : box27686_21_gram1813_left.bind (run row27686Orientation.signs 15 0xb183b398b7839831b3989273817387a198319183b0838173a07380737031) = box27686_21_gram1814_run0 :=
  box27686_21_gram1814_run0_eq

private def box27686_21_gram1814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1814_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram1814_left : Option (Grid 12) := box27686_21_gram1814_leftRows.map Grid.ofRows
private theorem box27686_21_gram1814_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1814_run0 0 0 1 10 (47813236682661) false = box27686_21_gram1814_left := by decide +kernel

private def box27686_21_gram1814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1814_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram1814_right : Option (Grid 12) := box27686_21_gram1814_rightRows.map Grid.ofRows
private theorem box27686_21_gram1814_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1814_run0 0 0 1 10 (47813236682661) true = box27686_21_gram1814_right := by decide +kernel

private def box27686_21_gram1815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1814_left.bind (run row27686Orientation.signs 29 0xb072b2a1ba81b7817081a27121808270b198b098b1979783918381732173b78173818271983197318731903180317031b19791837183817387a1))).map Grid.toRows)
private def box27686_21_gram1815_run0 : Option (Grid 12) := box27686_21_gram1815_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1815_run0_eq : (box27686_21_gram1814_left.bind (run row27686Orientation.signs 29 0xb072b2a1ba81b7817081a27121808270b198b098b1979783918381732173b78173818271983197318731903180317031b19791837183817387a1)) = box27686_21_gram1815_run0 := by decide +kernel

private theorem box27686_21_gram1815_run : box27686_21_gram1814_left.bind (run row27686Orientation.signs 29 0xb072b2a1ba81b7817081a27121808270b198b098b1979783918381732173b78173818271983197318731903180317031b19791837183817387a1) = box27686_21_gram1815_run0 :=
  box27686_21_gram1815_run0_eq

def box27686_21_gram1815 : Tree 12 := .close 29 0xb072b2a1ba81b7817081a27121808270b198b098b1979783918381732173b78173818271983197318731903180317031b19791837183817387a1
private theorem box27686_21_gram1815_checked : box27686_21_gram1815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1814_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1815_run (by decide +kernel)

private def box27686_21_gram1816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1814_right.bind (run row27686Orientation.signs 20 0xb183a0817081b398b1979783718387a1b78198319731873190318031b193a98391837183817387a1))).map Grid.toRows)
private def box27686_21_gram1816_run0 : Option (Grid 12) := box27686_21_gram1816_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1816_run0_eq : (box27686_21_gram1814_right.bind (run row27686Orientation.signs 20 0xb183a0817081b398b1979783718387a1b78198319731873190318031b193a98391837183817387a1)) = box27686_21_gram1816_run0 := by decide +kernel

private theorem box27686_21_gram1816_run : box27686_21_gram1814_right.bind (run row27686Orientation.signs 20 0xb183a0817081b398b1979783718387a1b78198319731873190318031b193a98391837183817387a1) = box27686_21_gram1816_run0 :=
  box27686_21_gram1816_run0_eq

private def box27686_21_gram1816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1816_run0 0 0 3 7 (124793525984646) false).map Grid.toRows)
private def box27686_21_gram1816_left : Option (Grid 12) := box27686_21_gram1816_leftRows.map Grid.ofRows
private theorem box27686_21_gram1816_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1816_run0 0 0 3 7 (124793525984646) false = box27686_21_gram1816_left := by decide +kernel

private def box27686_21_gram1816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1816_run0 0 0 3 7 (124793525984646) true).map Grid.toRows)
private def box27686_21_gram1816_right : Option (Grid 12) := box27686_21_gram1816_rightRows.map Grid.ofRows
private theorem box27686_21_gram1816_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1816_run0 0 0 3 7 (124793525984646) true = box27686_21_gram1816_right := by decide +kernel

private def box27686_21_gram1817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1816_left.bind (run row27686Orientation.signs 24 0x92a0a271a980b1972173b781a081a9713270978380737081983190317031b1839183718381738073b39887a198318173))).map Grid.toRows)
private def box27686_21_gram1817_run0 : Option (Grid 12) := box27686_21_gram1817_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1817_run0_eq : (box27686_21_gram1816_left.bind (run row27686Orientation.signs 24 0x92a0a271a980b1972173b781a081a9713270978380737081983190317031b1839183718381738073b39887a198318173)) = box27686_21_gram1817_run0 := by decide +kernel

private theorem box27686_21_gram1817_run : box27686_21_gram1816_left.bind (run row27686Orientation.signs 24 0x92a0a271a980b1972173b781a081a9713270978380737081983190317031b1839183718381738073b39887a198318173) = box27686_21_gram1817_run0 :=
  box27686_21_gram1817_run0_eq

private def box27686_21_gram1817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1817_run0 0 0 1 10 (59244553927812) false).map Grid.toRows)
private def box27686_21_gram1817_left : Option (Grid 12) := box27686_21_gram1817_leftRows.map Grid.ofRows
private theorem box27686_21_gram1817_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1817_run0 0 0 1 10 (59244553927812) false = box27686_21_gram1817_left := by decide +kernel

private def box27686_21_gram1817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1817_run0 0 0 1 10 (59244553927812) true).map Grid.toRows)
private def box27686_21_gram1817_right : Option (Grid 12) := box27686_21_gram1817_rightRows.map Grid.ofRows
private theorem box27686_21_gram1817_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1817_run0 0 0 1 10 (59244553927812) true = box27686_21_gram1817_right := by decide +kernel

private def box27686_21_gram1818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1817_left.bind (run row27686Orientation.signs 19 0x90b8b072b2a1ba81b781ba71a2718031703121a0b198b1979783918371837083817387a1b781))).map Grid.toRows)
private def box27686_21_gram1818_run0 : Option (Grid 12) := box27686_21_gram1818_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1818_run0_eq : (box27686_21_gram1817_left.bind (run row27686Orientation.signs 19 0x90b8b072b2a1ba81b781ba71a2718031703121a0b198b1979783918371837083817387a1b781)) = box27686_21_gram1818_run0 := by decide +kernel

private theorem box27686_21_gram1818_run : box27686_21_gram1817_left.bind (run row27686Orientation.signs 19 0x90b8b072b2a1ba81b781ba71a2718031703121a0b198b1979783918371837083817387a1b781) = box27686_21_gram1818_run0 :=
  box27686_21_gram1818_run0_eq

def box27686_21_gram1818 : Tree 12 := .close 19 0x90b8b072b2a1ba81b781ba71a2718031703121a0b198b1979783918371837083817387a1b781
private theorem box27686_21_gram1818_checked : box27686_21_gram1818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1817_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1818_run (by decide +kernel)

private def box27686_21_gram1819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1817_right.bind (run row27686Orientation.signs 32 0x90b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b1978073b792b28192a021a0a980b098b197978382a1b781a081a971a271983187319031703121a0b297b1979183718382738173807387a1b781a081))).map Grid.toRows)
private def box27686_21_gram1819_run0 : Option (Grid 12) := box27686_21_gram1819_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1819_run0_eq : (box27686_21_gram1817_right.bind (run row27686Orientation.signs 32 0x90b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b1978073b792b28192a021a0a980b098b197978382a1b781a081a971a271983187319031703121a0b297b1979183718382738173807387a1b781a081)) = box27686_21_gram1819_run0 := by decide +kernel

private def box27686_21_gram1819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1819_run0.bind (run row27686Orientation.signs 10 0x90b8b072b781b2a0b1a0ba80b072b781b281a081))).map Grid.toRows)
private def box27686_21_gram1819_run32 : Option (Grid 12) := box27686_21_gram1819_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1819_run32_eq : (box27686_21_gram1819_run0.bind (run row27686Orientation.signs 10 0x90b8b072b781b2a0b1a0ba80b072b781b281a081)) = box27686_21_gram1819_run32 := by decide +kernel

private theorem box27686_21_gram1819_run : box27686_21_gram1817_right.bind (run row27686Orientation.signs 42 0x90b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b1978073b792b28192a021a0a980b098b197978382a1b781a081a971a271983187319031703121a0b297b1979183718382738173807387a1b781a081) = box27686_21_gram1819_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x90b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b1978073b792b28192a021a0a980b098b197978382a1b781a081a971a271983187319031703121a0b297b1979183718382738173807387a1b781a081 box27686_21_gram1819_run0_eq (box27686_21_gram1819_run32_eq)

def box27686_21_gram1819 : Tree 12 := .close 42 0x90b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b1978073b792b28192a021a0a980b098b197978382a1b781a081a971a271983187319031703121a0b297b1979183718382738173807387a1b781a081
private theorem box27686_21_gram1819_checked : box27686_21_gram1819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1817_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1819_run (by decide +kernel)

def box27686_21_gram1817 : Tree 12 := .split 24 0x92a0a271a980b1972173b781a081a9713270978380737081983190317031b1839183718381738073b39887a198318173 1 10 (59244553927812) box27686_21_gram1818 box27686_21_gram1819
private theorem box27686_21_gram1817_checked : box27686_21_gram1817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1816_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1817_run box27686_21_gram1817_left_eq box27686_21_gram1817_right_eq box27686_21_gram1818_checked box27686_21_gram1819_checked

private def box27686_21_gram1820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1816_right.bind (run row27686Orientation.signs 25 0x97b2b781b281927182719731873192a0a9802180a270827082a7b197a087978391837183708381738073b781a97187317031))).map Grid.toRows)
private def box27686_21_gram1820_run0 : Option (Grid 12) := box27686_21_gram1820_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1820_run0_eq : (box27686_21_gram1816_right.bind (run row27686Orientation.signs 25 0x97b2b781b281927182719731873192a0a9802180a270827082a7b197a087978391837183708381738073b781a97187317031)) = box27686_21_gram1820_run0 := by decide +kernel

private theorem box27686_21_gram1820_run : box27686_21_gram1816_right.bind (run row27686Orientation.signs 25 0x97b2b781b281927182719731873192a0a9802180a270827082a7b197a087978391837183708381738073b781a97187317031) = box27686_21_gram1820_run0 :=
  box27686_21_gram1820_run0_eq

def box27686_21_gram1820 : Tree 12 := .close 25 0x97b2b781b281927182719731873192a0a9802180a270827082a7b197a087978391837183708381738073b781a97187317031
private theorem box27686_21_gram1820_checked : box27686_21_gram1820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1816_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1820_run (by decide +kernel)

def box27686_21_gram1816 : Tree 12 := .split 20 0xb183a0817081b398b1979783718387a1b78198319731873190318031b193a98391837183817387a1 3 7 (124793525984646) box27686_21_gram1817 box27686_21_gram1820
private theorem box27686_21_gram1816_checked : box27686_21_gram1816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1814_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1816_run box27686_21_gram1816_left_eq box27686_21_gram1816_right_eq box27686_21_gram1817_checked box27686_21_gram1820_checked

def box27686_21_gram1814 : Tree 12 := .split 15 0xb183b398b7839831b3989273817387a198319183b0838173a07380737031 1 10 (47813236682661) box27686_21_gram1815 box27686_21_gram1816
private theorem box27686_21_gram1814_checked : box27686_21_gram1814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1813_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1814_run box27686_21_gram1814_left_eq box27686_21_gram1814_right_eq box27686_21_gram1815_checked box27686_21_gram1816_checked

private def box27686_21_gram1821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1813_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_21_gram1821_run0 : Option (Grid 12) := box27686_21_gram1821_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1821_run0_eq : (box27686_21_gram1813_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_21_gram1821_run0 := by decide +kernel

private theorem box27686_21_gram1821_run : box27686_21_gram1813_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_21_gram1821_run0 :=
  box27686_21_gram1821_run0_eq

def box27686_21_gram1821 : Tree 12 := .close 1 0x8731
private theorem box27686_21_gram1821_checked : box27686_21_gram1821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1813_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1821_run (by decide +kernel)

def box27686_21_gram1813 : Tree 12 := .split 10 0x9871a387a287718382738173914387a143719731 3 7 (136658976288950) box27686_21_gram1814 box27686_21_gram1821
private theorem box27686_21_gram1813_checked : box27686_21_gram1813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1811_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1813_run box27686_21_gram1813_left_eq box27686_21_gram1813_right_eq box27686_21_gram1814_checked box27686_21_gram1821_checked

def box27686_21_gram1811 : Tree 12 := .split 0 0x0 1 7 (-53920385570491) box27686_21_gram1812 box27686_21_gram1813
theorem box27686_21_gram1811_checked : box27686_21_gram1811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1810_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1811_run box27686_21_gram1811_left_eq box27686_21_gram1811_right_eq box27686_21_gram1812_checked box27686_21_gram1813_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
