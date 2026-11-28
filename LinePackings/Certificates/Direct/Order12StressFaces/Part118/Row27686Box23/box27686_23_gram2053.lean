module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_23_gram2053_run : box27686_23_gram2052_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram2052_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram2052_left

private def box27686_23_gram2053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2052_left 0 0 1 7 (-54016543947882) false).map Grid.toRows)
private def box27686_23_gram2053_left : Option (Grid 12) := box27686_23_gram2053_leftRows.map Grid.ofRows
private theorem box27686_23_gram2053_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2052_left 0 0 1 7 (-54016543947882) false = box27686_23_gram2053_left := by decide +kernel

private def box27686_23_gram2053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2052_left 0 0 1 7 (-54016543947882) true).map Grid.toRows)
private def box27686_23_gram2053_right : Option (Grid 12) := box27686_23_gram2053_rightRows.map Grid.ofRows
private theorem box27686_23_gram2053_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2052_left 0 0 1 7 (-54016543947882) true = box27686_23_gram2053_right := by decide +kernel

private def box27686_23_gram2054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2053_left.bind (run row27686Orientation.signs 3 0xa18787a18731))).map Grid.toRows)
private def box27686_23_gram2054_run0 : Option (Grid 12) := box27686_23_gram2054_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2054_run0_eq : (box27686_23_gram2053_left.bind (run row27686Orientation.signs 3 0xa18787a18731)) = box27686_23_gram2054_run0 := by decide +kernel

private theorem box27686_23_gram2054_run : box27686_23_gram2053_left.bind (run row27686Orientation.signs 3 0xa18787a18731) = box27686_23_gram2054_run0 :=
  box27686_23_gram2054_run0_eq

def box27686_23_gram2054 : Tree 12 := .close 3 0xa18787a18731
private theorem box27686_23_gram2054_checked : box27686_23_gram2054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2053_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2054_run (by decide +kernel)

private def box27686_23_gram2055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2053_right.bind (run row27686Orientation.signs 7 0xa387a28771838273914387a14371))).map Grid.toRows)
private def box27686_23_gram2055_run0 : Option (Grid 12) := box27686_23_gram2055_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2055_run0_eq : (box27686_23_gram2053_right.bind (run row27686Orientation.signs 7 0xa387a28771838273914387a14371)) = box27686_23_gram2055_run0 := by decide +kernel

private theorem box27686_23_gram2055_run : box27686_23_gram2053_right.bind (run row27686Orientation.signs 7 0xa387a28771838273914387a14371) = box27686_23_gram2055_run0 :=
  box27686_23_gram2055_run0_eq

private def box27686_23_gram2055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2055_run0 0 0 3 7 (137204055970337) false).map Grid.toRows)
private def box27686_23_gram2055_left : Option (Grid 12) := box27686_23_gram2055_leftRows.map Grid.ofRows
private theorem box27686_23_gram2055_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2055_run0 0 0 3 7 (137204055970337) false = box27686_23_gram2055_left := by decide +kernel

private def box27686_23_gram2055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2055_run0 0 0 3 7 (137204055970337) true).map Grid.toRows)
private def box27686_23_gram2055_right : Option (Grid 12) := box27686_23_gram2055_rightRows.map Grid.ofRows
private theorem box27686_23_gram2055_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2055_run0 0 0 3 7 (137204055970337) true = box27686_23_gram2055_right := by decide +kernel

private def box27686_23_gram2056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2055_left.bind (run row27686Orientation.signs 14 0xb193b183b3989831b7839183817387a19830b0838173a07380737031))).map Grid.toRows)
private def box27686_23_gram2056_run0 : Option (Grid 12) := box27686_23_gram2056_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2056_run0_eq : (box27686_23_gram2055_left.bind (run row27686Orientation.signs 14 0xb193b183b3989831b7839183817387a19830b0838173a07380737031)) = box27686_23_gram2056_run0 := by decide +kernel

private theorem box27686_23_gram2056_run : box27686_23_gram2055_left.bind (run row27686Orientation.signs 14 0xb193b183b3989831b7839183817387a19830b0838173a07380737031) = box27686_23_gram2056_run0 :=
  box27686_23_gram2056_run0_eq

private def box27686_23_gram2056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2056_run0 0 0 1 10 (48814234817367) false).map Grid.toRows)
private def box27686_23_gram2056_left : Option (Grid 12) := box27686_23_gram2056_leftRows.map Grid.ofRows
private theorem box27686_23_gram2056_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2056_run0 0 0 1 10 (48814234817367) false = box27686_23_gram2056_left := by decide +kernel

private def box27686_23_gram2056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2056_run0 0 0 1 10 (48814234817367) true).map Grid.toRows)
private def box27686_23_gram2056_right : Option (Grid 12) := box27686_23_gram2056_rightRows.map Grid.ofRows
private theorem box27686_23_gram2056_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2056_run0 0 0 1 10 (48814234817367) true = box27686_23_gram2056_right := by decide +kernel

private def box27686_23_gram2057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2056_left.bind (run row27686Orientation.signs 27 0xb072b2a1ba81b7817081a27121808270b198b098b197978387a1b78173818271983197318731903180317031918371837083817387a1))).map Grid.toRows)
private def box27686_23_gram2057_run0 : Option (Grid 12) := box27686_23_gram2057_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2057_run0_eq : (box27686_23_gram2056_left.bind (run row27686Orientation.signs 27 0xb072b2a1ba81b7817081a27121808270b198b098b197978387a1b78173818271983197318731903180317031918371837083817387a1)) = box27686_23_gram2057_run0 := by decide +kernel

private theorem box27686_23_gram2057_run : box27686_23_gram2056_left.bind (run row27686Orientation.signs 27 0xb072b2a1ba81b7817081a27121808270b198b098b197978387a1b78173818271983197318731903180317031918371837083817387a1) = box27686_23_gram2057_run0 :=
  box27686_23_gram2057_run0_eq

def box27686_23_gram2057 : Tree 12 := .close 27 0xb072b2a1ba81b7817081a27121808270b198b098b197978387a1b78173818271983197318731903180317031918371837083817387a1
private theorem box27686_23_gram2057_checked : box27686_23_gram2057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2056_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2057_run (by decide +kernel)

private def box27686_23_gram2058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2056_right.bind (run row27686Orientation.signs 13 0xb183a980b398a08170819831903171838173807387a170818731))).map Grid.toRows)
private def box27686_23_gram2058_run0 : Option (Grid 12) := box27686_23_gram2058_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2058_run0_eq : (box27686_23_gram2056_right.bind (run row27686Orientation.signs 13 0xb183a980b398a08170819831903171838173807387a170818731)) = box27686_23_gram2058_run0 := by decide +kernel

private theorem box27686_23_gram2058_run : box27686_23_gram2056_right.bind (run row27686Orientation.signs 13 0xb183a980b398a08170819831903171838173807387a170818731) = box27686_23_gram2058_run0 :=
  box27686_23_gram2058_run0_eq

private def box27686_23_gram2058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2058_run0 0 0 3 7 (125367879628442) false).map Grid.toRows)
private def box27686_23_gram2058_left : Option (Grid 12) := box27686_23_gram2058_leftRows.map Grid.ofRows
private theorem box27686_23_gram2058_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2058_run0 0 0 3 7 (125367879628442) false = box27686_23_gram2058_left := by decide +kernel

private def box27686_23_gram2058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2058_run0 0 0 3 7 (125367879628442) true).map Grid.toRows)
private def box27686_23_gram2058_right : Option (Grid 12) := box27686_23_gram2058_rightRows.map Grid.ofRows
private theorem box27686_23_gram2058_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2058_run0 0 0 3 7 (125367879628442) true = box27686_23_gram2058_right := by decide +kernel

private def box27686_23_gram2059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2058_left.bind (run row27686Orientation.signs 22 0x80738731703192a0a980b197b183b781a081a971a271b398b1979783918371832173807387a1983181733270))).map Grid.toRows)
private def box27686_23_gram2059_run0 : Option (Grid 12) := box27686_23_gram2059_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2059_run0_eq : (box27686_23_gram2058_left.bind (run row27686Orientation.signs 22 0x80738731703192a0a980b197b183b781a081a971a271b398b1979783918371832173807387a1983181733270)) = box27686_23_gram2059_run0 := by decide +kernel

private theorem box27686_23_gram2059_run : box27686_23_gram2058_left.bind (run row27686Orientation.signs 22 0x80738731703192a0a980b197b183b781a081a971a271b398b1979783918371832173807387a1983181733270) = box27686_23_gram2059_run0 :=
  box27686_23_gram2059_run0_eq

private def box27686_23_gram2059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2059_run0 0 0 1 10 (60200440474820) false).map Grid.toRows)
private def box27686_23_gram2059_left : Option (Grid 12) := box27686_23_gram2059_leftRows.map Grid.ofRows
private theorem box27686_23_gram2059_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2059_run0 0 0 1 10 (60200440474820) false = box27686_23_gram2059_left := by decide +kernel

private def box27686_23_gram2059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2059_run0 0 0 1 10 (60200440474820) true).map Grid.toRows)
private def box27686_23_gram2059_right : Option (Grid 12) := box27686_23_gram2059_rightRows.map Grid.ofRows
private theorem box27686_23_gram2059_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2059_run0 0 0 1 10 (60200440474820) true = box27686_23_gram2059_right := by decide +kernel

private def box27686_23_gram2060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2059_left.bind (run row27686Orientation.signs 18 0x90b8b072b2a1ba81b7817081ba71a2719831803121a0b198b19791837183817387a1b781))).map Grid.toRows)
private def box27686_23_gram2060_run0 : Option (Grid 12) := box27686_23_gram2060_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2060_run0_eq : (box27686_23_gram2059_left.bind (run row27686Orientation.signs 18 0x90b8b072b2a1ba81b7817081ba71a2719831803121a0b198b19791837183817387a1b781)) = box27686_23_gram2060_run0 := by decide +kernel

private theorem box27686_23_gram2060_run : box27686_23_gram2059_left.bind (run row27686Orientation.signs 18 0x90b8b072b2a1ba81b7817081ba71a2719831803121a0b198b19791837183817387a1b781) = box27686_23_gram2060_run0 :=
  box27686_23_gram2060_run0_eq

def box27686_23_gram2060 : Tree 12 := .close 18 0x90b8b072b2a1ba81b7817081ba71a2719831803121a0b198b19791837183817387a1b781
private theorem box27686_23_gram2060_checked : box27686_23_gram2060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2059_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2060_run (by decide +kernel)

private def box27686_23_gram2061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2059_right.bind (run row27686Orientation.signs 32 0x80b990b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b198b098b19791837183827381738073b79287a182a1b78192a021a0a980b1979783b781a0817081a971a271983187319031703121a0b297b1979783918371838173807387a1b781a081a271))).map Grid.toRows)
private def box27686_23_gram2061_run0 : Option (Grid 12) := box27686_23_gram2061_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2061_run0_eq : (box27686_23_gram2059_right.bind (run row27686Orientation.signs 32 0x80b990b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b198b098b19791837183827381738073b79287a182a1b78192a021a0a980b1979783b781a0817081a971a271983187319031703121a0b297b1979783918371838173807387a1b781a081a271)) = box27686_23_gram2061_run0 := by decide +kernel

private def box27686_23_gram2061_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2061_run0.bind (run row27686Orientation.signs 19 0x80b990b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b198b098b197918371838273))).map Grid.toRows)
private def box27686_23_gram2061_run32 : Option (Grid 12) := box27686_23_gram2061_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2061_run32_eq : (box27686_23_gram2061_run0.bind (run row27686Orientation.signs 19 0x80b990b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b198b098b197918371838273)) = box27686_23_gram2061_run32 := by decide +kernel

private theorem box27686_23_gram2061_run : box27686_23_gram2059_right.bind (run row27686Orientation.signs 51 0x80b990b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b198b098b19791837183827381738073b79287a182a1b78192a021a0a980b1979783b781a0817081a971a271983187319031703121a0b297b1979783918371838173807387a1b781a081a271) = box27686_23_gram2061_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x80b990b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b198b098b19791837183827381738073b79287a182a1b78192a021a0a980b1979783b781a0817081a971a271983187319031703121a0b297b1979783918371838173807387a1b781a081a271 box27686_23_gram2061_run0_eq (box27686_23_gram2061_run32_eq)

def box27686_23_gram2061 : Tree 12 := .close 51 0x80b990b8b072b781b2a0b1a0ba80b072b781b281a0817081ba71b198b098b19791837183827381738073b79287a182a1b78192a021a0a980b1979783b781a0817081a971a271983187319031703121a0b297b1979783918371838173807387a1b781a081a271
private theorem box27686_23_gram2061_checked : box27686_23_gram2061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2059_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2061_run (by decide +kernel)

def box27686_23_gram2059 : Tree 12 := .split 22 0x80738731703192a0a980b197b183b781a081a971a271b398b1979783918371832173807387a1983181733270 1 10 (60200440474820) box27686_23_gram2060 box27686_23_gram2061
private theorem box27686_23_gram2059_checked : box27686_23_gram2059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2058_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2059_run box27686_23_gram2059_left_eq box27686_23_gram2059_right_eq box27686_23_gram2060_checked box27686_23_gram2061_checked

private def box27686_23_gram2062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2058_right.bind (run row27686Orientation.signs 25 0x97b2b781b28182719731873192a0a9802180a270827082a7b197a087978391837183708381738073b781a971973187317031))).map Grid.toRows)
private def box27686_23_gram2062_run0 : Option (Grid 12) := box27686_23_gram2062_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2062_run0_eq : (box27686_23_gram2058_right.bind (run row27686Orientation.signs 25 0x97b2b781b28182719731873192a0a9802180a270827082a7b197a087978391837183708381738073b781a971973187317031)) = box27686_23_gram2062_run0 := by decide +kernel

private theorem box27686_23_gram2062_run : box27686_23_gram2058_right.bind (run row27686Orientation.signs 25 0x97b2b781b28182719731873192a0a9802180a270827082a7b197a087978391837183708381738073b781a971973187317031) = box27686_23_gram2062_run0 :=
  box27686_23_gram2062_run0_eq

def box27686_23_gram2062 : Tree 12 := .close 25 0x97b2b781b28182719731873192a0a9802180a270827082a7b197a087978391837183708381738073b781a971973187317031
private theorem box27686_23_gram2062_checked : box27686_23_gram2062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2058_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2062_run (by decide +kernel)

def box27686_23_gram2058 : Tree 12 := .split 13 0xb183a980b398a08170819831903171838173807387a170818731 3 7 (125367879628442) box27686_23_gram2059 box27686_23_gram2062
private theorem box27686_23_gram2058_checked : box27686_23_gram2058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2056_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2058_run box27686_23_gram2058_left_eq box27686_23_gram2058_right_eq box27686_23_gram2059_checked box27686_23_gram2062_checked

def box27686_23_gram2056 : Tree 12 := .split 14 0xb193b183b3989831b7839183817387a19830b0838173a07380737031 1 10 (48814234817367) box27686_23_gram2057 box27686_23_gram2058
private theorem box27686_23_gram2056_checked : box27686_23_gram2056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2055_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2056_run box27686_23_gram2056_left_eq box27686_23_gram2056_right_eq box27686_23_gram2057_checked box27686_23_gram2058_checked

private def box27686_23_gram2063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2055_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_23_gram2063_run0 : Option (Grid 12) := box27686_23_gram2063_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2063_run0_eq : (box27686_23_gram2055_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_23_gram2063_run0 := by decide +kernel

private theorem box27686_23_gram2063_run : box27686_23_gram2055_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_23_gram2063_run0 :=
  box27686_23_gram2063_run0_eq

def box27686_23_gram2063 : Tree 12 := .close 1 0x8731
private theorem box27686_23_gram2063_checked : box27686_23_gram2063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2055_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2063_run (by decide +kernel)

def box27686_23_gram2055 : Tree 12 := .split 7 0xa387a28771838273914387a14371 3 7 (137204055970337) box27686_23_gram2056 box27686_23_gram2063
private theorem box27686_23_gram2055_checked : box27686_23_gram2055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2053_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2055_run box27686_23_gram2055_left_eq box27686_23_gram2055_right_eq box27686_23_gram2056_checked box27686_23_gram2063_checked

def box27686_23_gram2053 : Tree 12 := .split 0 0x0 1 7 (-54016543947882) box27686_23_gram2054 box27686_23_gram2055
theorem box27686_23_gram2053_checked : box27686_23_gram2053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2052_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2053_run box27686_23_gram2053_left_eq box27686_23_gram2053_right_eq box27686_23_gram2054_checked box27686_23_gram2055_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
