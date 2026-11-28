module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

/-! # Gram checks for row 12112 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_1_gram382_run : box12112_1_gram244_right.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram244_right :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram244_right

private def box12112_1_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram244_right 0 0 2 8 (-109151191377454) false).map Grid.toRows)
private def box12112_1_gram382_left : Option (Grid 12) := box12112_1_gram382_leftRows.map Grid.ofRows
private theorem box12112_1_gram382_left_eq : splitChild? row12112Orientation.signs box12112_1_gram244_right 0 0 2 8 (-109151191377454) false = box12112_1_gram382_left := by decide +kernel

private def box12112_1_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram244_right 0 0 2 8 (-109151191377454) true).map Grid.toRows)
private def box12112_1_gram382_right : Option (Grid 12) := box12112_1_gram382_rightRows.map Grid.ofRows
private theorem box12112_1_gram382_right_eq : splitChild? row12112Orientation.signs box12112_1_gram244_right 0 0 2 8 (-109151191377454) true = box12112_1_gram382_right := by decide +kernel

private theorem box12112_1_gram383_run : box12112_1_gram382_left.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram382_left :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram382_left

private def box12112_1_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram382_left 0 0 2 3 (77291723406200) false).map Grid.toRows)
private def box12112_1_gram383_left : Option (Grid 12) := box12112_1_gram383_leftRows.map Grid.ofRows
private theorem box12112_1_gram383_left_eq : splitChild? row12112Orientation.signs box12112_1_gram382_left 0 0 2 3 (77291723406200) false = box12112_1_gram383_left := by decide +kernel

private def box12112_1_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram382_left 0 0 2 3 (77291723406200) true).map Grid.toRows)
private def box12112_1_gram383_right : Option (Grid 12) := box12112_1_gram383_rightRows.map Grid.ofRows
private theorem box12112_1_gram383_right_eq : splitChild? row12112Orientation.signs box12112_1_gram382_left 0 0 2 3 (77291723406200) true = box12112_1_gram383_right := by decide +kernel

private def box12112_1_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram383_left.bind (run row12112Orientation.signs 4 0xb387b873b3626032))).map Grid.toRows)
private def box12112_1_gram384_run0 : Option (Grid 12) := box12112_1_gram384_run0Rows.map Grid.ofRows
private theorem box12112_1_gram384_run0_eq : (box12112_1_gram383_left.bind (run row12112Orientation.signs 4 0xb387b873b3626032)) = box12112_1_gram384_run0 := by decide +kernel

private theorem box12112_1_gram384_run : box12112_1_gram383_left.bind (run row12112Orientation.signs 4 0xb387b873b3626032) = box12112_1_gram384_run0 :=
  box12112_1_gram384_run0_eq

private def box12112_1_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram384_run0 0 0 3 6 (155583234677238) false).map Grid.toRows)
private def box12112_1_gram384_left : Option (Grid 12) := box12112_1_gram384_leftRows.map Grid.ofRows
private theorem box12112_1_gram384_left_eq : splitChild? row12112Orientation.signs box12112_1_gram384_run0 0 0 3 6 (155583234677238) false = box12112_1_gram384_left := by decide +kernel

private def box12112_1_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram384_run0 0 0 3 6 (155583234677238) true).map Grid.toRows)
private def box12112_1_gram384_right : Option (Grid 12) := box12112_1_gram384_rightRows.map Grid.ofRows
private theorem box12112_1_gram384_right_eq : splitChild? row12112Orientation.signs box12112_1_gram384_run0 0 0 3 6 (155583234677238) true = box12112_1_gram384_right := by decide +kernel

private def box12112_1_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram384_left.bind (run row12112Orientation.signs 32 0xb387b873b2636582b3628231213032b68673b2638163b36261322130b38732b676b3b873b263b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b2636130))).map Grid.toRows)
private def box12112_1_gram385_run0 : Option (Grid 12) := box12112_1_gram385_run0Rows.map Grid.ofRows
private theorem box12112_1_gram385_run0_eq : (box12112_1_gram384_left.bind (run row12112Orientation.signs 32 0xb387b873b2636582b3628231213032b68673b2638163b36261322130b38732b676b3b873b263b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b2636130)) = box12112_1_gram385_run0 := by decide +kernel

private def box12112_1_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram385_run0.bind (run row12112Orientation.signs 18 0xb387b873b2636582b3628231213032b68673b2638163b36261322130b38732b676b3b873))).map Grid.toRows)
private def box12112_1_gram385_run32 : Option (Grid 12) := box12112_1_gram385_run32Rows.map Grid.ofRows
private theorem box12112_1_gram385_run32_eq : (box12112_1_gram385_run0.bind (run row12112Orientation.signs 18 0xb387b873b2636582b3628231213032b68673b2638163b36261322130b38732b676b3b873)) = box12112_1_gram385_run32 := by decide +kernel

private theorem box12112_1_gram385_run : box12112_1_gram384_left.bind (run row12112Orientation.signs 50 0xb387b873b2636582b3628231213032b68673b2638163b36261322130b38732b676b3b873b263b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b2636130) = box12112_1_gram385_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb387b873b2636582b3628231213032b68673b2638163b36261322130b38732b676b3b873b263b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b2636130 box12112_1_gram385_run0_eq (box12112_1_gram385_run32_eq)

private def box12112_1_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram385_run32 0 0 2 8 (-150055265942462) false).map Grid.toRows)
private def box12112_1_gram385_left : Option (Grid 12) := box12112_1_gram385_leftRows.map Grid.ofRows
private theorem box12112_1_gram385_left_eq : splitChild? row12112Orientation.signs box12112_1_gram385_run32 0 0 2 8 (-150055265942462) false = box12112_1_gram385_left := by decide +kernel

private def box12112_1_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram385_run32 0 0 2 8 (-150055265942462) true).map Grid.toRows)
private def box12112_1_gram385_right : Option (Grid 12) := box12112_1_gram385_rightRows.map Grid.ofRows
private theorem box12112_1_gram385_right_eq : splitChild? row12112Orientation.signs box12112_1_gram385_run32 0 0 2 8 (-150055265942462) true = box12112_1_gram385_right := by decide +kernel

private def box12112_1_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram385_left.bind (run row12112Orientation.signs 32 0xa8b5b5636532813232b6b3877283b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_1_gram386_run0 : Option (Grid 12) := box12112_1_gram386_run0Rows.map Grid.ofRows
private theorem box12112_1_gram386_run0_eq : (box12112_1_gram385_left.bind (run row12112Orientation.signs 32 0xa8b5b5636532813232b6b3877283b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362)) = box12112_1_gram386_run0 := by decide +kernel

private def box12112_1_gram386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram386_run0.bind (run row12112Orientation.signs 17 0xa8b5b5636532813232b6b3877283b873b362b38732b6b873b263b362b38732b6b873))).map Grid.toRows)
private def box12112_1_gram386_run32 : Option (Grid 12) := box12112_1_gram386_run32Rows.map Grid.ofRows
private theorem box12112_1_gram386_run32_eq : (box12112_1_gram386_run0.bind (run row12112Orientation.signs 17 0xa8b5b5636532813232b6b3877283b873b362b38732b6b873b263b362b38732b6b873)) = box12112_1_gram386_run32 := by decide +kernel

private theorem box12112_1_gram386_run : box12112_1_gram385_left.bind (run row12112Orientation.signs 49 0xa8b5b5636532813232b6b3877283b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362) = box12112_1_gram386_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xa8b5b5636532813232b6b3877283b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362 box12112_1_gram386_run0_eq (box12112_1_gram386_run32_eq)

private def box12112_1_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram386_run32 0 0 3 6 (131296192493134) false).map Grid.toRows)
private def box12112_1_gram386_left : Option (Grid 12) := box12112_1_gram386_leftRows.map Grid.ofRows
private theorem box12112_1_gram386_left_eq : splitChild? row12112Orientation.signs box12112_1_gram386_run32 0 0 3 6 (131296192493134) false = box12112_1_gram386_left := by decide +kernel

private def box12112_1_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram386_run32 0 0 3 6 (131296192493134) true).map Grid.toRows)
private def box12112_1_gram386_right : Option (Grid 12) := box12112_1_gram386_rightRows.map Grid.ofRows
private theorem box12112_1_gram386_right_eq : splitChild? row12112Orientation.signs box12112_1_gram386_run32 0 0 3 6 (131296192493134) true = box12112_1_gram386_right := by decide +kernel

private def box12112_1_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram386_left.bind (run row12112Orientation.signs 32 0x826565b3b5a3b5638653a3b2b3626532a321213053b8b38732b6a194b873b563b263a2539172b3626532a132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a721a3b853b8a3b7b387a8b5a2857285a19476b372b3b583b873b5637563b263b36291628152513292718231a7215120b387a8b5a2857285a19476b372b3b873b5637563b263506391626532813261326032927182312130))).map Grid.toRows)
private def box12112_1_gram387_run0 : Option (Grid 12) := box12112_1_gram387_run0Rows.map Grid.ofRows
private theorem box12112_1_gram387_run0_eq : (box12112_1_gram386_left.bind (run row12112Orientation.signs 32 0x826565b3b5a3b5638653a3b2b3626532a321213053b8b38732b6a194b873b563b263a2539172b3626532a132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a721a3b853b8a3b7b387a8b5a2857285a19476b372b3b583b873b5637563b263b36291628152513292718231a7215120b387a8b5a2857285a19476b372b3b873b5637563b263506391626532813261326032927182312130)) = box12112_1_gram387_run0 := by decide +kernel

private def box12112_1_gram387_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram387_run0.bind (run row12112Orientation.signs 32 0x826565b3b5a3b5638653a3b2b3626532a321213053b8b38732b6a194b873b563b263a2539172b3626532a132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a721a3b853b8a3b7b387a8b5a2857285a19476b372b3b583))).map Grid.toRows)
private def box12112_1_gram387_run32 : Option (Grid 12) := box12112_1_gram387_run32Rows.map Grid.ofRows
private theorem box12112_1_gram387_run32_eq : (box12112_1_gram387_run0.bind (run row12112Orientation.signs 32 0x826565b3b5a3b5638653a3b2b3626532a321213053b8b38732b6a194b873b563b263a2539172b3626532a132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a721a3b853b8a3b7b387a8b5a2857285a19476b372b3b583)) = box12112_1_gram387_run32 := by decide +kernel

private def box12112_1_gram387_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram387_run32.bind (run row12112Orientation.signs 25 0x826565b3b5a3b5638653a3b2b3626532a321213053b8b38732b6a194b873b563b263a2539172b3626532a132a3212130a3b8))).map Grid.toRows)
private def box12112_1_gram387_run64 : Option (Grid 12) := box12112_1_gram387_run64Rows.map Grid.ofRows
private theorem box12112_1_gram387_run64_eq : (box12112_1_gram387_run32.bind (run row12112Orientation.signs 25 0x826565b3b5a3b5638653a3b2b3626532a321213053b8b38732b6a194b873b563b263a2539172b3626532a132a3212130a3b8)) = box12112_1_gram387_run64 := by decide +kernel

private theorem box12112_1_gram387_run : box12112_1_gram386_left.bind (run row12112Orientation.signs 89 0x826565b3b5a3b5638653a3b2b3626532a321213053b8b38732b6a194b873b563b263a2539172b3626532a132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a721a3b853b8a3b7b387a8b5a2857285a19476b372b3b583b873b5637563b263b36291628152513292718231a7215120b387a8b5a2857285a19476b372b3b873b5637563b263506391626532813261326032927182312130) = box12112_1_gram387_run64 :=
  run_from_eq row12112Orientation.signs 32 57 0x826565b3b5a3b5638653a3b2b3626532a321213053b8b38732b6a194b873b563b263a2539172b3626532a132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a721a3b853b8a3b7b387a8b5a2857285a19476b372b3b583b873b5637563b263b36291628152513292718231a7215120b387a8b5a2857285a19476b372b3b873b5637563b263506391626532813261326032927182312130 box12112_1_gram387_run0_eq (run_from_eq row12112Orientation.signs 32 25 0x826565b3b5a3b5638653a3b2b3626532a321213053b8b38732b6a194b873b563b263a2539172b3626532a132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a721a3b853b8a3b7b387a8b5a2857285a19476b372b3b583 box12112_1_gram387_run32_eq (box12112_1_gram387_run64_eq))

def box12112_1_gram387 : Tree 12 := .close 89 0x826565b3b5a3b5638653a3b2b3626532a321213053b8b38732b6a194b873b563b263a2539172b3626532a132a3212130a3b853b8a2b8a3b7b38732b6a8b5a2857285a19472b3b583b873b5637563b2639172b3626532a1328231a721a3b853b8a3b7b387a8b5a2857285a19476b372b3b583b873b5637563b263b36291628152513292718231a7215120b387a8b5a2857285a19476b372b3b873b5637563b263506391626532813261326032927182312130
private theorem box12112_1_gram387_checked : box12112_1_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram386_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram387_run (by decide +kernel)

private def box12112_1_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram386_right.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_1_gram388_run0 : Option (Grid 12) := box12112_1_gram388_run0Rows.map Grid.ofRows
private theorem box12112_1_gram388_run0_eq : (box12112_1_gram386_right.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_1_gram388_run0 := by decide +kernel

private theorem box12112_1_gram388_run : box12112_1_gram386_right.bind (run row12112Orientation.signs 2 0x803232b6) = box12112_1_gram388_run0 :=
  box12112_1_gram388_run0_eq

def box12112_1_gram388 : Tree 12 := .close 2 0x803232b6
private theorem box12112_1_gram388_checked : box12112_1_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram386_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram388_run (by decide +kernel)

def box12112_1_gram386 : Tree 12 := .split 49 0xa8b5b5636532813232b6b3877283b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362 3 6 (131296192493134) box12112_1_gram387 box12112_1_gram388
private theorem box12112_1_gram386_checked : box12112_1_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram385_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram386_run box12112_1_gram386_left_eq box12112_1_gram386_right_eq box12112_1_gram387_checked box12112_1_gram388_checked

private def box12112_1_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram385_right.bind (run row12112Orientation.signs 32 0x728575b8b563653232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_1_gram389_run0 : Option (Grid 12) := box12112_1_gram389_run0Rows.map Grid.ofRows
private theorem box12112_1_gram389_run0_eq : (box12112_1_gram385_right.bind (run row12112Orientation.signs 32 0x728575b8b563653232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362)) = box12112_1_gram389_run0 := by decide +kernel

private def box12112_1_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram389_run0.bind (run row12112Orientation.signs 16 0x728575b8b563653232b6b387b873b362b38732b6b873b263b362b38732b6b873))).map Grid.toRows)
private def box12112_1_gram389_run32 : Option (Grid 12) := box12112_1_gram389_run32Rows.map Grid.ofRows
private theorem box12112_1_gram389_run32_eq : (box12112_1_gram389_run0.bind (run row12112Orientation.signs 16 0x728575b8b563653232b6b387b873b362b38732b6b873b263b362b38732b6b873)) = box12112_1_gram389_run32 := by decide +kernel

private theorem box12112_1_gram389_run : box12112_1_gram385_right.bind (run row12112Orientation.signs 48 0x728575b8b563653232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362) = box12112_1_gram389_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x728575b8b563653232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362 box12112_1_gram389_run0_eq (box12112_1_gram389_run32_eq)

private def box12112_1_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram389_run32 0 0 3 6 (131296192493134) false).map Grid.toRows)
private def box12112_1_gram389_left : Option (Grid 12) := box12112_1_gram389_leftRows.map Grid.ofRows
private theorem box12112_1_gram389_left_eq : splitChild? row12112Orientation.signs box12112_1_gram389_run32 0 0 3 6 (131296192493134) false = box12112_1_gram389_left := by decide +kernel

private def box12112_1_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram389_run32 0 0 3 6 (131296192493134) true).map Grid.toRows)
private def box12112_1_gram389_right : Option (Grid 12) := box12112_1_gram389_rightRows.map Grid.ofRows
private theorem box12112_1_gram389_right_eq : splitChild? row12112Orientation.signs box12112_1_gram389_run32 0 0 3 6 (131296192493134) true = box12112_1_gram389_right := by decide +kernel

private def box12112_1_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram389_left.bind (run row12112Orientation.signs 9 0x32b6b273b372b36272857563b263726376b3))).map Grid.toRows)
private def box12112_1_gram390_run0 : Option (Grid 12) := box12112_1_gram390_run0Rows.map Grid.ofRows
private theorem box12112_1_gram390_run0_eq : (box12112_1_gram389_left.bind (run row12112Orientation.signs 9 0x32b6b273b372b36272857563b263726376b3)) = box12112_1_gram390_run0 := by decide +kernel

private theorem box12112_1_gram390_run : box12112_1_gram389_left.bind (run row12112Orientation.signs 9 0x32b6b273b372b36272857563b263726376b3) = box12112_1_gram390_run0 :=
  box12112_1_gram390_run0_eq

def box12112_1_gram390 : Tree 12 := .close 9 0x32b6b273b372b36272857563b263726376b3
private theorem box12112_1_gram390_checked : box12112_1_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram389_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram390_run (by decide +kernel)

private def box12112_1_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram389_right.bind (run row12112Orientation.signs 14 0xb372b36232b6b286728575b372b3b583b873867375637263b3627632))).map Grid.toRows)
private def box12112_1_gram391_run0 : Option (Grid 12) := box12112_1_gram391_run0Rows.map Grid.ofRows
private theorem box12112_1_gram391_run0_eq : (box12112_1_gram389_right.bind (run row12112Orientation.signs 14 0xb372b36232b6b286728575b372b3b583b873867375637263b3627632)) = box12112_1_gram391_run0 := by decide +kernel

private theorem box12112_1_gram391_run : box12112_1_gram389_right.bind (run row12112Orientation.signs 14 0xb372b36232b6b286728575b372b3b583b873867375637263b3627632) = box12112_1_gram391_run0 :=
  box12112_1_gram391_run0_eq

def box12112_1_gram391 : Tree 12 := .close 14 0xb372b36232b6b286728575b372b3b583b873867375637263b3627632
private theorem box12112_1_gram391_checked : box12112_1_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram389_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram391_run (by decide +kernel)

def box12112_1_gram389 : Tree 12 := .split 48 0x728575b8b563653232b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362 3 6 (131296192493134) box12112_1_gram390 box12112_1_gram391
private theorem box12112_1_gram389_checked : box12112_1_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram385_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram389_run box12112_1_gram389_left_eq box12112_1_gram389_right_eq box12112_1_gram390_checked box12112_1_gram391_checked

def box12112_1_gram385 : Tree 12 := .split 50 0xb387b873b2636582b3628231213032b68673b2638163b36261322130b38732b676b3b873b263b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b2636130 2 8 (-150055265942462) box12112_1_gram386 box12112_1_gram389
private theorem box12112_1_gram385_checked : box12112_1_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram384_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram385_run box12112_1_gram385_left_eq box12112_1_gram385_right_eq box12112_1_gram386_checked box12112_1_gram389_checked

private def box12112_1_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram384_right.bind (run row12112Orientation.signs 19 0x826565838673658286528231762172306130213032b6b3867285759365838673936260327630))).map Grid.toRows)
private def box12112_1_gram392_run0 : Option (Grid 12) := box12112_1_gram392_run0Rows.map Grid.ofRows
private theorem box12112_1_gram392_run0_eq : (box12112_1_gram384_right.bind (run row12112Orientation.signs 19 0x826565838673658286528231762172306130213032b6b3867285759365838673936260327630)) = box12112_1_gram392_run0 := by decide +kernel

private theorem box12112_1_gram392_run : box12112_1_gram384_right.bind (run row12112Orientation.signs 19 0x826565838673658286528231762172306130213032b6b3867285759365838673936260327630) = box12112_1_gram392_run0 :=
  box12112_1_gram392_run0_eq

def box12112_1_gram392 : Tree 12 := .close 19 0x826565838673658286528231762172306130213032b6b3867285759365838673936260327630
private theorem box12112_1_gram392_checked : box12112_1_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram384_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram392_run (by decide +kernel)

def box12112_1_gram384 : Tree 12 := .split 4 0xb387b873b3626032 3 6 (155583234677238) box12112_1_gram385 box12112_1_gram392
private theorem box12112_1_gram384_checked : box12112_1_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram383_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram384_run box12112_1_gram384_left_eq box12112_1_gram384_right_eq box12112_1_gram385_checked box12112_1_gram392_checked

private def box12112_1_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram383_right.bind (run row12112Orientation.signs 32 0x3210823121303210b3877283b873b387b8736582b362b0628132603221303210b387b296b8738673b362927182317621213061203210728361322130321072302130))).map Grid.toRows)
private def box12112_1_gram393_run0 : Option (Grid 12) := box12112_1_gram393_run0Rows.map Grid.ofRows
private theorem box12112_1_gram393_run0_eq : (box12112_1_gram383_right.bind (run row12112Orientation.signs 32 0x3210823121303210b3877283b873b387b8736582b362b0628132603221303210b387b296b8738673b362927182317621213061203210728361322130321072302130)) = box12112_1_gram393_run0 := by decide +kernel

private def box12112_1_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram393_run0.bind (run row12112Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12112_1_gram393_run32 : Option (Grid 12) := box12112_1_gram393_run32Rows.map Grid.ofRows
private theorem box12112_1_gram393_run32_eq : (box12112_1_gram393_run0.bind (run row12112Orientation.signs 1 0x3210)) = box12112_1_gram393_run32 := by decide +kernel

private theorem box12112_1_gram393_run : box12112_1_gram383_right.bind (run row12112Orientation.signs 33 0x3210823121303210b3877283b873b387b8736582b362b0628132603221303210b387b296b8738673b362927182317621213061203210728361322130321072302130) = box12112_1_gram393_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x3210823121303210b3877283b873b387b8736582b362b0628132603221303210b387b296b8738673b362927182317621213061203210728361322130321072302130 box12112_1_gram393_run0_eq (box12112_1_gram393_run32_eq)

private def box12112_1_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram393_run32 0 0 3 6 (155583234677238) false).map Grid.toRows)
private def box12112_1_gram393_left : Option (Grid 12) := box12112_1_gram393_leftRows.map Grid.ofRows
private theorem box12112_1_gram393_left_eq : splitChild? row12112Orientation.signs box12112_1_gram393_run32 0 0 3 6 (155583234677238) false = box12112_1_gram393_left := by decide +kernel

private def box12112_1_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram393_run32 0 0 3 6 (155583234677238) true).map Grid.toRows)
private def box12112_1_gram393_right : Option (Grid 12) := box12112_1_gram393_rightRows.map Grid.ofRows
private theorem box12112_1_gram393_right_eq : splitChild? row12112Orientation.signs box12112_1_gram393_run32 0 0 3 6 (155583234677238) true = box12112_1_gram393_right := by decide +kernel

private def box12112_1_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram393_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b3624031b3877285b873b263b3624391a2517521b387b873b263b3629362513292715186a194b173b26386539162516265326132))).map Grid.toRows)
private def box12112_1_gram394_run0 : Option (Grid 12) := box12112_1_gram394_run0Rows.map Grid.ofRows
private theorem box12112_1_gram394_run0_eq : (box12112_1_gram393_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b3624031b3877285b873b263b3624391a2517521b387b873b263b3629362513292715186a194b173b26386539162516265326132)) = box12112_1_gram394_run0 := by decide +kernel

private def box12112_1_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram394_run0.bind (run row12112Orientation.signs 5 0xb387b873b263b362b387))).map Grid.toRows)
private def box12112_1_gram394_run32 : Option (Grid 12) := box12112_1_gram394_run32Rows.map Grid.ofRows
private theorem box12112_1_gram394_run32_eq : (box12112_1_gram394_run0.bind (run row12112Orientation.signs 5 0xb387b873b263b362b387)) = box12112_1_gram394_run32 := by decide +kernel

private theorem box12112_1_gram394_run : box12112_1_gram393_left.bind (run row12112Orientation.signs 37 0xb387b873b263b362b387b873b263b362b387b873b263b3624031b3877285b873b263b3624391a2517521b387b873b263b3629362513292715186a194b173b26386539162516265326132) = box12112_1_gram394_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb387b873b263b362b387b873b263b362b387b873b263b3624031b3877285b873b263b3624391a2517521b387b873b263b3629362513292715186a194b173b26386539162516265326132 box12112_1_gram394_run0_eq (box12112_1_gram394_run32_eq)

private def box12112_1_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram394_run32 0 0 3 6 (131296192493134) false).map Grid.toRows)
private def box12112_1_gram394_left : Option (Grid 12) := box12112_1_gram394_leftRows.map Grid.ofRows
private theorem box12112_1_gram394_left_eq : splitChild? row12112Orientation.signs box12112_1_gram394_run32 0 0 3 6 (131296192493134) false = box12112_1_gram394_left := by decide +kernel

private def box12112_1_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram394_run32 0 0 3 6 (131296192493134) true).map Grid.toRows)
private def box12112_1_gram394_right : Option (Grid 12) := box12112_1_gram394_rightRows.map Grid.ofRows
private theorem box12112_1_gram394_right_eq : splitChild? row12112Orientation.signs box12112_1_gram394_run32 0 0 3 6 (131296192493134) true = box12112_1_gram394_right := by decide +kernel

private def box12112_1_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram394_left.bind (run row12112Orientation.signs 32 0x21b77285b1a4a194b263b372b362a152a2b1a9417521b480b1a472b3b873b263b063b372b172b362a132a3414031b480a3b772b3b873b2637263b063b372b3624391a7217683b263b3629362916261326032))).map Grid.toRows)
private def box12112_1_gram395_run0 : Option (Grid 12) := box12112_1_gram395_run0Rows.map Grid.ofRows
private theorem box12112_1_gram395_run0_eq : (box12112_1_gram394_left.bind (run row12112Orientation.signs 32 0x21b77285b1a4a194b263b372b362a152a2b1a9417521b480b1a472b3b873b263b063b372b172b362a132a3414031b480a3b772b3b873b2637263b063b372b3624391a7217683b263b3629362916261326032)) = box12112_1_gram395_run0 := by decide +kernel

private def box12112_1_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram395_run0.bind (run row12112Orientation.signs 9 0x21b77285b1a4a194b263b372b362a152a2b1))).map Grid.toRows)
private def box12112_1_gram395_run32 : Option (Grid 12) := box12112_1_gram395_run32Rows.map Grid.ofRows
private theorem box12112_1_gram395_run32_eq : (box12112_1_gram395_run0.bind (run row12112Orientation.signs 9 0x21b77285b1a4a194b263b372b362a152a2b1)) = box12112_1_gram395_run32 := by decide +kernel

private theorem box12112_1_gram395_run : box12112_1_gram394_left.bind (run row12112Orientation.signs 41 0x21b77285b1a4a194b263b372b362a152a2b1a9417521b480b1a472b3b873b263b063b372b172b362a132a3414031b480a3b772b3b873b2637263b063b372b3624391a7217683b263b3629362916261326032) = box12112_1_gram395_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x21b77285b1a4a194b263b372b362a152a2b1a9417521b480b1a472b3b873b263b063b372b172b362a132a3414031b480a3b772b3b873b2637263b063b372b3624391a7217683b263b3629362916261326032 box12112_1_gram395_run0_eq (box12112_1_gram395_run32_eq)

def box12112_1_gram395 : Tree 12 := .close 41 0x21b77285b1a4a194b263b372b362a152a2b1a9417521b480b1a472b3b873b263b063b372b172b362a132a3414031b480a3b772b3b873b2637263b063b372b3624391a7217683b263b3629362916261326032
private theorem box12112_1_gram395_checked : box12112_1_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram394_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram395_run (by decide +kernel)

private def box12112_1_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram394_right.bind (run row12112Orientation.signs 7 0x32b6b273b372b36272b3b263b362))).map Grid.toRows)
private def box12112_1_gram396_run0 : Option (Grid 12) := box12112_1_gram396_run0Rows.map Grid.ofRows
private theorem box12112_1_gram396_run0_eq : (box12112_1_gram394_right.bind (run row12112Orientation.signs 7 0x32b6b273b372b36272b3b263b362)) = box12112_1_gram396_run0 := by decide +kernel

private theorem box12112_1_gram396_run : box12112_1_gram394_right.bind (run row12112Orientation.signs 7 0x32b6b273b372b36272b3b263b362) = box12112_1_gram396_run0 :=
  box12112_1_gram396_run0_eq

def box12112_1_gram396 : Tree 12 := .close 7 0x32b6b273b372b36272b3b263b362
private theorem box12112_1_gram396_checked : box12112_1_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram394_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram396_run (by decide +kernel)

def box12112_1_gram394 : Tree 12 := .split 37 0xb387b873b263b362b387b873b263b362b387b873b263b3624031b3877285b873b263b3624391a2517521b387b873b263b3629362513292715186a194b173b26386539162516265326132 3 6 (131296192493134) box12112_1_gram395 box12112_1_gram396
private theorem box12112_1_gram394_checked : box12112_1_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram393_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram394_run box12112_1_gram394_left_eq box12112_1_gram394_right_eq box12112_1_gram395_checked box12112_1_gram396_checked

private def box12112_1_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram393_right.bind (run row12112Orientation.signs 17 0x6083605353625062865263526532603232b653865086658360838673653276216130))).map Grid.toRows)
private def box12112_1_gram397_run0 : Option (Grid 12) := box12112_1_gram397_run0Rows.map Grid.ofRows
private theorem box12112_1_gram397_run0_eq : (box12112_1_gram393_right.bind (run row12112Orientation.signs 17 0x6083605353625062865263526532603232b653865086658360838673653276216130)) = box12112_1_gram397_run0 := by decide +kernel

private theorem box12112_1_gram397_run : box12112_1_gram393_right.bind (run row12112Orientation.signs 17 0x6083605353625062865263526532603232b653865086658360838673653276216130) = box12112_1_gram397_run0 :=
  box12112_1_gram397_run0_eq

def box12112_1_gram397 : Tree 12 := .close 17 0x6083605353625062865263526532603232b653865086658360838673653276216130
private theorem box12112_1_gram397_checked : box12112_1_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram393_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram397_run (by decide +kernel)

def box12112_1_gram393 : Tree 12 := .split 33 0x3210823121303210b3877283b873b387b8736582b362b0628132603221303210b387b296b8738673b362927182317621213061203210728361322130321072302130 3 6 (155583234677238) box12112_1_gram394 box12112_1_gram397
private theorem box12112_1_gram393_checked : box12112_1_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram383_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram393_run box12112_1_gram393_left_eq box12112_1_gram393_right_eq box12112_1_gram394_checked box12112_1_gram397_checked

def box12112_1_gram383 : Tree 12 := .split 0 0x0 2 3 (77291723406200) box12112_1_gram384 box12112_1_gram393
private theorem box12112_1_gram383_checked : box12112_1_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram382_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram383_run box12112_1_gram383_left_eq box12112_1_gram383_right_eq box12112_1_gram384_checked box12112_1_gram393_checked

private theorem box12112_1_gram398_run : box12112_1_gram382_right.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram382_right :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram382_right

private def box12112_1_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram382_right 0 0 2 3 (81209395265973) false).map Grid.toRows)
private def box12112_1_gram398_left : Option (Grid 12) := box12112_1_gram398_leftRows.map Grid.ofRows
private theorem box12112_1_gram398_left_eq : splitChild? row12112Orientation.signs box12112_1_gram382_right 0 0 2 3 (81209395265973) false = box12112_1_gram398_left := by decide +kernel

private def box12112_1_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram382_right 0 0 2 3 (81209395265973) true).map Grid.toRows)
private def box12112_1_gram398_right : Option (Grid 12) := box12112_1_gram398_rightRows.map Grid.ofRows
private theorem box12112_1_gram398_right_eq : splitChild? row12112Orientation.signs box12112_1_gram382_right 0 0 2 3 (81209395265973) true = box12112_1_gram398_right := by decide +kernel

private theorem box12112_1_gram399_run : box12112_1_gram398_left.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram398_left :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram398_left

private def box12112_1_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram398_left 0 0 3 6 (155583234677238) false).map Grid.toRows)
private def box12112_1_gram399_left : Option (Grid 12) := box12112_1_gram399_leftRows.map Grid.ofRows
private theorem box12112_1_gram399_left_eq : splitChild? row12112Orientation.signs box12112_1_gram398_left 0 0 3 6 (155583234677238) false = box12112_1_gram399_left := by decide +kernel

private def box12112_1_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram398_left 0 0 3 6 (155583234677238) true).map Grid.toRows)
private def box12112_1_gram399_right : Option (Grid 12) := box12112_1_gram399_rightRows.map Grid.ofRows
private theorem box12112_1_gram399_right_eq : splitChild? row12112Orientation.signs box12112_1_gram398_left 0 0 3 6 (155583234677238) true = box12112_1_gram399_right := by decide +kernel

private def box12112_1_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram399_left.bind (run row12112Orientation.signs 32 0xb38732b682b3b8738673b263b362b387b873b263b362b38732b6b873b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b2636130))).map Grid.toRows)
private def box12112_1_gram400_run0 : Option (Grid 12) := box12112_1_gram400_run0Rows.map Grid.ofRows
private theorem box12112_1_gram400_run0_eq : (box12112_1_gram399_left.bind (run row12112Orientation.signs 32 0xb38732b682b3b8738673b263b362b387b873b263b362b38732b6b873b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b2636130)) = box12112_1_gram400_run0 := by decide +kernel

private def box12112_1_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram400_run0.bind (run row12112Orientation.signs 21 0xb38732b682b3b8738673b263b362b387b873b263b362b38732b6b873b387b873b263b362b38732b6b873))).map Grid.toRows)
private def box12112_1_gram400_run32 : Option (Grid 12) := box12112_1_gram400_run32Rows.map Grid.ofRows
private theorem box12112_1_gram400_run32_eq : (box12112_1_gram400_run0.bind (run row12112Orientation.signs 21 0xb38732b682b3b8738673b263b362b387b873b263b362b38732b6b873b387b873b263b362b38732b6b873)) = box12112_1_gram400_run32 := by decide +kernel

private theorem box12112_1_gram400_run : box12112_1_gram399_left.bind (run row12112Orientation.signs 53 0xb38732b682b3b8738673b263b362b387b873b263b362b38732b6b873b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b2636130) = box12112_1_gram400_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb38732b682b3b8738673b263b362b387b873b263b362b38732b6b873b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b2636130 box12112_1_gram400_run0_eq (box12112_1_gram400_run32_eq)

private def box12112_1_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram400_run32 0 0 2 8 (-78666290422748) false).map Grid.toRows)
private def box12112_1_gram400_left : Option (Grid 12) := box12112_1_gram400_leftRows.map Grid.ofRows
private theorem box12112_1_gram400_left_eq : splitChild? row12112Orientation.signs box12112_1_gram400_run32 0 0 2 8 (-78666290422748) false = box12112_1_gram400_left := by decide +kernel

private def box12112_1_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram400_run32 0 0 2 8 (-78666290422748) true).map Grid.toRows)
private def box12112_1_gram400_right : Option (Grid 12) := box12112_1_gram400_rightRows.map Grid.ofRows
private theorem box12112_1_gram400_right_eq : splitChild? row12112Orientation.signs box12112_1_gram400_run32 0 0 2 8 (-78666290422748) true = box12112_1_gram400_right := by decide +kernel

private def box12112_1_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram400_left.bind (run row12112Orientation.signs 24 0x60828652863265328032603282312130321032b62183813281302130b38732b6b8736582b36281628062613260322130))).map Grid.toRows)
private def box12112_1_gram401_run0 : Option (Grid 12) := box12112_1_gram401_run0Rows.map Grid.ofRows
private theorem box12112_1_gram401_run0_eq : (box12112_1_gram400_left.bind (run row12112Orientation.signs 24 0x60828652863265328032603282312130321032b62183813281302130b38732b6b8736582b36281628062613260322130)) = box12112_1_gram401_run0 := by decide +kernel

private theorem box12112_1_gram401_run : box12112_1_gram400_left.bind (run row12112Orientation.signs 24 0x60828652863265328032603282312130321032b62183813281302130b38732b6b8736582b36281628062613260322130) = box12112_1_gram401_run0 :=
  box12112_1_gram401_run0_eq

def box12112_1_gram401 : Tree 12 := .close 24 0x60828652863265328032603282312130321032b62183813281302130b38732b6b8736582b36281628062613260322130
private theorem box12112_1_gram401_checked : box12112_1_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram400_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram401_run (by decide +kernel)

private def box12112_1_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram400_right.bind (run row12112Orientation.signs 4 0x8162813261322130))).map Grid.toRows)
private def box12112_1_gram402_run0 : Option (Grid 12) := box12112_1_gram402_run0Rows.map Grid.ofRows
private theorem box12112_1_gram402_run0_eq : (box12112_1_gram400_right.bind (run row12112Orientation.signs 4 0x8162813261322130)) = box12112_1_gram402_run0 := by decide +kernel

private theorem box12112_1_gram402_run : box12112_1_gram400_right.bind (run row12112Orientation.signs 4 0x8162813261322130) = box12112_1_gram402_run0 :=
  box12112_1_gram402_run0_eq

def box12112_1_gram402 : Tree 12 := .close 4 0x8162813261322130
private theorem box12112_1_gram402_checked : box12112_1_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram400_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram402_run (by decide +kernel)

def box12112_1_gram400 : Tree 12 := .split 53 0xb38732b682b3b8738673b263b362b387b873b263b362b38732b6b873b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b2636130 2 8 (-78666290422748) box12112_1_gram401 box12112_1_gram402
private theorem box12112_1_gram400_checked : box12112_1_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram399_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram400_run box12112_1_gram400_left_eq box12112_1_gram400_right_eq box12112_1_gram401_checked box12112_1_gram402_checked

private def box12112_1_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram399_right.bind (run row12112Orientation.signs 8 0x2183816261326130213032b686736032))).map Grid.toRows)
private def box12112_1_gram403_run0 : Option (Grid 12) := box12112_1_gram403_run0Rows.map Grid.ofRows
private theorem box12112_1_gram403_run0_eq : (box12112_1_gram399_right.bind (run row12112Orientation.signs 8 0x2183816261326130213032b686736032)) = box12112_1_gram403_run0 := by decide +kernel

private theorem box12112_1_gram403_run : box12112_1_gram399_right.bind (run row12112Orientation.signs 8 0x2183816261326130213032b686736032) = box12112_1_gram403_run0 :=
  box12112_1_gram403_run0_eq

def box12112_1_gram403 : Tree 12 := .close 8 0x2183816261326130213032b686736032
private theorem box12112_1_gram403_checked : box12112_1_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram399_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram403_run (by decide +kernel)

def box12112_1_gram399 : Tree 12 := .split 0 0x0 3 6 (155583234677238) box12112_1_gram400 box12112_1_gram403
private theorem box12112_1_gram399_checked : box12112_1_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram398_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram399_run box12112_1_gram399_left_eq box12112_1_gram399_right_eq box12112_1_gram400_checked box12112_1_gram403_checked

private def box12112_1_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram398_right.bind (run row12112Orientation.signs 32 0xb286b8735182b372b36284914391a2518231723140316521b26391628162b062806261325132603243918620632061203210b38751867183b873b173618251826082b36293628162806265326132b387b276a194b8738673917292718231723176217280213032105198b38771837083b8739172b362816280626132703260328231723121303210b387b29672837183b873867395826582b3628162613292718231762121303210916281626132823121303210b387b2967283b873867381626132927182317621213032107283613282312130321086738162763261322130612032108673b36276322130321072302130))).map Grid.toRows)
private def box12112_1_gram404_run0 : Option (Grid 12) := box12112_1_gram404_run0Rows.map Grid.ofRows
private theorem box12112_1_gram404_run0_eq : (box12112_1_gram398_right.bind (run row12112Orientation.signs 32 0xb286b8735182b372b36284914391a2518231723140316521b26391628162b062806261325132603243918620632061203210b38751867183b873b173618251826082b36293628162806265326132b387b276a194b8738673917292718231723176217280213032105198b38771837083b8739172b362816280626132703260328231723121303210b387b29672837183b873867395826582b3628162613292718231762121303210916281626132823121303210b387b2967283b873867381626132927182317621213032107283613282312130321086738162763261322130612032108673b36276322130321072302130)) = box12112_1_gram404_run0 := by decide +kernel

private def box12112_1_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram404_run0.bind (run row12112Orientation.signs 32 0xb286b8735182b372b36284914391a2518231723140316521b26391628162b062806261325132603243918620632061203210b38751867183b873b173618251826082b36293628162806265326132b387b276a194b8738673917292718231723176217280213032105198b38771837083b8739172b362816280626132703260328231723121303210b387b29672837183b873867395826582b362816261329271823176212130321091628162613282312130))).map Grid.toRows)
private def box12112_1_gram404_run32 : Option (Grid 12) := box12112_1_gram404_run32Rows.map Grid.ofRows
private theorem box12112_1_gram404_run32_eq : (box12112_1_gram404_run0.bind (run row12112Orientation.signs 32 0xb286b8735182b372b36284914391a2518231723140316521b26391628162b062806261325132603243918620632061203210b38751867183b873b173618251826082b36293628162806265326132b387b276a194b8738673917292718231723176217280213032105198b38771837083b8739172b362816280626132703260328231723121303210b387b29672837183b873867395826582b362816261329271823176212130321091628162613282312130)) = box12112_1_gram404_run32 := by decide +kernel

private def box12112_1_gram404_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram404_run32.bind (run row12112Orientation.signs 32 0xb286b8735182b372b36284914391a2518231723140316521b26391628162b062806261325132603243918620632061203210b38751867183b873b173618251826082b36293628162806265326132b387b276a194b8738673917292718231723176217280213032105198b38771837083b873))).map Grid.toRows)
private def box12112_1_gram404_run64 : Option (Grid 12) := box12112_1_gram404_run64Rows.map Grid.ofRows
private theorem box12112_1_gram404_run64_eq : (box12112_1_gram404_run32.bind (run row12112Orientation.signs 32 0xb286b8735182b372b36284914391a2518231723140316521b26391628162b062806261325132603243918620632061203210b38751867183b873b173618251826082b36293628162806265326132b387b276a194b8738673917292718231723176217280213032105198b38771837083b873)) = box12112_1_gram404_run64 := by decide +kernel

private def box12112_1_gram404_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram404_run64.bind (run row12112Orientation.signs 25 0xb286b8735182b372b36284914391a2518231723140316521b26391628162b062806261325132603243918620632061203210))).map Grid.toRows)
private def box12112_1_gram404_run96 : Option (Grid 12) := box12112_1_gram404_run96Rows.map Grid.ofRows
private theorem box12112_1_gram404_run96_eq : (box12112_1_gram404_run64.bind (run row12112Orientation.signs 25 0xb286b8735182b372b36284914391a2518231723140316521b26391628162b062806261325132603243918620632061203210)) = box12112_1_gram404_run96 := by decide +kernel

private theorem box12112_1_gram404_run : box12112_1_gram398_right.bind (run row12112Orientation.signs 121 0xb286b8735182b372b36284914391a2518231723140316521b26391628162b062806261325132603243918620632061203210b38751867183b873b173618251826082b36293628162806265326132b387b276a194b8738673917292718231723176217280213032105198b38771837083b8739172b362816280626132703260328231723121303210b387b29672837183b873867395826582b3628162613292718231762121303210916281626132823121303210b387b2967283b873867381626132927182317621213032107283613282312130321086738162763261322130612032108673b36276322130321072302130) = box12112_1_gram404_run96 :=
  run_from_eq row12112Orientation.signs 32 89 0xb286b8735182b372b36284914391a2518231723140316521b26391628162b062806261325132603243918620632061203210b38751867183b873b173618251826082b36293628162806265326132b387b276a194b8738673917292718231723176217280213032105198b38771837083b8739172b362816280626132703260328231723121303210b387b29672837183b873867395826582b3628162613292718231762121303210916281626132823121303210b387b2967283b873867381626132927182317621213032107283613282312130321086738162763261322130612032108673b36276322130321072302130 box12112_1_gram404_run0_eq (run_from_eq row12112Orientation.signs 32 57 0xb286b8735182b372b36284914391a2518231723140316521b26391628162b062806261325132603243918620632061203210b38751867183b873b173618251826082b36293628162806265326132b387b276a194b8738673917292718231723176217280213032105198b38771837083b8739172b362816280626132703260328231723121303210b387b29672837183b873867395826582b362816261329271823176212130321091628162613282312130 box12112_1_gram404_run32_eq (run_from_eq row12112Orientation.signs 32 25 0xb286b8735182b372b36284914391a2518231723140316521b26391628162b062806261325132603243918620632061203210b38751867183b873b173618251826082b36293628162806265326132b387b276a194b8738673917292718231723176217280213032105198b38771837083b873 box12112_1_gram404_run64_eq (box12112_1_gram404_run96_eq)))

private def box12112_1_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram404_run96 0 0 3 6 (130206345291174) false).map Grid.toRows)
private def box12112_1_gram404_left : Option (Grid 12) := box12112_1_gram404_leftRows.map Grid.ofRows
private theorem box12112_1_gram404_left_eq : splitChild? row12112Orientation.signs box12112_1_gram404_run96 0 0 3 6 (130206345291174) false = box12112_1_gram404_left := by decide +kernel

private def box12112_1_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram404_run96 0 0 3 6 (130206345291174) true).map Grid.toRows)
private def box12112_1_gram404_right : Option (Grid 12) := box12112_1_gram404_rightRows.map Grid.ofRows
private theorem box12112_1_gram404_right_eq : splitChild? row12112Orientation.signs box12112_1_gram404_run96 0 0 3 6 (130206345291174) true = box12112_1_gram404_right := by decide +kernel

private def box12112_1_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram404_left.bind (run row12112Orientation.signs 27 0x54b3b5a354a3b372b421a3214321b480a3b7a2b754964296b1a572b3b873b563b263b0639582b372b172b362a3414031a72164804210))).map Grid.toRows)
private def box12112_1_gram405_run0 : Option (Grid 12) := box12112_1_gram405_run0Rows.map Grid.ofRows
private theorem box12112_1_gram405_run0_eq : (box12112_1_gram404_left.bind (run row12112Orientation.signs 27 0x54b3b5a354a3b372b421a3214321b480a3b7a2b754964296b1a572b3b873b563b263b0639582b372b172b362a3414031a72164804210)) = box12112_1_gram405_run0 := by decide +kernel

private theorem box12112_1_gram405_run : box12112_1_gram404_left.bind (run row12112Orientation.signs 27 0x54b3b5a354a3b372b421a3214321b480a3b7a2b754964296b1a572b3b873b563b263b0639582b372b172b362a3414031a72164804210) = box12112_1_gram405_run0 :=
  box12112_1_gram405_run0_eq

def box12112_1_gram405 : Tree 12 := .close 27 0x54b3b5a354a3b372b421a3214321b480a3b7a2b754964296b1a572b3b873b563b263b0639582b372b172b362a3414031a72164804210
private theorem box12112_1_gram405_checked : box12112_1_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram404_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram405_run (by decide +kernel)

private def box12112_1_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram404_right.bind (run row12112Orientation.signs 12 0x21b6b1a5b583b183b873b273b5635182b372b36281626132))).map Grid.toRows)
private def box12112_1_gram406_run0 : Option (Grid 12) := box12112_1_gram406_run0Rows.map Grid.ofRows
private theorem box12112_1_gram406_run0_eq : (box12112_1_gram404_right.bind (run row12112Orientation.signs 12 0x21b6b1a5b583b183b873b273b5635182b372b36281626132)) = box12112_1_gram406_run0 := by decide +kernel

private theorem box12112_1_gram406_run : box12112_1_gram404_right.bind (run row12112Orientation.signs 12 0x21b6b1a5b583b183b873b273b5635182b372b36281626132) = box12112_1_gram406_run0 :=
  box12112_1_gram406_run0_eq

def box12112_1_gram406 : Tree 12 := .close 12 0x21b6b1a5b583b183b873b273b5635182b372b36281626132
private theorem box12112_1_gram406_checked : box12112_1_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram404_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram406_run (by decide +kernel)

def box12112_1_gram404 : Tree 12 := .split 121 0xb286b8735182b372b36284914391a2518231723140316521b26391628162b062806261325132603243918620632061203210b38751867183b873b173618251826082b36293628162806265326132b387b276a194b8738673917292718231723176217280213032105198b38771837083b8739172b362816280626132703260328231723121303210b387b29672837183b873867395826582b3628162613292718231762121303210916281626132823121303210b387b2967283b873867381626132927182317621213032107283613282312130321086738162763261322130612032108673b36276322130321072302130 3 6 (130206345291174) box12112_1_gram405 box12112_1_gram406
private theorem box12112_1_gram404_checked : box12112_1_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram398_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram404_run box12112_1_gram404_left_eq box12112_1_gram404_right_eq box12112_1_gram405_checked box12112_1_gram406_checked

def box12112_1_gram398 : Tree 12 := .split 0 0x0 2 3 (81209395265973) box12112_1_gram399 box12112_1_gram404
private theorem box12112_1_gram398_checked : box12112_1_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram382_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram398_run box12112_1_gram398_left_eq box12112_1_gram398_right_eq box12112_1_gram399_checked box12112_1_gram404_checked

def box12112_1_gram382 : Tree 12 := .split 0 0x0 2 8 (-109151191377454) box12112_1_gram383 box12112_1_gram398
theorem box12112_1_gram382_checked : box12112_1_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram244_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram382_run box12112_1_gram382_left_eq box12112_1_gram382_right_eq box12112_1_gram383_checked box12112_1_gram398_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
