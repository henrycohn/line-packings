module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram3054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2992_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
private def box27686_29_gram3054_run0 : Option (Grid 12) := box27686_29_gram3054_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3054_run0_eq : (box27686_29_gram2992_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_29_gram3054_run0 := by decide +kernel

private theorem box27686_29_gram3054_run : box27686_29_gram2992_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_29_gram3054_run0 :=
  box27686_29_gram3054_run0_eq

private def box27686_29_gram3054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3054_run0 0 0 3 7 (162342458317132) false).map Grid.toRows)
private def box27686_29_gram3054_left : Option (Grid 12) := box27686_29_gram3054_leftRows.map Grid.ofRows
private theorem box27686_29_gram3054_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3054_run0 0 0 3 7 (162342458317132) false = box27686_29_gram3054_left := by decide +kernel

private def box27686_29_gram3054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3054_run0 0 0 3 7 (162342458317132) true).map Grid.toRows)
private def box27686_29_gram3054_right : Option (Grid 12) := box27686_29_gram3054_rightRows.map Grid.ofRows
private theorem box27686_29_gram3054_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3054_run0 0 0 3 7 (162342458317132) true = box27686_29_gram3054_right := by decide +kernel

private theorem box27686_29_gram3055_run : box27686_29_gram3054_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram3054_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram3054_left

private def box27686_29_gram3055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3054_left 0 0 1 10 (164328847472839) false).map Grid.toRows)
private def box27686_29_gram3055_left : Option (Grid 12) := box27686_29_gram3055_leftRows.map Grid.ofRows
private theorem box27686_29_gram3055_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3054_left 0 0 1 10 (164328847472839) false = box27686_29_gram3055_left := by decide +kernel

private def box27686_29_gram3055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3054_left 0 0 1 10 (164328847472839) true).map Grid.toRows)
private def box27686_29_gram3055_right : Option (Grid 12) := box27686_29_gram3055_rightRows.map Grid.ofRows
private theorem box27686_29_gram3055_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3054_left 0 0 1 10 (164328847472839) true = box27686_29_gram3055_right := by decide +kernel

private theorem box27686_29_gram3056_run : box27686_29_gram3055_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram3055_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram3055_left

private def box27686_29_gram3056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3055_left 0 0 1 7 (-74045583150871) false).map Grid.toRows)
private def box27686_29_gram3056_left : Option (Grid 12) := box27686_29_gram3056_leftRows.map Grid.ofRows
private theorem box27686_29_gram3056_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3055_left 0 0 1 7 (-74045583150871) false = box27686_29_gram3056_left := by decide +kernel

private def box27686_29_gram3056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3055_left 0 0 1 7 (-74045583150871) true).map Grid.toRows)
private def box27686_29_gram3056_right : Option (Grid 12) := box27686_29_gram3056_rightRows.map Grid.ofRows
private theorem box27686_29_gram3056_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3055_left 0 0 1 7 (-74045583150871) true = box27686_29_gram3056_right := by decide +kernel

private def box27686_29_gram3057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3056_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_29_gram3057_run0 : Option (Grid 12) := box27686_29_gram3057_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3057_run0_eq : (box27686_29_gram3056_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_29_gram3057_run0 := by decide +kernel

private theorem box27686_29_gram3057_run : box27686_29_gram3056_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_29_gram3057_run0 :=
  box27686_29_gram3057_run0_eq

def box27686_29_gram3057 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_29_gram3057_checked : box27686_29_gram3057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3056_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3057_run (by decide +kernel)

private def box27686_29_gram3058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3056_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_29_gram3058_run0 : Option (Grid 12) := box27686_29_gram3058_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3058_run0_eq : (box27686_29_gram3056_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_29_gram3058_run0 := by decide +kernel

private theorem box27686_29_gram3058_run : box27686_29_gram3056_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_29_gram3058_run0 :=
  box27686_29_gram3058_run0_eq

private def box27686_29_gram3058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3058_run0 0 0 3 7 (138848976604445) false).map Grid.toRows)
private def box27686_29_gram3058_left : Option (Grid 12) := box27686_29_gram3058_leftRows.map Grid.ofRows
private theorem box27686_29_gram3058_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3058_run0 0 0 3 7 (138848976604445) false = box27686_29_gram3058_left := by decide +kernel

private def box27686_29_gram3058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3058_run0 0 0 3 7 (138848976604445) true).map Grid.toRows)
private def box27686_29_gram3058_right : Option (Grid 12) := box27686_29_gram3058_rightRows.map Grid.ofRows
private theorem box27686_29_gram3058_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3058_run0 0 0 3 7 (138848976604445) true = box27686_29_gram3058_right := by decide +kernel

private def box27686_29_gram3059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3058_left.bind (run row27686Orientation.signs 2 0x43a7a273))).map Grid.toRows)
private def box27686_29_gram3059_run0 : Option (Grid 12) := box27686_29_gram3059_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3059_run0_eq : (box27686_29_gram3058_left.bind (run row27686Orientation.signs 2 0x43a7a273)) = box27686_29_gram3059_run0 := by decide +kernel

private theorem box27686_29_gram3059_run : box27686_29_gram3058_left.bind (run row27686Orientation.signs 2 0x43a7a273) = box27686_29_gram3059_run0 :=
  box27686_29_gram3059_run0_eq

private def box27686_29_gram3059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3059_run0 0 0 1 10 (141828560338006) false).map Grid.toRows)
private def box27686_29_gram3059_left : Option (Grid 12) := box27686_29_gram3059_leftRows.map Grid.ofRows
private theorem box27686_29_gram3059_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3059_run0 0 0 1 10 (141828560338006) false = box27686_29_gram3059_left := by decide +kernel

private def box27686_29_gram3059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3059_run0 0 0 1 10 (141828560338006) true).map Grid.toRows)
private def box27686_29_gram3059_right : Option (Grid 12) := box27686_29_gram3059_rightRows.map Grid.ofRows
private theorem box27686_29_gram3059_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3059_run0 0 0 1 10 (141828560338006) true = box27686_29_gram3059_right := by decide +kernel

private theorem box27686_29_gram3060_run : box27686_29_gram3059_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram3059_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram3059_left

private def box27686_29_gram3060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3059_left 0 0 1 7 (-51686353907356) false).map Grid.toRows)
private def box27686_29_gram3060_left : Option (Grid 12) := box27686_29_gram3060_leftRows.map Grid.ofRows
private theorem box27686_29_gram3060_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3059_left 0 0 1 7 (-51686353907356) false = box27686_29_gram3060_left := by decide +kernel

private def box27686_29_gram3060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3059_left 0 0 1 7 (-51686353907356) true).map Grid.toRows)
private def box27686_29_gram3060_right : Option (Grid 12) := box27686_29_gram3060_rightRows.map Grid.ofRows
private theorem box27686_29_gram3060_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3059_left 0 0 1 7 (-51686353907356) true = box27686_29_gram3060_right := by decide +kernel

private def box27686_29_gram3061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3060_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_29_gram3061_run0 : Option (Grid 12) := box27686_29_gram3061_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3061_run0_eq : (box27686_29_gram3060_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_29_gram3061_run0 := by decide +kernel

private theorem box27686_29_gram3061_run : box27686_29_gram3060_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_29_gram3061_run0 :=
  box27686_29_gram3061_run0_eq

def box27686_29_gram3061 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_29_gram3061_checked : box27686_29_gram3061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3060_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3061_run (by decide +kernel)

private def box27686_29_gram3062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3060_right.bind (run row27686Orientation.signs 7 0x321021303210213032a775a1a371))).map Grid.toRows)
private def box27686_29_gram3062_run0 : Option (Grid 12) := box27686_29_gram3062_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3062_run0_eq : (box27686_29_gram3060_right.bind (run row27686Orientation.signs 7 0x321021303210213032a775a1a371)) = box27686_29_gram3062_run0 := by decide +kernel

private theorem box27686_29_gram3062_run : box27686_29_gram3060_right.bind (run row27686Orientation.signs 7 0x321021303210213032a775a1a371) = box27686_29_gram3062_run0 :=
  box27686_29_gram3062_run0_eq

private def box27686_29_gram3062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3062_run0 0 0 3 7 (127102235748101) false).map Grid.toRows)
private def box27686_29_gram3062_left : Option (Grid 12) := box27686_29_gram3062_leftRows.map Grid.ofRows
private theorem box27686_29_gram3062_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3062_run0 0 0 3 7 (127102235748101) false = box27686_29_gram3062_left := by decide +kernel

private def box27686_29_gram3062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3062_run0 0 0 3 7 (127102235748101) true).map Grid.toRows)
private def box27686_29_gram3062_right : Option (Grid 12) := box27686_29_gram3062_rightRows.map Grid.ofRows
private theorem box27686_29_gram3062_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3062_run0 0 0 3 7 (127102235748101) true = box27686_29_gram3062_right := by decide +kernel

private def box27686_29_gram3063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3062_left.bind (run row27686Orientation.signs 6 0x321021303210213032a7a371))).map Grid.toRows)
private def box27686_29_gram3063_run0 : Option (Grid 12) := box27686_29_gram3063_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3063_run0_eq : (box27686_29_gram3062_left.bind (run row27686Orientation.signs 6 0x321021303210213032a7a371)) = box27686_29_gram3063_run0 := by decide +kernel

private theorem box27686_29_gram3063_run : box27686_29_gram3062_left.bind (run row27686Orientation.signs 6 0x321021303210213032a7a371) = box27686_29_gram3063_run0 :=
  box27686_29_gram3063_run0_eq

private def box27686_29_gram3063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3063_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram3063_left : Option (Grid 12) := box27686_29_gram3063_leftRows.map Grid.ofRows
private theorem box27686_29_gram3063_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3063_run0 0 0 1 10 (130578416770589) false = box27686_29_gram3063_left := by decide +kernel

private def box27686_29_gram3063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3063_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram3063_right : Option (Grid 12) := box27686_29_gram3063_rightRows.map Grid.ofRows
private theorem box27686_29_gram3063_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3063_run0 0 0 1 10 (130578416770589) true = box27686_29_gram3063_right := by decide +kernel

private theorem box27686_29_gram3064_run : box27686_29_gram3063_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram3063_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram3063_left

private def box27686_29_gram3064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3063_left 0 0 1 7 (-40506739285598) false).map Grid.toRows)
private def box27686_29_gram3064_left : Option (Grid 12) := box27686_29_gram3064_leftRows.map Grid.ofRows
private theorem box27686_29_gram3064_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3063_left 0 0 1 7 (-40506739285598) false = box27686_29_gram3064_left := by decide +kernel

private def box27686_29_gram3064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3063_left 0 0 1 7 (-40506739285598) true).map Grid.toRows)
private def box27686_29_gram3064_right : Option (Grid 12) := box27686_29_gram3064_rightRows.map Grid.ofRows
private theorem box27686_29_gram3064_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3063_left 0 0 1 7 (-40506739285598) true = box27686_29_gram3064_right := by decide +kernel

private def box27686_29_gram3065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3064_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862198a082a086b996b898b661a58073a6719671a27182618621762198a082a061a587a38073a372a6717621a94021303210617587a397539043a372a2714351a05140519541503176212130321091436152547153715271543152318230213032a7504376a275a1a471a3714371a2717031))).map Grid.toRows)
private def box27686_29_gram3065_run0 : Option (Grid 12) := box27686_29_gram3065_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3065_run0_eq : (box27686_29_gram3064_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671862198a082a086b996b898b661a58073a6719671a27182618621762198a082a061a587a38073a372a6717621a94021303210617587a397539043a372a2714351a05140519541503176212130321091436152547153715271543152318230213032a7504376a275a1a471a3714371a2717031)) = box27686_29_gram3065_run0 := by decide +kernel

private def box27686_29_gram3065_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3065_run0.bind (run row27686Orientation.signs 29 0x86b996b898b69671862198a082a086b996b898b661a58073a6719671a27182618621762198a082a061a587a38073a372a6717621a94021303210))).map Grid.toRows)
private def box27686_29_gram3065_run32 : Option (Grid 12) := box27686_29_gram3065_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3065_run32_eq : (box27686_29_gram3065_run0.bind (run row27686Orientation.signs 29 0x86b996b898b69671862198a082a086b996b898b661a58073a6719671a27182618621762198a082a061a587a38073a372a6717621a94021303210)) = box27686_29_gram3065_run32 := by decide +kernel

private theorem box27686_29_gram3065_run : box27686_29_gram3064_left.bind (run row27686Orientation.signs 61 0x86b996b898b69671862198a082a086b996b898b661a58073a6719671a27182618621762198a082a061a587a38073a372a6717621a94021303210617587a397539043a372a2714351a05140519541503176212130321091436152547153715271543152318230213032a7504376a275a1a471a3714371a2717031) = box27686_29_gram3065_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x86b996b898b69671862198a082a086b996b898b661a58073a6719671a27182618621762198a082a061a587a38073a372a6717621a94021303210617587a397539043a372a2714351a05140519541503176212130321091436152547153715271543152318230213032a7504376a275a1a471a3714371a2717031 box27686_29_gram3065_run0_eq (box27686_29_gram3065_run32_eq)

def box27686_29_gram3065 : Tree 12 := .close 61 0x86b996b898b69671862198a082a086b996b898b661a58073a6719671a27182618621762198a082a061a587a38073a372a6717621a94021303210617587a397539043a372a2714351a05140519541503176212130321091436152547153715271543152318230213032a7504376a275a1a471a3714371a2717031
private theorem box27686_29_gram3065_checked : box27686_29_gram3065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3064_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3065_run (by decide +kernel)

private def box27686_29_gram3066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3064_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271))).map Grid.toRows)
private def box27686_29_gram3066_run0 : Option (Grid 12) := box27686_29_gram3066_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3066_run0_eq : (box27686_29_gram3064_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271)) = box27686_29_gram3066_run0 := by decide +kernel

private theorem box27686_29_gram3066_run : box27686_29_gram3064_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271) = box27686_29_gram3066_run0 :=
  box27686_29_gram3066_run0_eq

def box27686_29_gram3066 : Tree 12 := .close 5 0x312032a721a7a371a271
private theorem box27686_29_gram3066_checked : box27686_29_gram3066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3064_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3066_run (by decide +kernel)

def box27686_29_gram3064 : Tree 12 := .split 0 0x0 1 7 (-40506739285598) box27686_29_gram3065 box27686_29_gram3066
private theorem box27686_29_gram3064_checked : box27686_29_gram3064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3063_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3064_run box27686_29_gram3064_left_eq box27686_29_gram3064_right_eq box27686_29_gram3065_checked box27686_29_gram3066_checked

private def box27686_29_gram3067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3063_right.bind (run row27686Orientation.signs 12 0x10a3a372321021a7a2712130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_29_gram3067_run0 : Option (Grid 12) := box27686_29_gram3067_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3067_run0_eq : (box27686_29_gram3063_right.bind (run row27686Orientation.signs 12 0x10a3a372321021a7a2712130321021a7a271213032a7a371)) = box27686_29_gram3067_run0 := by decide +kernel

private theorem box27686_29_gram3067_run : box27686_29_gram3063_right.bind (run row27686Orientation.signs 12 0x10a3a372321021a7a2712130321021a7a271213032a7a371) = box27686_29_gram3067_run0 :=
  box27686_29_gram3067_run0_eq

def box27686_29_gram3067 : Tree 12 := .close 12 0x10a3a372321021a7a2712130321021a7a271213032a7a371
private theorem box27686_29_gram3067_checked : box27686_29_gram3067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3063_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3067_run (by decide +kernel)

def box27686_29_gram3063 : Tree 12 := .split 6 0x321021303210213032a7a371 1 10 (130578416770589) box27686_29_gram3064 box27686_29_gram3067
private theorem box27686_29_gram3063_checked : box27686_29_gram3063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3062_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3063_run box27686_29_gram3063_left_eq box27686_29_gram3063_right_eq box27686_29_gram3064_checked box27686_29_gram3067_checked

private def box27686_29_gram3068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3062_right.bind (run row27686Orientation.signs 32 0x857687a385a375a38573a382a372a2718261762153212130321086b996b832a798b661a582a3a37252a19671a2719731a62186217621a321983082302130321032a7617582a3807391439043a3727032a2717621a32143902130321043a732a761a587a382739043a372a271a621a3212130321043a7a3726152a27152715231213032a7a371))).map Grid.toRows)
private def box27686_29_gram3068_run0 : Option (Grid 12) := box27686_29_gram3068_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3068_run0_eq : (box27686_29_gram3062_right.bind (run row27686Orientation.signs 32 0x857687a385a375a38573a382a372a2718261762153212130321086b996b832a798b661a582a3a37252a19671a2719731a62186217621a321983082302130321032a7617582a3807391439043a3727032a2717621a32143902130321043a732a761a587a382739043a372a271a621a3212130321043a7a3726152a27152715231213032a7a371)) = box27686_29_gram3068_run0 := by decide +kernel

private def box27686_29_gram3068_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3068_run0.bind (run row27686Orientation.signs 32 0x857687a385a375a38573a382a372a2718261762153212130321086b996b832a798b661a582a3a37252a19671a2719731a62186217621a321983082302130321032a7617582a3))).map Grid.toRows)
private def box27686_29_gram3068_run32 : Option (Grid 12) := box27686_29_gram3068_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3068_run32_eq : (box27686_29_gram3068_run0.bind (run row27686Orientation.signs 32 0x857687a385a375a38573a382a372a2718261762153212130321086b996b832a798b661a582a3a37252a19671a2719731a62186217621a321983082302130321032a7617582a3)) = box27686_29_gram3068_run32 := by decide +kernel

private def box27686_29_gram3068_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3068_run32.bind (run row27686Orientation.signs 3 0x857687a385a3))).map Grid.toRows)
private def box27686_29_gram3068_run64 : Option (Grid 12) := box27686_29_gram3068_run64Rows.map Grid.ofRows
private theorem box27686_29_gram3068_run64_eq : (box27686_29_gram3068_run32.bind (run row27686Orientation.signs 3 0x857687a385a3)) = box27686_29_gram3068_run64 := by decide +kernel

private theorem box27686_29_gram3068_run : box27686_29_gram3062_right.bind (run row27686Orientation.signs 67 0x857687a385a375a38573a382a372a2718261762153212130321086b996b832a798b661a582a3a37252a19671a2719731a62186217621a321983082302130321032a7617582a3807391439043a3727032a2717621a32143902130321043a732a761a587a382739043a372a271a621a3212130321043a7a3726152a27152715231213032a7a371) = box27686_29_gram3068_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x857687a385a375a38573a382a372a2718261762153212130321086b996b832a798b661a582a3a37252a19671a2719731a62186217621a321983082302130321032a7617582a3807391439043a3727032a2717621a32143902130321043a732a761a587a382739043a372a271a621a3212130321043a7a3726152a27152715231213032a7a371 box27686_29_gram3068_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x857687a385a375a38573a382a372a2718261762153212130321086b996b832a798b661a582a3a37252a19671a2719731a62186217621a321983082302130321032a7617582a3 box27686_29_gram3068_run32_eq (box27686_29_gram3068_run64_eq))

def box27686_29_gram3068 : Tree 12 := .close 67 0x857687a385a375a38573a382a372a2718261762153212130321086b996b832a798b661a582a3a37252a19671a2719731a62186217621a321983082302130321032a7617582a3807391439043a3727032a2717621a32143902130321043a732a761a587a382739043a372a271a621a3212130321043a7a3726152a27152715231213032a7a371
private theorem box27686_29_gram3068_checked : box27686_29_gram3068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3062_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3068_run (by decide +kernel)

def box27686_29_gram3062 : Tree 12 := .split 7 0x321021303210213032a775a1a371 3 7 (127102235748101) box27686_29_gram3063 box27686_29_gram3068
private theorem box27686_29_gram3062_checked : box27686_29_gram3062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3060_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3062_run box27686_29_gram3062_left_eq box27686_29_gram3062_right_eq box27686_29_gram3063_checked box27686_29_gram3068_checked

def box27686_29_gram3060 : Tree 12 := .split 0 0x0 1 7 (-51686353907356) box27686_29_gram3061 box27686_29_gram3062
private theorem box27686_29_gram3060_checked : box27686_29_gram3060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3059_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3060_run box27686_29_gram3060_left_eq box27686_29_gram3060_right_eq box27686_29_gram3061_checked box27686_29_gram3062_checked

private def box27686_29_gram3069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3059_right.bind (run row27686Orientation.signs 21 0x10a3a372a2515231213032a7a32121303210a273a372a2712130321032a7a3515341213032a754a1a351))).map Grid.toRows)
private def box27686_29_gram3069_run0 : Option (Grid 12) := box27686_29_gram3069_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3069_run0_eq : (box27686_29_gram3059_right.bind (run row27686Orientation.signs 21 0x10a3a372a2515231213032a7a32121303210a273a372a2712130321032a7a3515341213032a754a1a351)) = box27686_29_gram3069_run0 := by decide +kernel

private theorem box27686_29_gram3069_run : box27686_29_gram3059_right.bind (run row27686Orientation.signs 21 0x10a3a372a2515231213032a7a32121303210a273a372a2712130321032a7a3515341213032a754a1a351) = box27686_29_gram3069_run0 :=
  box27686_29_gram3069_run0_eq

def box27686_29_gram3069 : Tree 12 := .close 21 0x10a3a372a2515231213032a7a32121303210a273a372a2712130321032a7a3515341213032a754a1a351
private theorem box27686_29_gram3069_checked : box27686_29_gram3069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3059_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3069_run (by decide +kernel)

def box27686_29_gram3059 : Tree 12 := .split 2 0x43a7a273 1 10 (141828560338006) box27686_29_gram3060 box27686_29_gram3069
private theorem box27686_29_gram3059_checked : box27686_29_gram3059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3058_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3059_run box27686_29_gram3059_left_eq box27686_29_gram3059_right_eq box27686_29_gram3060_checked box27686_29_gram3069_checked

private def box27686_29_gram3070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3058_right.bind (run row27686Orientation.signs 4 0x703171a570937531))).map Grid.toRows)
private def box27686_29_gram3070_run0 : Option (Grid 12) := box27686_29_gram3070_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3070_run0_eq : (box27686_29_gram3058_right.bind (run row27686Orientation.signs 4 0x703171a570937531)) = box27686_29_gram3070_run0 := by decide +kernel

private theorem box27686_29_gram3070_run : box27686_29_gram3058_right.bind (run row27686Orientation.signs 4 0x703171a570937531) = box27686_29_gram3070_run0 :=
  box27686_29_gram3070_run0_eq

def box27686_29_gram3070 : Tree 12 := .close 4 0x703171a570937531
private theorem box27686_29_gram3070_checked : box27686_29_gram3070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3058_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3070_run (by decide +kernel)

def box27686_29_gram3058 : Tree 12 := .split 1 0xa471 3 7 (138848976604445) box27686_29_gram3059 box27686_29_gram3070
private theorem box27686_29_gram3058_checked : box27686_29_gram3058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3056_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3058_run box27686_29_gram3058_left_eq box27686_29_gram3058_right_eq box27686_29_gram3059_checked box27686_29_gram3070_checked

def box27686_29_gram3056 : Tree 12 := .split 0 0x0 1 7 (-74045583150871) box27686_29_gram3057 box27686_29_gram3058
private theorem box27686_29_gram3056_checked : box27686_29_gram3056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3055_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3056_run box27686_29_gram3056_left_eq box27686_29_gram3056_right_eq box27686_29_gram3057_checked box27686_29_gram3058_checked

private def box27686_29_gram3071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3055_right.bind (run row27686Orientation.signs 15 0xa0727032a2515231a0312130321032a7a273a381213032a781a3a273a351))).map Grid.toRows)
private def box27686_29_gram3071_run0 : Option (Grid 12) := box27686_29_gram3071_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3071_run0_eq : (box27686_29_gram3055_right.bind (run row27686Orientation.signs 15 0xa0727032a2515231a0312130321032a7a273a381213032a781a3a273a351)) = box27686_29_gram3071_run0 := by decide +kernel

private theorem box27686_29_gram3071_run : box27686_29_gram3055_right.bind (run row27686Orientation.signs 15 0xa0727032a2515231a0312130321032a7a273a381213032a781a3a273a351) = box27686_29_gram3071_run0 :=
  box27686_29_gram3071_run0_eq

def box27686_29_gram3071 : Tree 12 := .close 15 0xa0727032a2515231a0312130321032a7a273a381213032a781a3a273a351
private theorem box27686_29_gram3071_checked : box27686_29_gram3071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3055_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3071_run (by decide +kernel)

def box27686_29_gram3055 : Tree 12 := .split 0 0x0 1 10 (164328847472839) box27686_29_gram3056 box27686_29_gram3071
private theorem box27686_29_gram3055_checked : box27686_29_gram3055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3054_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3055_run box27686_29_gram3055_left_eq box27686_29_gram3055_right_eq box27686_29_gram3056_checked box27686_29_gram3071_checked

private def box27686_29_gram3072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3054_right.bind (run row27686Orientation.signs 2 0x97317130))).map Grid.toRows)
private def box27686_29_gram3072_run0 : Option (Grid 12) := box27686_29_gram3072_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3072_run0_eq : (box27686_29_gram3054_right.bind (run row27686Orientation.signs 2 0x97317130)) = box27686_29_gram3072_run0 := by decide +kernel

private theorem box27686_29_gram3072_run : box27686_29_gram3054_right.bind (run row27686Orientation.signs 2 0x97317130) = box27686_29_gram3072_run0 :=
  box27686_29_gram3072_run0_eq

def box27686_29_gram3072 : Tree 12 := .close 2 0x97317130
private theorem box27686_29_gram3072_checked : box27686_29_gram3072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3054_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3072_run (by decide +kernel)

def box27686_29_gram3054 : Tree 12 := .split 1 0xa351 3 7 (162342458317132) box27686_29_gram3055 box27686_29_gram3072
theorem box27686_29_gram3054_checked : box27686_29_gram3054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2992_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3054_run box27686_29_gram3054_left_eq box27686_29_gram3054_right_eq box27686_29_gram3055_checked box27686_29_gram3072_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
