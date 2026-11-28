module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram3404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3350_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
private def box27686_31_gram3404_run0 : Option (Grid 12) := box27686_31_gram3404_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3404_run0_eq : (box27686_31_gram3350_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_31_gram3404_run0 := by decide +kernel

private theorem box27686_31_gram3404_run : box27686_31_gram3350_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_31_gram3404_run0 :=
  box27686_31_gram3404_run0_eq

private def box27686_31_gram3404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3404_run0 0 0 3 7 (162641926135654) false).map Grid.toRows)
private def box27686_31_gram3404_left : Option (Grid 12) := box27686_31_gram3404_leftRows.map Grid.ofRows
private theorem box27686_31_gram3404_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3404_run0 0 0 3 7 (162641926135654) false = box27686_31_gram3404_left := by decide +kernel

private def box27686_31_gram3404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3404_run0 0 0 3 7 (162641926135654) true).map Grid.toRows)
private def box27686_31_gram3404_right : Option (Grid 12) := box27686_31_gram3404_rightRows.map Grid.ofRows
private theorem box27686_31_gram3404_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3404_run0 0 0 3 7 (162641926135654) true = box27686_31_gram3404_right := by decide +kernel

private theorem box27686_31_gram3405_run : box27686_31_gram3404_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3404_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3404_left

private def box27686_31_gram3405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3404_left 0 0 1 10 (164880669269076) false).map Grid.toRows)
private def box27686_31_gram3405_left : Option (Grid 12) := box27686_31_gram3405_leftRows.map Grid.ofRows
private theorem box27686_31_gram3405_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3404_left 0 0 1 10 (164880669269076) false = box27686_31_gram3405_left := by decide +kernel

private def box27686_31_gram3405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3404_left 0 0 1 10 (164880669269076) true).map Grid.toRows)
private def box27686_31_gram3405_right : Option (Grid 12) := box27686_31_gram3405_rightRows.map Grid.ofRows
private theorem box27686_31_gram3405_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3404_left 0 0 1 10 (164880669269076) true = box27686_31_gram3405_right := by decide +kernel

private theorem box27686_31_gram3406_run : box27686_31_gram3405_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3405_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3405_left

private def box27686_31_gram3406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3405_left 0 0 1 7 (-71808159619818) false).map Grid.toRows)
private def box27686_31_gram3406_left : Option (Grid 12) := box27686_31_gram3406_leftRows.map Grid.ofRows
private theorem box27686_31_gram3406_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3405_left 0 0 1 7 (-71808159619818) false = box27686_31_gram3406_left := by decide +kernel

private def box27686_31_gram3406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3405_left 0 0 1 7 (-71808159619818) true).map Grid.toRows)
private def box27686_31_gram3406_right : Option (Grid 12) := box27686_31_gram3406_rightRows.map Grid.ofRows
private theorem box27686_31_gram3406_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3405_left 0 0 1 7 (-71808159619818) true = box27686_31_gram3406_right := by decide +kernel

private def box27686_31_gram3407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3406_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_31_gram3407_run0 : Option (Grid 12) := box27686_31_gram3407_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3407_run0_eq : (box27686_31_gram3406_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_31_gram3407_run0 := by decide +kernel

private theorem box27686_31_gram3407_run : box27686_31_gram3406_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_31_gram3407_run0 :=
  box27686_31_gram3407_run0_eq

def box27686_31_gram3407 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_31_gram3407_checked : box27686_31_gram3407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3406_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3407_run (by decide +kernel)

private theorem box27686_31_gram3408_run : box27686_31_gram3406_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3406_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3406_right

private def box27686_31_gram3408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3406_right 0 0 3 7 (139304833608244) false).map Grid.toRows)
private def box27686_31_gram3408_left : Option (Grid 12) := box27686_31_gram3408_leftRows.map Grid.ofRows
private theorem box27686_31_gram3408_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3406_right 0 0 3 7 (139304833608244) false = box27686_31_gram3408_left := by decide +kernel

private def box27686_31_gram3408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3406_right 0 0 3 7 (139304833608244) true).map Grid.toRows)
private def box27686_31_gram3408_right : Option (Grid 12) := box27686_31_gram3408_rightRows.map Grid.ofRows
private theorem box27686_31_gram3408_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3406_right 0 0 3 7 (139304833608244) true = box27686_31_gram3408_right := by decide +kernel

private def box27686_31_gram3409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3408_left.bind (run row27686Orientation.signs 2 0x43a7a273))).map Grid.toRows)
private def box27686_31_gram3409_run0 : Option (Grid 12) := box27686_31_gram3409_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3409_run0_eq : (box27686_31_gram3408_left.bind (run row27686Orientation.signs 2 0x43a7a273)) = box27686_31_gram3409_run0 := by decide +kernel

private theorem box27686_31_gram3409_run : box27686_31_gram3408_left.bind (run row27686Orientation.signs 2 0x43a7a273) = box27686_31_gram3409_run0 :=
  box27686_31_gram3409_run0_eq

private def box27686_31_gram3409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3409_run0 0 0 1 10 (142471575078895) false).map Grid.toRows)
private def box27686_31_gram3409_left : Option (Grid 12) := box27686_31_gram3409_leftRows.map Grid.ofRows
private theorem box27686_31_gram3409_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3409_run0 0 0 1 10 (142471575078895) false = box27686_31_gram3409_left := by decide +kernel

private def box27686_31_gram3409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3409_run0 0 0 1 10 (142471575078895) true).map Grid.toRows)
private def box27686_31_gram3409_right : Option (Grid 12) := box27686_31_gram3409_rightRows.map Grid.ofRows
private theorem box27686_31_gram3409_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3409_run0 0 0 1 10 (142471575078895) true = box27686_31_gram3409_right := by decide +kernel

private theorem box27686_31_gram3410_run : box27686_31_gram3409_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3409_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3409_left

private def box27686_31_gram3410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3409_left 0 0 1 7 (-51117131873904) false).map Grid.toRows)
private def box27686_31_gram3410_left : Option (Grid 12) := box27686_31_gram3410_leftRows.map Grid.ofRows
private theorem box27686_31_gram3410_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3409_left 0 0 1 7 (-51117131873904) false = box27686_31_gram3410_left := by decide +kernel

private def box27686_31_gram3410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3409_left 0 0 1 7 (-51117131873904) true).map Grid.toRows)
private def box27686_31_gram3410_right : Option (Grid 12) := box27686_31_gram3410_rightRows.map Grid.ofRows
private theorem box27686_31_gram3410_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3409_left 0 0 1 7 (-51117131873904) true = box27686_31_gram3410_right := by decide +kernel

private def box27686_31_gram3411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3410_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_31_gram3411_run0 : Option (Grid 12) := box27686_31_gram3411_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3411_run0_eq : (box27686_31_gram3410_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_31_gram3411_run0 := by decide +kernel

private theorem box27686_31_gram3411_run : box27686_31_gram3410_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_31_gram3411_run0 :=
  box27686_31_gram3411_run0_eq

def box27686_31_gram3411 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_31_gram3411_checked : box27686_31_gram3411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3410_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3411_run (by decide +kernel)

private def box27686_31_gram3412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3410_right.bind (run row27686Orientation.signs 6 0x321021303210213032a7a371))).map Grid.toRows)
private def box27686_31_gram3412_run0 : Option (Grid 12) := box27686_31_gram3412_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3412_run0_eq : (box27686_31_gram3410_right.bind (run row27686Orientation.signs 6 0x321021303210213032a7a371)) = box27686_31_gram3412_run0 := by decide +kernel

private theorem box27686_31_gram3412_run : box27686_31_gram3410_right.bind (run row27686Orientation.signs 6 0x321021303210213032a7a371) = box27686_31_gram3412_run0 :=
  box27686_31_gram3412_run0_eq

private def box27686_31_gram3412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3412_run0 0 0 3 7 (127636287344539) false).map Grid.toRows)
private def box27686_31_gram3412_left : Option (Grid 12) := box27686_31_gram3412_leftRows.map Grid.ofRows
private theorem box27686_31_gram3412_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3412_run0 0 0 3 7 (127636287344539) false = box27686_31_gram3412_left := by decide +kernel

private def box27686_31_gram3412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3412_run0 0 0 3 7 (127636287344539) true).map Grid.toRows)
private def box27686_31_gram3412_right : Option (Grid 12) := box27686_31_gram3412_rightRows.map Grid.ofRows
private theorem box27686_31_gram3412_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3412_run0 0 0 3 7 (127636287344539) true = box27686_31_gram3412_right := by decide +kernel

private def box27686_31_gram3413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3412_left.bind (run row27686Orientation.signs 6 0x321021303210213032a7a371))).map Grid.toRows)
private def box27686_31_gram3413_run0 : Option (Grid 12) := box27686_31_gram3413_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3413_run0_eq : (box27686_31_gram3412_left.bind (run row27686Orientation.signs 6 0x321021303210213032a7a371)) = box27686_31_gram3413_run0 := by decide +kernel

private theorem box27686_31_gram3413_run : box27686_31_gram3412_left.bind (run row27686Orientation.signs 6 0x321021303210213032a7a371) = box27686_31_gram3413_run0 :=
  box27686_31_gram3413_run0_eq

private def box27686_31_gram3413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3413_run0 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram3413_left : Option (Grid 12) := box27686_31_gram3413_leftRows.map Grid.ofRows
private theorem box27686_31_gram3413_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3413_run0 0 0 1 10 (131267027983804) false = box27686_31_gram3413_left := by decide +kernel

private def box27686_31_gram3413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3413_run0 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram3413_right : Option (Grid 12) := box27686_31_gram3413_rightRows.map Grid.ofRows
private theorem box27686_31_gram3413_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3413_run0 0 0 1 10 (131267027983804) true = box27686_31_gram3413_right := by decide +kernel

private def box27686_31_gram3414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3413_left.bind (run row27686Orientation.signs 3 0x6320602175a1))).map Grid.toRows)
private def box27686_31_gram3414_run0 : Option (Grid 12) := box27686_31_gram3414_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3414_run0_eq : (box27686_31_gram3413_left.bind (run row27686Orientation.signs 3 0x6320602175a1)) = box27686_31_gram3414_run0 := by decide +kernel

private theorem box27686_31_gram3414_run : box27686_31_gram3413_left.bind (run row27686Orientation.signs 3 0x6320602175a1) = box27686_31_gram3414_run0 :=
  box27686_31_gram3414_run0_eq

private def box27686_31_gram3414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3414_run0 0 0 1 7 (-40771618000947) false).map Grid.toRows)
private def box27686_31_gram3414_left : Option (Grid 12) := box27686_31_gram3414_leftRows.map Grid.ofRows
private theorem box27686_31_gram3414_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3414_run0 0 0 1 7 (-40771618000947) false = box27686_31_gram3414_left := by decide +kernel

private def box27686_31_gram3414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3414_run0 0 0 1 7 (-40771618000947) true).map Grid.toRows)
private def box27686_31_gram3414_right : Option (Grid 12) := box27686_31_gram3414_rightRows.map Grid.ofRows
private theorem box27686_31_gram3414_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3414_run0 0 0 1 7 (-40771618000947) true = box27686_31_gram3414_right := by decide +kernel

private def box27686_31_gram3415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3414_left.bind (run row27686Orientation.signs 32 0xa382a372a271826182a02130321086b996b821a798b661a58193807387a2a6719671a27182618621762198a082a02130321086b921a798b661a58073a6719671a2718621762198a0a9402130321021a7617587a382a397539043a372a271a051405195415031762182a021303210617554715371a271a051543176218230213032a78073507376539143615275a1a471a37153714371527175317031))).map Grid.toRows)
private def box27686_31_gram3415_run0 : Option (Grid 12) := box27686_31_gram3415_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3415_run0_eq : (box27686_31_gram3414_left.bind (run row27686Orientation.signs 32 0xa382a372a271826182a02130321086b996b821a798b661a58193807387a2a6719671a27182618621762198a082a02130321086b921a798b661a58073a6719671a2718621762198a0a9402130321021a7617587a382a397539043a372a271a051405195415031762182a021303210617554715371a271a051543176218230213032a78073507376539143615275a1a471a37153714371527175317031)) = box27686_31_gram3415_run0 := by decide +kernel

private def box27686_31_gram3415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3415_run0.bind (run row27686Orientation.signs 32 0xa382a372a271826182a02130321086b996b821a798b661a58193807387a2a6719671a27182618621762198a082a02130321086b921a798b661a58073a6719671a2718621762198a0a9402130321021a7617587a382a397539043a372))).map Grid.toRows)
private def box27686_31_gram3415_run32 : Option (Grid 12) := box27686_31_gram3415_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3415_run32_eq : (box27686_31_gram3415_run0.bind (run row27686Orientation.signs 32 0xa382a372a271826182a02130321086b996b821a798b661a58193807387a2a6719671a27182618621762198a082a02130321086b921a798b661a58073a6719671a2718621762198a0a9402130321021a7617587a382a397539043a372)) = box27686_31_gram3415_run32 := by decide +kernel

private def box27686_31_gram3415_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3415_run32.bind (run row27686Orientation.signs 14 0xa382a372a271826182a02130321086b996b821a798b661a581938073))).map Grid.toRows)
private def box27686_31_gram3415_run64 : Option (Grid 12) := box27686_31_gram3415_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3415_run64_eq : (box27686_31_gram3415_run32.bind (run row27686Orientation.signs 14 0xa382a372a271826182a02130321086b996b821a798b661a581938073)) = box27686_31_gram3415_run64 := by decide +kernel

private theorem box27686_31_gram3415_run : box27686_31_gram3414_left.bind (run row27686Orientation.signs 78 0xa382a372a271826182a02130321086b996b821a798b661a58193807387a2a6719671a27182618621762198a082a02130321086b921a798b661a58073a6719671a2718621762198a0a9402130321021a7617587a382a397539043a372a271a051405195415031762182a021303210617554715371a271a051543176218230213032a78073507376539143615275a1a471a37153714371527175317031) = box27686_31_gram3415_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xa382a372a271826182a02130321086b996b821a798b661a58193807387a2a6719671a27182618621762198a082a02130321086b921a798b661a58073a6719671a2718621762198a0a9402130321021a7617587a382a397539043a372a271a051405195415031762182a021303210617554715371a271a051543176218230213032a78073507376539143615275a1a471a37153714371527175317031 box27686_31_gram3415_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xa382a372a271826182a02130321086b996b821a798b661a58193807387a2a6719671a27182618621762198a082a02130321086b921a798b661a58073a6719671a2718621762198a0a9402130321021a7617587a382a397539043a372 box27686_31_gram3415_run32_eq (box27686_31_gram3415_run64_eq))

def box27686_31_gram3415 : Tree 12 := .close 78 0xa382a372a271826182a02130321086b996b821a798b661a58193807387a2a6719671a27182618621762198a082a02130321086b921a798b661a58073a6719671a2718621762198a0a9402130321021a7617587a382a397539043a372a271a051405195415031762182a021303210617554715371a271a051543176218230213032a78073507376539143615275a1a471a37153714371527175317031
private theorem box27686_31_gram3415_checked : box27686_31_gram3415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3414_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3415_run (by decide +kernel)

private def box27686_31_gram3416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3414_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271))).map Grid.toRows)
private def box27686_31_gram3416_run0 : Option (Grid 12) := box27686_31_gram3416_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3416_run0_eq : (box27686_31_gram3414_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271)) = box27686_31_gram3416_run0 := by decide +kernel

private theorem box27686_31_gram3416_run : box27686_31_gram3414_right.bind (run row27686Orientation.signs 5 0x321032a721a7a371a271) = box27686_31_gram3416_run0 :=
  box27686_31_gram3416_run0_eq

def box27686_31_gram3416 : Tree 12 := .close 5 0x321032a721a7a371a271
private theorem box27686_31_gram3416_checked : box27686_31_gram3416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3414_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3416_run (by decide +kernel)

def box27686_31_gram3414 : Tree 12 := .split 3 0x6320602175a1 1 7 (-40771618000947) box27686_31_gram3415 box27686_31_gram3416
private theorem box27686_31_gram3414_checked : box27686_31_gram3414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3413_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3414_run box27686_31_gram3414_left_eq box27686_31_gram3414_right_eq box27686_31_gram3415_checked box27686_31_gram3416_checked

private def box27686_31_gram3417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3413_right.bind (run row27686Orientation.signs 8 0x10a3a372321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_31_gram3417_run0 : Option (Grid 12) := box27686_31_gram3417_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3417_run0_eq : (box27686_31_gram3413_right.bind (run row27686Orientation.signs 8 0x10a3a372321021a7a271213032a7a371)) = box27686_31_gram3417_run0 := by decide +kernel

private theorem box27686_31_gram3417_run : box27686_31_gram3413_right.bind (run row27686Orientation.signs 8 0x10a3a372321021a7a271213032a7a371) = box27686_31_gram3417_run0 :=
  box27686_31_gram3417_run0_eq

def box27686_31_gram3417 : Tree 12 := .close 8 0x10a3a372321021a7a271213032a7a371
private theorem box27686_31_gram3417_checked : box27686_31_gram3417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3413_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3417_run (by decide +kernel)

def box27686_31_gram3413 : Tree 12 := .split 6 0x321021303210213032a7a371 1 10 (131267027983804) box27686_31_gram3414 box27686_31_gram3417
private theorem box27686_31_gram3413_checked : box27686_31_gram3413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3412_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3413_run box27686_31_gram3413_left_eq box27686_31_gram3413_right_eq box27686_31_gram3414_checked box27686_31_gram3417_checked

private def box27686_31_gram3418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3412_right.bind (run row27686Orientation.signs 20 0xa372a271a2515231a3212130321032a7a3212130321032a7a271a32121303210a271213032a7a371))).map Grid.toRows)
private def box27686_31_gram3418_run0 : Option (Grid 12) := box27686_31_gram3418_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3418_run0_eq : (box27686_31_gram3412_right.bind (run row27686Orientation.signs 20 0xa372a271a2515231a3212130321032a7a3212130321032a7a271a32121303210a271213032a7a371)) = box27686_31_gram3418_run0 := by decide +kernel

private theorem box27686_31_gram3418_run : box27686_31_gram3412_right.bind (run row27686Orientation.signs 20 0xa372a271a2515231a3212130321032a7a3212130321032a7a271a32121303210a271213032a7a371) = box27686_31_gram3418_run0 :=
  box27686_31_gram3418_run0_eq

def box27686_31_gram3418 : Tree 12 := .close 20 0xa372a271a2515231a3212130321032a7a3212130321032a7a271a32121303210a271213032a7a371
private theorem box27686_31_gram3418_checked : box27686_31_gram3418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3412_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3418_run (by decide +kernel)

def box27686_31_gram3412 : Tree 12 := .split 6 0x321021303210213032a7a371 3 7 (127636287344539) box27686_31_gram3413 box27686_31_gram3418
private theorem box27686_31_gram3412_checked : box27686_31_gram3412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3410_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3412_run box27686_31_gram3412_left_eq box27686_31_gram3412_right_eq box27686_31_gram3413_checked box27686_31_gram3418_checked

def box27686_31_gram3410 : Tree 12 := .split 0 0x0 1 7 (-51117131873904) box27686_31_gram3411 box27686_31_gram3412
private theorem box27686_31_gram3410_checked : box27686_31_gram3410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3409_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3410_run box27686_31_gram3410_left_eq box27686_31_gram3410_right_eq box27686_31_gram3411_checked box27686_31_gram3412_checked

private def box27686_31_gram3419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3409_right.bind (run row27686Orientation.signs 25 0xa372a2515231a3212130321032a7a273a3212130321032a7a273a372a3212130321032a7a271a3515341213032a754a1a351))).map Grid.toRows)
private def box27686_31_gram3419_run0 : Option (Grid 12) := box27686_31_gram3419_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3419_run0_eq : (box27686_31_gram3409_right.bind (run row27686Orientation.signs 25 0xa372a2515231a3212130321032a7a273a3212130321032a7a273a372a3212130321032a7a271a3515341213032a754a1a351)) = box27686_31_gram3419_run0 := by decide +kernel

private theorem box27686_31_gram3419_run : box27686_31_gram3409_right.bind (run row27686Orientation.signs 25 0xa372a2515231a3212130321032a7a273a3212130321032a7a273a372a3212130321032a7a271a3515341213032a754a1a351) = box27686_31_gram3419_run0 :=
  box27686_31_gram3419_run0_eq

def box27686_31_gram3419 : Tree 12 := .close 25 0xa372a2515231a3212130321032a7a273a3212130321032a7a273a372a3212130321032a7a271a3515341213032a754a1a351
private theorem box27686_31_gram3419_checked : box27686_31_gram3419.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3409_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3419_run (by decide +kernel)

def box27686_31_gram3409 : Tree 12 := .split 2 0x43a7a273 1 10 (142471575078895) box27686_31_gram3410 box27686_31_gram3419
private theorem box27686_31_gram3409_checked : box27686_31_gram3409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3408_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3409_run box27686_31_gram3409_left_eq box27686_31_gram3409_right_eq box27686_31_gram3410_checked box27686_31_gram3419_checked

private def box27686_31_gram3420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3408_right.bind (run row27686Orientation.signs 5 0x731071a5709375317031))).map Grid.toRows)
private def box27686_31_gram3420_run0 : Option (Grid 12) := box27686_31_gram3420_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3420_run0_eq : (box27686_31_gram3408_right.bind (run row27686Orientation.signs 5 0x731071a5709375317031)) = box27686_31_gram3420_run0 := by decide +kernel

private theorem box27686_31_gram3420_run : box27686_31_gram3408_right.bind (run row27686Orientation.signs 5 0x731071a5709375317031) = box27686_31_gram3420_run0 :=
  box27686_31_gram3420_run0_eq

def box27686_31_gram3420 : Tree 12 := .close 5 0x731071a5709375317031
private theorem box27686_31_gram3420_checked : box27686_31_gram3420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3408_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3420_run (by decide +kernel)

def box27686_31_gram3408 : Tree 12 := .split 0 0x0 3 7 (139304833608244) box27686_31_gram3409 box27686_31_gram3420
private theorem box27686_31_gram3408_checked : box27686_31_gram3408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3406_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3408_run box27686_31_gram3408_left_eq box27686_31_gram3408_right_eq box27686_31_gram3409_checked box27686_31_gram3420_checked

def box27686_31_gram3406 : Tree 12 := .split 0 0x0 1 7 (-71808159619818) box27686_31_gram3407 box27686_31_gram3408
private theorem box27686_31_gram3406_checked : box27686_31_gram3406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3405_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3406_run box27686_31_gram3406_left_eq box27686_31_gram3406_right_eq box27686_31_gram3407_checked box27686_31_gram3408_checked

private def box27686_31_gram3421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3405_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_31_gram3421_run0 : Option (Grid 12) := box27686_31_gram3421_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3421_run0_eq : (box27686_31_gram3405_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_31_gram3421_run0 := by decide +kernel

private theorem box27686_31_gram3421_run : box27686_31_gram3405_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_31_gram3421_run0 :=
  box27686_31_gram3421_run0_eq

def box27686_31_gram3421 : Tree 12 := .close 1 0xa031
private theorem box27686_31_gram3421_checked : box27686_31_gram3421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3405_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3421_run (by decide +kernel)

def box27686_31_gram3405 : Tree 12 := .split 0 0x0 1 10 (164880669269076) box27686_31_gram3406 box27686_31_gram3421
private theorem box27686_31_gram3405_checked : box27686_31_gram3405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3404_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3405_run box27686_31_gram3405_left_eq box27686_31_gram3405_right_eq box27686_31_gram3406_checked box27686_31_gram3421_checked

private def box27686_31_gram3422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3404_right.bind (run row27686Orientation.signs 2 0x97317130))).map Grid.toRows)
private def box27686_31_gram3422_run0 : Option (Grid 12) := box27686_31_gram3422_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3422_run0_eq : (box27686_31_gram3404_right.bind (run row27686Orientation.signs 2 0x97317130)) = box27686_31_gram3422_run0 := by decide +kernel

private theorem box27686_31_gram3422_run : box27686_31_gram3404_right.bind (run row27686Orientation.signs 2 0x97317130) = box27686_31_gram3422_run0 :=
  box27686_31_gram3422_run0_eq

def box27686_31_gram3422 : Tree 12 := .close 2 0x97317130
private theorem box27686_31_gram3422_checked : box27686_31_gram3422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3404_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3422_run (by decide +kernel)

def box27686_31_gram3404 : Tree 12 := .split 1 0xa351 3 7 (162641926135654) box27686_31_gram3405 box27686_31_gram3422
theorem box27686_31_gram3404_checked : box27686_31_gram3404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3350_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3404_run box27686_31_gram3404_left_eq box27686_31_gram3404_right_eq box27686_31_gram3405_checked box27686_31_gram3422_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
