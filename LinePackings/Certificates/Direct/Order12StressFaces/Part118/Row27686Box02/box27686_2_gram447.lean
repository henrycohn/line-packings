module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_2_gram447_run : box27686_2_gram446_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram446_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram446_left

private def box27686_2_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram446_left 0 0 1 7 (-38388397075799) false).map Grid.toRows)
private def box27686_2_gram447_left : Option (Grid 12) := box27686_2_gram447_leftRows.map Grid.ofRows
private theorem box27686_2_gram447_left_eq : splitChild? row27686Orientation.signs box27686_2_gram446_left 0 0 1 7 (-38388397075799) false = box27686_2_gram447_left := by decide +kernel

private def box27686_2_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram446_left 0 0 1 7 (-38388397075799) true).map Grid.toRows)
private def box27686_2_gram447_right : Option (Grid 12) := box27686_2_gram447_rightRows.map Grid.ofRows
private theorem box27686_2_gram447_right_eq : splitChild? row27686Orientation.signs box27686_2_gram446_left 0 0 1 7 (-38388397075799) true = box27686_2_gram447_right := by decide +kernel

private def box27686_2_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram447_left.bind (run row27686Orientation.signs 3 0x847143717031))).map Grid.toRows)
private def box27686_2_gram448_run0 : Option (Grid 12) := box27686_2_gram448_run0Rows.map Grid.ofRows
private theorem box27686_2_gram448_run0_eq : (box27686_2_gram447_left.bind (run row27686Orientation.signs 3 0x847143717031)) = box27686_2_gram448_run0 := by decide +kernel

private theorem box27686_2_gram448_run : box27686_2_gram447_left.bind (run row27686Orientation.signs 3 0x847143717031) = box27686_2_gram448_run0 :=
  box27686_2_gram448_run0_eq

private def box27686_2_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram448_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram448_left : Option (Grid 12) := box27686_2_gram448_leftRows.map Grid.ofRows
private theorem box27686_2_gram448_left_eq : splitChild? row27686Orientation.signs box27686_2_gram448_run0 0 0 1 10 (85803722768117) false = box27686_2_gram448_left := by decide +kernel

private def box27686_2_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram448_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram448_right : Option (Grid 12) := box27686_2_gram448_rightRows.map Grid.ofRows
private theorem box27686_2_gram448_right_eq : splitChild? row27686Orientation.signs box27686_2_gram448_run0 0 0 1 10 (85803722768117) true = box27686_2_gram448_right := by decide +kernel

private def box27686_2_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram448_left.bind (run row27686Orientation.signs 24 0x8741849098408174807387a180914081903184909180987491748174978384a1a48140818490984084a7807387a1a471))).map Grid.toRows)
private def box27686_2_gram449_run0 : Option (Grid 12) := box27686_2_gram449_run0Rows.map Grid.ofRows
private theorem box27686_2_gram449_run0_eq : (box27686_2_gram448_left.bind (run row27686Orientation.signs 24 0x8741849098408174807387a180914081903184909180987491748174978384a1a48140818490984084a7807387a1a471)) = box27686_2_gram449_run0 := by decide +kernel

private theorem box27686_2_gram449_run : box27686_2_gram448_left.bind (run row27686Orientation.signs 24 0x8741849098408174807387a180914081903184909180987491748174978384a1a48140818490984084a7807387a1a471) = box27686_2_gram449_run0 :=
  box27686_2_gram449_run0_eq

def box27686_2_gram449 : Tree 12 := .close 24 0x8741849098408174807387a180914081903184909180987491748174978384a1a48140818490984084a7807387a1a471
private theorem box27686_2_gram449_checked : box27686_2_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram448_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram449_run (by decide +kernel)

private def box27686_2_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram448_right.bind (run row27686Orientation.signs 32 0xb398b1987094b18471849174b193819397839173807387a1809198718471874197319031b398b7947184917481939783917387a184a18791a48198719731849091748193978384739173807387a1987197319031917481939783917387a198719731917481939783917387a198719731917481939783917387a19871973191748193978387a19871819391739871973191749783917398719731917497834031984084938473437140319180983043a7807387a1a471a371))).map Grid.toRows)
private def box27686_2_gram450_run0 : Option (Grid 12) := box27686_2_gram450_run0Rows.map Grid.ofRows
private theorem box27686_2_gram450_run0_eq : (box27686_2_gram448_right.bind (run row27686Orientation.signs 32 0xb398b1987094b18471849174b193819397839173807387a1809198718471874197319031b398b7947184917481939783917387a184a18791a48198719731849091748193978384739173807387a1987197319031917481939783917387a198719731917481939783917387a198719731917481939783917387a19871973191748193978387a19871819391739871973191749783917398719731917497834031984084938473437140319180983043a7807387a1a471a371)) = box27686_2_gram450_run0 := by decide +kernel

private def box27686_2_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram450_run0.bind (run row27686Orientation.signs 32 0xb398b1987094b18471849174b193819397839173807387a1809198718471874197319031b398b7947184917481939783917387a184a18791a48198719731849091748193978384739173807387a1987197319031917481939783917387a198719731917481939783917387a1987197319174819397839173))).map Grid.toRows)
private def box27686_2_gram450_run32 : Option (Grid 12) := box27686_2_gram450_run32Rows.map Grid.ofRows
private theorem box27686_2_gram450_run32_eq : (box27686_2_gram450_run0.bind (run row27686Orientation.signs 32 0xb398b1987094b18471849174b193819397839173807387a1809198718471874197319031b398b7947184917481939783917387a184a18791a48198719731849091748193978384739173807387a1987197319031917481939783917387a198719731917481939783917387a1987197319174819397839173)) = box27686_2_gram450_run32 := by decide +kernel

private def box27686_2_gram450_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram450_run32.bind (run row27686Orientation.signs 28 0xb398b1987094b18471849174b193819397839173807387a1809198718471874197319031b398b7947184917481939783917387a184a18791))).map Grid.toRows)
private def box27686_2_gram450_run64 : Option (Grid 12) := box27686_2_gram450_run64Rows.map Grid.ofRows
private theorem box27686_2_gram450_run64_eq : (box27686_2_gram450_run32.bind (run row27686Orientation.signs 28 0xb398b1987094b18471849174b193819397839173807387a1809198718471874197319031b398b7947184917481939783917387a184a18791)) = box27686_2_gram450_run64 := by decide +kernel

private theorem box27686_2_gram450_run : box27686_2_gram448_right.bind (run row27686Orientation.signs 92 0xb398b1987094b18471849174b193819397839173807387a1809198718471874197319031b398b7947184917481939783917387a184a18791a48198719731849091748193978384739173807387a1987197319031917481939783917387a198719731917481939783917387a198719731917481939783917387a19871973191748193978387a19871819391739871973191749783917398719731917497834031984084938473437140319180983043a7807387a1a471a371) = box27686_2_gram450_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0xb398b1987094b18471849174b193819397839173807387a1809198718471874197319031b398b7947184917481939783917387a184a18791a48198719731849091748193978384739173807387a1987197319031917481939783917387a198719731917481939783917387a198719731917481939783917387a19871973191748193978387a19871819391739871973191749783917398719731917497834031984084938473437140319180983043a7807387a1a471a371 box27686_2_gram450_run0_eq (run_from_eq row27686Orientation.signs 32 28 0xb398b1987094b18471849174b193819397839173807387a1809198718471874197319031b398b7947184917481939783917387a184a18791a48198719731849091748193978384739173807387a1987197319031917481939783917387a198719731917481939783917387a1987197319174819397839173 box27686_2_gram450_run32_eq (box27686_2_gram450_run64_eq))

private def box27686_2_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram450_run64 0 0 3 7 (70909319857051) false).map Grid.toRows)
private def box27686_2_gram450_left : Option (Grid 12) := box27686_2_gram450_leftRows.map Grid.ofRows
private theorem box27686_2_gram450_left_eq : splitChild? row27686Orientation.signs box27686_2_gram450_run64 0 0 3 7 (70909319857051) false = box27686_2_gram450_left := by decide +kernel

private def box27686_2_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram450_run64 0 0 3 7 (70909319857051) true).map Grid.toRows)
private def box27686_2_gram450_right : Option (Grid 12) := box27686_2_gram450_rightRows.map Grid.ofRows
private theorem box27686_2_gram450_right_eq : splitChild? row27686Orientation.signs box27686_2_gram450_run64 0 0 3 7 (70909319857051) true = box27686_2_gram450_right := by decide +kernel

private def box27686_2_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram450_left.bind (run row27686Orientation.signs 10 0x52b6b573b273527375a1b7818741849032709840))).map Grid.toRows)
private def box27686_2_gram451_run0 : Option (Grid 12) := box27686_2_gram451_run0Rows.map Grid.ofRows
private theorem box27686_2_gram451_run0_eq : (box27686_2_gram450_left.bind (run row27686Orientation.signs 10 0x52b6b573b273527375a1b7818741849032709840)) = box27686_2_gram451_run0 := by decide +kernel

private theorem box27686_2_gram451_run : box27686_2_gram450_left.bind (run row27686Orientation.signs 10 0x52b6b573b273527375a1b7818741849032709840) = box27686_2_gram451_run0 :=
  box27686_2_gram451_run0_eq

def box27686_2_gram451 : Tree 12 := .close 10 0x52b6b573b273527375a1b7818741849032709840
private theorem box27686_2_gram451_checked : box27686_2_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram450_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram451_run (by decide +kernel)

private def box27686_2_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram450_right.bind (run row27686Orientation.signs 7 0x91749783917387a1978198719731))).map Grid.toRows)
private def box27686_2_gram452_run0 : Option (Grid 12) := box27686_2_gram452_run0Rows.map Grid.ofRows
private theorem box27686_2_gram452_run0_eq : (box27686_2_gram450_right.bind (run row27686Orientation.signs 7 0x91749783917387a1978198719731)) = box27686_2_gram452_run0 := by decide +kernel

private theorem box27686_2_gram452_run : box27686_2_gram450_right.bind (run row27686Orientation.signs 7 0x91749783917387a1978198719731) = box27686_2_gram452_run0 :=
  box27686_2_gram452_run0_eq

def box27686_2_gram452 : Tree 12 := .close 7 0x91749783917387a1978198719731
private theorem box27686_2_gram452_checked : box27686_2_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram450_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram452_run (by decide +kernel)

def box27686_2_gram450 : Tree 12 := .split 92 0xb398b1987094b18471849174b193819397839173807387a1809198718471874197319031b398b7947184917481939783917387a184a18791a48198719731849091748193978384739173807387a1987197319031917481939783917387a198719731917481939783917387a198719731917481939783917387a19871973191748193978387a19871819391739871973191749783917398719731917497834031984084938473437140319180983043a7807387a1a471a371 3 7 (70909319857051) box27686_2_gram451 box27686_2_gram452
private theorem box27686_2_gram450_checked : box27686_2_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram448_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram450_run box27686_2_gram450_left_eq box27686_2_gram450_right_eq box27686_2_gram451_checked box27686_2_gram452_checked

def box27686_2_gram448 : Tree 12 := .split 3 0x847143717031 1 10 (85803722768117) box27686_2_gram449 box27686_2_gram450
private theorem box27686_2_gram448_checked : box27686_2_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram447_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram448_run box27686_2_gram448_left_eq box27686_2_gram448_right_eq box27686_2_gram449_checked box27686_2_gram450_checked

private def box27686_2_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram447_right.bind (run row27686Orientation.signs 9 0x2130321021303210217332102173a273a371))).map Grid.toRows)
private def box27686_2_gram453_run0 : Option (Grid 12) := box27686_2_gram453_run0Rows.map Grid.ofRows
private theorem box27686_2_gram453_run0_eq : (box27686_2_gram447_right.bind (run row27686Orientation.signs 9 0x2130321021303210217332102173a273a371)) = box27686_2_gram453_run0 := by decide +kernel

private theorem box27686_2_gram453_run : box27686_2_gram447_right.bind (run row27686Orientation.signs 9 0x2130321021303210217332102173a273a371) = box27686_2_gram453_run0 :=
  box27686_2_gram453_run0_eq

private def box27686_2_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram453_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram453_left : Option (Grid 12) := box27686_2_gram453_leftRows.map Grid.ofRows
private theorem box27686_2_gram453_left_eq : splitChild? row27686Orientation.signs box27686_2_gram453_run0 0 0 1 10 (85803722768117) false = box27686_2_gram453_left := by decide +kernel

private def box27686_2_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram453_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram453_right : Option (Grid 12) := box27686_2_gram453_rightRows.map Grid.ofRows
private theorem box27686_2_gram453_right_eq : splitChild? row27686Orientation.signs box27686_2_gram453_run0 0 0 1 10 (85803722768117) true = box27686_2_gram453_right := by decide +kernel

private def box27686_2_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram453_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_2_gram454_run0 : Option (Grid 12) := box27686_2_gram454_run0Rows.map Grid.ofRows
private theorem box27686_2_gram454_run0_eq : (box27686_2_gram453_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_2_gram454_run0 := by decide +kernel

private theorem box27686_2_gram454_run : box27686_2_gram453_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_2_gram454_run0 :=
  box27686_2_gram454_run0_eq

private def box27686_2_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram454_run0 0 0 3 7 (70909319857051) false).map Grid.toRows)
private def box27686_2_gram454_left : Option (Grid 12) := box27686_2_gram454_leftRows.map Grid.ofRows
private theorem box27686_2_gram454_left_eq : splitChild? row27686Orientation.signs box27686_2_gram454_run0 0 0 3 7 (70909319857051) false = box27686_2_gram454_left := by decide +kernel

private def box27686_2_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram454_run0 0 0 3 7 (70909319857051) true).map Grid.toRows)
private def box27686_2_gram454_right : Option (Grid 12) := box27686_2_gram454_rightRows.map Grid.ofRows
private theorem box27686_2_gram454_right_eq : splitChild? row27686Orientation.signs box27686_2_gram454_run0 0 0 3 7 (70909319857051) true = box27686_2_gram454_right := by decide +kernel

private def box27686_2_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram454_left.bind (run row27686Orientation.signs 32 0x8061803160212130321061872186817686756175826586738273617380735263763263a8a621862161a5a685a6212130321086a561a58573a653635287a18571a2712130632032108273527381736072703287a12130321081737653637287a1213032102173a37153717031))).map Grid.toRows)
private def box27686_2_gram455_run0 : Option (Grid 12) := box27686_2_gram455_run0Rows.map Grid.ofRows
private theorem box27686_2_gram455_run0_eq : (box27686_2_gram454_left.bind (run row27686Orientation.signs 32 0x8061803160212130321061872186817686756175826586738273617380735263763263a8a621862161a5a685a6212130321086a561a58573a653635287a18571a2712130632032108273527381736072703287a12130321081737653637287a1213032102173a37153717031)) = box27686_2_gram455_run0 := by decide +kernel

private def box27686_2_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram455_run0.bind (run row27686Orientation.signs 22 0x8061803160212130321061872186817686756175826586738273617380735263763263a8a621862161a5a685))).map Grid.toRows)
private def box27686_2_gram455_run32 : Option (Grid 12) := box27686_2_gram455_run32Rows.map Grid.ofRows
private theorem box27686_2_gram455_run32_eq : (box27686_2_gram455_run0.bind (run row27686Orientation.signs 22 0x8061803160212130321061872186817686756175826586738273617380735263763263a8a621862161a5a685)) = box27686_2_gram455_run32 := by decide +kernel

private theorem box27686_2_gram455_run : box27686_2_gram454_left.bind (run row27686Orientation.signs 54 0x8061803160212130321061872186817686756175826586738273617380735263763263a8a621862161a5a685a6212130321086a561a58573a653635287a18571a2712130632032108273527381736072703287a12130321081737653637287a1213032102173a37153717031) = box27686_2_gram455_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x8061803160212130321061872186817686756175826586738273617380735263763263a8a621862161a5a685a6212130321086a561a58573a653635287a18571a2712130632032108273527381736072703287a12130321081737653637287a1213032102173a37153717031 box27686_2_gram455_run0_eq (box27686_2_gram455_run32_eq)

def box27686_2_gram455 : Tree 12 := .close 54 0x8061803160212130321061872186817686756175826586738273617380735263763263a8a621862161a5a685a6212130321086a561a58573a653635287a18571a2712130632032108273527381736072703287a12130321081737653637287a1213032102173a37153717031
private theorem box27686_2_gram455_checked : box27686_2_gram455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram454_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram455_run (by decide +kernel)

private def box27686_2_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram454_right.bind (run row27686Orientation.signs 9 0x978398303210807387a12130321021737031))).map Grid.toRows)
private def box27686_2_gram456_run0 : Option (Grid 12) := box27686_2_gram456_run0Rows.map Grid.ofRows
private theorem box27686_2_gram456_run0_eq : (box27686_2_gram454_right.bind (run row27686Orientation.signs 9 0x978398303210807387a12130321021737031)) = box27686_2_gram456_run0 := by decide +kernel

private theorem box27686_2_gram456_run : box27686_2_gram454_right.bind (run row27686Orientation.signs 9 0x978398303210807387a12130321021737031) = box27686_2_gram456_run0 :=
  box27686_2_gram456_run0_eq

private def box27686_2_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram456_run0 0 0 1 7 (-26534565652720) false).map Grid.toRows)
private def box27686_2_gram456_left : Option (Grid 12) := box27686_2_gram456_leftRows.map Grid.ofRows
private theorem box27686_2_gram456_left_eq : splitChild? row27686Orientation.signs box27686_2_gram456_run0 0 0 1 7 (-26534565652720) false = box27686_2_gram456_left := by decide +kernel

private def box27686_2_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram456_run0 0 0 1 7 (-26534565652720) true).map Grid.toRows)
private def box27686_2_gram456_right : Option (Grid 12) := box27686_2_gram456_rightRows.map Grid.ofRows
private theorem box27686_2_gram456_right_eq : splitChild? row27686Orientation.signs box27686_2_gram456_run0 0 0 1 7 (-26534565652720) true = box27686_2_gram456_right := by decide +kernel

private def box27686_2_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram456_left.bind (run row27686Orientation.signs 32 0x8174817387a1873184908193918391738173807387a19871973190314031918098109174819397838173807387a1987143719731918043a791748173807387a1a4717031))).map Grid.toRows)
private def box27686_2_gram457_run0 : Option (Grid 12) := box27686_2_gram457_run0Rows.map Grid.ofRows
private theorem box27686_2_gram457_run0_eq : (box27686_2_gram456_left.bind (run row27686Orientation.signs 32 0x8174817387a1873184908193918391738173807387a19871973190314031918098109174819397838173807387a1987143719731918043a791748173807387a1a4717031)) = box27686_2_gram457_run0 := by decide +kernel

private def box27686_2_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram457_run0.bind (run row27686Orientation.signs 2 0x81748173))).map Grid.toRows)
private def box27686_2_gram457_run32 : Option (Grid 12) := box27686_2_gram457_run32Rows.map Grid.ofRows
private theorem box27686_2_gram457_run32_eq : (box27686_2_gram457_run0.bind (run row27686Orientation.signs 2 0x81748173)) = box27686_2_gram457_run32 := by decide +kernel

private theorem box27686_2_gram457_run : box27686_2_gram456_left.bind (run row27686Orientation.signs 34 0x8174817387a1873184908193918391738173807387a19871973190314031918098109174819397838173807387a1987143719731918043a791748173807387a1a4717031) = box27686_2_gram457_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x8174817387a1873184908193918391738173807387a19871973190314031918098109174819397838173807387a1987143719731918043a791748173807387a1a4717031 box27686_2_gram457_run0_eq (box27686_2_gram457_run32_eq)

def box27686_2_gram457 : Tree 12 := .close 34 0x8174817387a1873184908193918391738173807387a19871973190314031918098109174819397838173807387a1987143719731918043a791748173807387a1a4717031
private theorem box27686_2_gram457_checked : box27686_2_gram457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram456_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram457_run (by decide +kernel)

private def box27686_2_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram456_right.bind (run row27686Orientation.signs 32 0x76327681321063a8a685867563756175a621862176212130321086a561a58173a6537653635287a185715371a27121306320321085738273527381732173607287a175a1a371537176517031))).map Grid.toRows)
private def box27686_2_gram458_run0 : Option (Grid 12) := box27686_2_gram458_run0Rows.map Grid.ofRows
private theorem box27686_2_gram458_run0_eq : (box27686_2_gram456_right.bind (run row27686Orientation.signs 32 0x76327681321063a8a685867563756175a621862176212130321086a561a58173a6537653635287a185715371a27121306320321085738273527381732173607287a175a1a371537176517031)) = box27686_2_gram458_run0 := by decide +kernel

private def box27686_2_gram458_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram458_run0.bind (run row27686Orientation.signs 6 0x76327681321063a8a6858675))).map Grid.toRows)
private def box27686_2_gram458_run32 : Option (Grid 12) := box27686_2_gram458_run32Rows.map Grid.ofRows
private theorem box27686_2_gram458_run32_eq : (box27686_2_gram458_run0.bind (run row27686Orientation.signs 6 0x76327681321063a8a6858675)) = box27686_2_gram458_run32 := by decide +kernel

private theorem box27686_2_gram458_run : box27686_2_gram456_right.bind (run row27686Orientation.signs 38 0x76327681321063a8a685867563756175a621862176212130321086a561a58173a6537653635287a185715371a27121306320321085738273527381732173607287a175a1a371537176517031) = box27686_2_gram458_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x76327681321063a8a685867563756175a621862176212130321086a561a58173a6537653635287a185715371a27121306320321085738273527381732173607287a175a1a371537176517031 box27686_2_gram458_run0_eq (box27686_2_gram458_run32_eq)

def box27686_2_gram458 : Tree 12 := .close 38 0x76327681321063a8a685867563756175a621862176212130321086a561a58173a6537653635287a185715371a27121306320321085738273527381732173607287a175a1a371537176517031
private theorem box27686_2_gram458_checked : box27686_2_gram458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram456_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram458_run (by decide +kernel)

def box27686_2_gram456 : Tree 12 := .split 9 0x978398303210807387a12130321021737031 1 7 (-26534565652720) box27686_2_gram457 box27686_2_gram458
private theorem box27686_2_gram456_checked : box27686_2_gram456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram454_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram456_run box27686_2_gram456_left_eq box27686_2_gram456_right_eq box27686_2_gram457_checked box27686_2_gram458_checked

def box27686_2_gram454 : Tree 12 := .split 1 0x75a1 3 7 (70909319857051) box27686_2_gram455 box27686_2_gram456
private theorem box27686_2_gram454_checked : box27686_2_gram454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram453_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram454_run box27686_2_gram454_left_eq box27686_2_gram454_right_eq box27686_2_gram455_checked box27686_2_gram456_checked

private def box27686_2_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram453_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_2_gram459_run0 : Option (Grid 12) := box27686_2_gram459_run0Rows.map Grid.ofRows
private theorem box27686_2_gram459_run0_eq : (box27686_2_gram453_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_2_gram459_run0 := by decide +kernel

private theorem box27686_2_gram459_run : box27686_2_gram453_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_2_gram459_run0 :=
  box27686_2_gram459_run0_eq

private def box27686_2_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram459_run0 0 0 3 7 (70909319857051) false).map Grid.toRows)
private def box27686_2_gram459_left : Option (Grid 12) := box27686_2_gram459_leftRows.map Grid.ofRows
private theorem box27686_2_gram459_left_eq : splitChild? row27686Orientation.signs box27686_2_gram459_run0 0 0 3 7 (70909319857051) false = box27686_2_gram459_left := by decide +kernel

private def box27686_2_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram459_run0 0 0 3 7 (70909319857051) true).map Grid.toRows)
private def box27686_2_gram459_right : Option (Grid 12) := box27686_2_gram459_rightRows.map Grid.ofRows
private theorem box27686_2_gram459_right_eq : splitChild? row27686Orientation.signs box27686_2_gram459_run0 0 0 3 7 (70909319857051) true = box27686_2_gram459_right := by decide +kernel

private def box27686_2_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram459_left.bind (run row27686Orientation.signs 32 0x716363826182637276818671826176212130321063a861872186a685617585738273817387a18671a6217621321061a5817387a1a6212130321061a5a2738173a6537653635287a121306320321052738173607287a1213032108173217387a1a37153717031))).map Grid.toRows)
private def box27686_2_gram460_run0 : Option (Grid 12) := box27686_2_gram460_run0Rows.map Grid.ofRows
private theorem box27686_2_gram460_run0_eq : (box27686_2_gram459_left.bind (run row27686Orientation.signs 32 0x716363826182637276818671826176212130321063a861872186a685617585738273817387a18671a6217621321061a5817387a1a6212130321061a5a2738173a6537653635287a121306320321052738173607287a1213032108173217387a1a37153717031)) = box27686_2_gram460_run0 := by decide +kernel

private def box27686_2_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram460_run0.bind (run row27686Orientation.signs 19 0x716363826182637276818671826176212130321063a861872186a685617585738273817387a1))).map Grid.toRows)
private def box27686_2_gram460_run32 : Option (Grid 12) := box27686_2_gram460_run32Rows.map Grid.ofRows
private theorem box27686_2_gram460_run32_eq : (box27686_2_gram460_run0.bind (run row27686Orientation.signs 19 0x716363826182637276818671826176212130321063a861872186a685617585738273817387a1)) = box27686_2_gram460_run32 := by decide +kernel

private theorem box27686_2_gram460_run : box27686_2_gram459_left.bind (run row27686Orientation.signs 51 0x716363826182637276818671826176212130321063a861872186a685617585738273817387a18671a6217621321061a5817387a1a6212130321061a5a2738173a6537653635287a121306320321052738173607287a1213032108173217387a1a37153717031) = box27686_2_gram460_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x716363826182637276818671826176212130321063a861872186a685617585738273817387a18671a6217621321061a5817387a1a6212130321061a5a2738173a6537653635287a121306320321052738173607287a1213032108173217387a1a37153717031 box27686_2_gram460_run0_eq (box27686_2_gram460_run32_eq)

def box27686_2_gram460 : Tree 12 := .close 51 0x716363826182637276818671826176212130321063a861872186a685617585738273817387a18671a6217621321061a5817387a1a6212130321061a5a2738173a6537653635287a121306320321052738173607287a1213032108173217387a1a37153717031
private theorem box27686_2_gram460_checked : box27686_2_gram460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram459_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram460_run (by decide +kernel)

private def box27686_2_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram459_right.bind (run row27686Orientation.signs 7 0x9230213032108173217387a18471))).map Grid.toRows)
private def box27686_2_gram461_run0 : Option (Grid 12) := box27686_2_gram461_run0Rows.map Grid.ofRows
private theorem box27686_2_gram461_run0_eq : (box27686_2_gram459_right.bind (run row27686Orientation.signs 7 0x9230213032108173217387a18471)) = box27686_2_gram461_run0 := by decide +kernel

private theorem box27686_2_gram461_run : box27686_2_gram459_right.bind (run row27686Orientation.signs 7 0x9230213032108173217387a18471) = box27686_2_gram461_run0 :=
  box27686_2_gram461_run0_eq

private def box27686_2_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram461_run0 0 0 1 7 (-26534565652720) false).map Grid.toRows)
private def box27686_2_gram461_left : Option (Grid 12) := box27686_2_gram461_leftRows.map Grid.ofRows
private theorem box27686_2_gram461_left_eq : splitChild? row27686Orientation.signs box27686_2_gram461_run0 0 0 1 7 (-26534565652720) false = box27686_2_gram461_left := by decide +kernel

private def box27686_2_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram461_run0 0 0 1 7 (-26534565652720) true).map Grid.toRows)
private def box27686_2_gram461_right : Option (Grid 12) := box27686_2_gram461_rightRows.map Grid.ofRows
private theorem box27686_2_gram461_right_eq : splitChild? row27686Orientation.signs box27686_2_gram461_run0 0 0 1 7 (-26534565652720) true = box27686_2_gram461_right := by decide +kernel

private def box27686_2_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram461_left.bind (run row27686Orientation.signs 32 0x52b6b597b297978387a1b78195718741973192a084909840b198b197b184a974917481939783b1839173807387a1b7818471903184909840b398b794b1849174b193819397839173807387a18471973190319840917481939783917387a184a198409174819397839173403184a0984091748493a9839783847352738073a07287a1537143714031984084a743a7a2738173a073807387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_2_gram462_run0 : Option (Grid 12) := box27686_2_gram462_run0Rows.map Grid.ofRows
private theorem box27686_2_gram462_run0_eq : (box27686_2_gram461_left.bind (run row27686Orientation.signs 32 0x52b6b597b297978387a1b78195718741973192a084909840b198b197b184a974917481939783b1839173807387a1b7818471903184909840b398b794b1849174b193819397839173807387a18471973190319840917481939783917387a184a198409174819397839173403184a0984091748493a9839783847352738073a07287a1537143714031984084a743a7a2738173a073807387a175a1a471a37143717031)) = box27686_2_gram462_run0 := by decide +kernel

private def box27686_2_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram462_run0.bind (run row27686Orientation.signs 32 0x52b6b597b297978387a1b78195718741973192a084909840b198b197b184a974917481939783b1839173807387a1b7818471903184909840b398b794b1849174b193819397839173807387a18471973190319840917481939783917387a184a19840))).map Grid.toRows)
private def box27686_2_gram462_run32 : Option (Grid 12) := box27686_2_gram462_run32Rows.map Grid.ofRows
private theorem box27686_2_gram462_run32_eq : (box27686_2_gram462_run0.bind (run row27686Orientation.signs 32 0x52b6b597b297978387a1b78195718741973192a084909840b198b197b184a974917481939783b1839173807387a1b7818471903184909840b398b794b1849174b193819397839173807387a18471973190319840917481939783917387a184a19840)) = box27686_2_gram462_run32 := by decide +kernel

private def box27686_2_gram462_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram462_run32.bind (run row27686Orientation.signs 17 0x52b6b597b297978387a1b78195718741973192a084909840b198b197b184a9749174))).map Grid.toRows)
private def box27686_2_gram462_run64 : Option (Grid 12) := box27686_2_gram462_run64Rows.map Grid.ofRows
private theorem box27686_2_gram462_run64_eq : (box27686_2_gram462_run32.bind (run row27686Orientation.signs 17 0x52b6b597b297978387a1b78195718741973192a084909840b198b197b184a9749174)) = box27686_2_gram462_run64 := by decide +kernel

private theorem box27686_2_gram462_run : box27686_2_gram461_left.bind (run row27686Orientation.signs 81 0x52b6b597b297978387a1b78195718741973192a084909840b198b197b184a974917481939783b1839173807387a1b7818471903184909840b398b794b1849174b193819397839173807387a18471973190319840917481939783917387a184a198409174819397839173403184a0984091748493a9839783847352738073a07287a1537143714031984084a743a7a2738173a073807387a175a1a471a37143717031) = box27686_2_gram462_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x52b6b597b297978387a1b78195718741973192a084909840b198b197b184a974917481939783b1839173807387a1b7818471903184909840b398b794b1849174b193819397839173807387a18471973190319840917481939783917387a184a198409174819397839173403184a0984091748493a9839783847352738073a07287a1537143714031984084a743a7a2738173a073807387a175a1a471a37143717031 box27686_2_gram462_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x52b6b597b297978387a1b78195718741973192a084909840b198b197b184a974917481939783b1839173807387a1b7818471903184909840b398b794b1849174b193819397839173807387a18471973190319840917481939783917387a184a19840 box27686_2_gram462_run32_eq (box27686_2_gram462_run64_eq))

def box27686_2_gram462 : Tree 12 := .close 81 0x52b6b597b297978387a1b78195718741973192a084909840b198b197b184a974917481939783b1839173807387a1b7818471903184909840b398b794b1849174b193819397839173807387a18471973190319840917481939783917387a184a198409174819397839173403184a0984091748493a9839783847352738073a07287a1537143714031984084a743a7a2738173a073807387a175a1a471a37143717031
private theorem box27686_2_gram462_checked : box27686_2_gram462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram461_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram462_run (by decide +kernel)

private def box27686_2_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram461_right.bind (run row27686Orientation.signs 32 0x763276816371321063a82186a685617585738273817387a1a671867176212130321061a58173a6537653635287a1213063203210527381732173607287a175a1a37153717031))).map Grid.toRows)
private def box27686_2_gram463_run0 : Option (Grid 12) := box27686_2_gram463_run0Rows.map Grid.ofRows
private theorem box27686_2_gram463_run0_eq : (box27686_2_gram461_right.bind (run row27686Orientation.signs 32 0x763276816371321063a82186a685617585738273817387a1a671867176212130321061a58173a6537653635287a1213063203210527381732173607287a175a1a37153717031)) = box27686_2_gram463_run0 := by decide +kernel

private def box27686_2_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram463_run0.bind (run row27686Orientation.signs 3 0x763276816371))).map Grid.toRows)
private def box27686_2_gram463_run32 : Option (Grid 12) := box27686_2_gram463_run32Rows.map Grid.ofRows
private theorem box27686_2_gram463_run32_eq : (box27686_2_gram463_run0.bind (run row27686Orientation.signs 3 0x763276816371)) = box27686_2_gram463_run32 := by decide +kernel

private theorem box27686_2_gram463_run : box27686_2_gram461_right.bind (run row27686Orientation.signs 35 0x763276816371321063a82186a685617585738273817387a1a671867176212130321061a58173a6537653635287a1213063203210527381732173607287a175a1a37153717031) = box27686_2_gram463_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x763276816371321063a82186a685617585738273817387a1a671867176212130321061a58173a6537653635287a1213063203210527381732173607287a175a1a37153717031 box27686_2_gram463_run0_eq (box27686_2_gram463_run32_eq)

def box27686_2_gram463 : Tree 12 := .close 35 0x763276816371321063a82186a685617585738273817387a1a671867176212130321061a58173a6537653635287a1213063203210527381732173607287a175a1a37153717031
private theorem box27686_2_gram463_checked : box27686_2_gram463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram461_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram463_run (by decide +kernel)

def box27686_2_gram461 : Tree 12 := .split 7 0x9230213032108173217387a18471 1 7 (-26534565652720) box27686_2_gram462 box27686_2_gram463
private theorem box27686_2_gram461_checked : box27686_2_gram461.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram459_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram461_run box27686_2_gram461_left_eq box27686_2_gram461_right_eq box27686_2_gram462_checked box27686_2_gram463_checked

def box27686_2_gram459 : Tree 12 := .split 1 0x75a1 3 7 (70909319857051) box27686_2_gram460 box27686_2_gram461
private theorem box27686_2_gram459_checked : box27686_2_gram459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram453_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram459_run box27686_2_gram459_left_eq box27686_2_gram459_right_eq box27686_2_gram460_checked box27686_2_gram461_checked

def box27686_2_gram453 : Tree 12 := .split 9 0x2130321021303210217332102173a273a371 1 10 (85803722768117) box27686_2_gram454 box27686_2_gram459
private theorem box27686_2_gram453_checked : box27686_2_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram447_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram453_run box27686_2_gram453_left_eq box27686_2_gram453_right_eq box27686_2_gram454_checked box27686_2_gram459_checked

def box27686_2_gram447 : Tree 12 := .split 0 0x0 1 7 (-38388397075799) box27686_2_gram448 box27686_2_gram453
theorem box27686_2_gram447_checked : box27686_2_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram446_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram447_run box27686_2_gram447_left_eq box27686_2_gram447_right_eq box27686_2_gram448_checked box27686_2_gram453_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
