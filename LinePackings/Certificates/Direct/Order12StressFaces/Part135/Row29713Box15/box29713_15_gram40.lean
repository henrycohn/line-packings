module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15.Bounds

/-! # Gram checks for row 29713 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29713_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1))).map Grid.toRows)
private def box29713_15_gram40_run0 : Option (Grid 12) := box29713_15_gram40_run0Rows.map Grid.ofRows
private theorem box29713_15_gram40_run0_eq : (box29713_15_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1)) = box29713_15_gram40_run0 := by decide +kernel

private theorem box29713_15_gram40_run : box29713_15_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1) = box29713_15_gram40_run0 :=
  box29713_15_gram40_run0_eq

private def box29713_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram40_run0 0 0 5 10 (-71079014408971) false).map Grid.toRows)
private def box29713_15_gram40_left : Option (Grid 12) := box29713_15_gram40_leftRows.map Grid.ofRows
private theorem box29713_15_gram40_left_eq : splitChild? row29713Orientation.signs box29713_15_gram40_run0 0 0 5 10 (-71079014408971) false = box29713_15_gram40_left := by decide +kernel

private def box29713_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram40_run0 0 0 5 10 (-71079014408971) true).map Grid.toRows)
private def box29713_15_gram40_right : Option (Grid 12) := box29713_15_gram40_rightRows.map Grid.ofRows
private theorem box29713_15_gram40_right_eq : splitChild? row29713Orientation.signs box29713_15_gram40_run0 0 0 5 10 (-71079014408971) true = box29713_15_gram40_right := by decide +kernel

private def box29713_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram40_left.bind (run row29713Orientation.signs 4 0x50a771a591a3a153))).map Grid.toRows)
private def box29713_15_gram41_run0 : Option (Grid 12) := box29713_15_gram41_run0Rows.map Grid.ofRows
private theorem box29713_15_gram41_run0_eq : (box29713_15_gram40_left.bind (run row29713Orientation.signs 4 0x50a771a591a3a153)) = box29713_15_gram41_run0 := by decide +kernel

private theorem box29713_15_gram41_run : box29713_15_gram40_left.bind (run row29713Orientation.signs 4 0x50a771a591a3a153) = box29713_15_gram41_run0 :=
  box29713_15_gram41_run0_eq

private def box29713_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram41_run0 0 0 1 10 (142667794755569) false).map Grid.toRows)
private def box29713_15_gram41_left : Option (Grid 12) := box29713_15_gram41_leftRows.map Grid.ofRows
private theorem box29713_15_gram41_left_eq : splitChild? row29713Orientation.signs box29713_15_gram41_run0 0 0 1 10 (142667794755569) false = box29713_15_gram41_left := by decide +kernel

private def box29713_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram41_run0 0 0 1 10 (142667794755569) true).map Grid.toRows)
private def box29713_15_gram41_right : Option (Grid 12) := box29713_15_gram41_rightRows.map Grid.ofRows
private theorem box29713_15_gram41_right_eq : splitChild? row29713Orientation.signs box29713_15_gram41_run0 0 0 1 10 (142667794755569) true = box29713_15_gram41_right := by decide +kernel

private def box29713_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram41_left.bind (run row29713Orientation.signs 5 0x4051b6a550a1a541a031))).map Grid.toRows)
private def box29713_15_gram42_run0 : Option (Grid 12) := box29713_15_gram42_run0Rows.map Grid.ofRows
private theorem box29713_15_gram42_run0_eq : (box29713_15_gram41_left.bind (run row29713Orientation.signs 5 0x4051b6a550a1a541a031)) = box29713_15_gram42_run0 := by decide +kernel

private theorem box29713_15_gram42_run : box29713_15_gram41_left.bind (run row29713Orientation.signs 5 0x4051b6a550a1a541a031) = box29713_15_gram42_run0 :=
  box29713_15_gram42_run0_eq

private def box29713_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram42_run0 0 0 1 10 (129287018635935) false).map Grid.toRows)
private def box29713_15_gram42_left : Option (Grid 12) := box29713_15_gram42_leftRows.map Grid.ofRows
private theorem box29713_15_gram42_left_eq : splitChild? row29713Orientation.signs box29713_15_gram42_run0 0 0 1 10 (129287018635935) false = box29713_15_gram42_left := by decide +kernel

private def box29713_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram42_run0 0 0 1 10 (129287018635935) true).map Grid.toRows)
private def box29713_15_gram42_right : Option (Grid 12) := box29713_15_gram42_rightRows.map Grid.ofRows
private theorem box29713_15_gram42_right_eq : splitChild? row29713Orientation.signs box29713_15_gram42_run0 0 0 1 10 (129287018635935) true = box29713_15_gram42_right := by decide +kernel

private def box29713_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram42_left.bind (run row29713Orientation.signs 32 0x8174867287a1817487a1817487a176a5a874a864706287a143a1a54171a0a47064b576a58174706296b187a1b461405176a075a071a060bab4a561a5b0a5b065a874604343a1b0a150a1a451a541a031))).map Grid.toRows)
private def box29713_15_gram43_run0 : Option (Grid 12) := box29713_15_gram43_run0Rows.map Grid.ofRows
private theorem box29713_15_gram43_run0_eq : (box29713_15_gram42_left.bind (run row29713Orientation.signs 32 0x8174867287a1817487a1817487a176a5a874a864706287a143a1a54171a0a47064b576a58174706296b187a1b461405176a075a071a060bab4a561a5b0a5b065a874604343a1b0a150a1a451a541a031)) = box29713_15_gram43_run0 := by decide +kernel

private def box29713_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram43_run0.bind (run row29713Orientation.signs 8 0x8174867287a1817487a1817487a176a5))).map Grid.toRows)
private def box29713_15_gram43_run32 : Option (Grid 12) := box29713_15_gram43_run32Rows.map Grid.ofRows
private theorem box29713_15_gram43_run32_eq : (box29713_15_gram43_run0.bind (run row29713Orientation.signs 8 0x8174867287a1817487a1817487a176a5)) = box29713_15_gram43_run32 := by decide +kernel

private theorem box29713_15_gram43_run : box29713_15_gram42_left.bind (run row29713Orientation.signs 40 0x8174867287a1817487a1817487a176a5a874a864706287a143a1a54171a0a47064b576a58174706296b187a1b461405176a075a071a060bab4a561a5b0a5b065a874604343a1b0a150a1a451a541a031) = box29713_15_gram43_run32 :=
  run_from_eq row29713Orientation.signs 32 8 0x8174867287a1817487a1817487a176a5a874a864706287a143a1a54171a0a47064b576a58174706296b187a1b461405176a075a071a060bab4a561a5b0a5b065a874604343a1b0a150a1a451a541a031 box29713_15_gram43_run0_eq (box29713_15_gram43_run32_eq)

private def box29713_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram43_run32 0 0 5 10 (-80447338434251) false).map Grid.toRows)
private def box29713_15_gram43_left : Option (Grid 12) := box29713_15_gram43_leftRows.map Grid.ofRows
private theorem box29713_15_gram43_left_eq : splitChild? row29713Orientation.signs box29713_15_gram43_run32 0 0 5 10 (-80447338434251) false = box29713_15_gram43_left := by decide +kernel

private def box29713_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram43_run32 0 0 5 10 (-80447338434251) true).map Grid.toRows)
private def box29713_15_gram43_right : Option (Grid 12) := box29713_15_gram43_rightRows.map Grid.ofRows
private theorem box29713_15_gram43_right_eq : splitChild? row29713Orientation.signs box29713_15_gram43_run32 0 0 5 10 (-80447338434251) true = box29713_15_gram43_right := by decide +kernel

private def box29713_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram43_left.bind (run row29713Orientation.signs 32 0xb396b6a5b3a563a453a496849463867296b143a19681a451a54187218621b1a0a470531063ba21a750a764b5b6a576a5b4a5b3a571a561a5b0a5a275b075b36576a475a453a461a450a4a15443a150a140a1a451))).map Grid.toRows)
private def box29713_15_gram44_run0 : Option (Grid 12) := box29713_15_gram44_run0Rows.map Grid.ofRows
private theorem box29713_15_gram44_run0_eq : (box29713_15_gram43_left.bind (run row29713Orientation.signs 32 0xb396b6a5b3a563a453a496849463867296b143a19681a451a54187218621b1a0a470531063ba21a750a764b5b6a576a5b4a5b3a571a561a5b0a5a275b075b36576a475a453a461a450a4a15443a150a140a1a451)) = box29713_15_gram44_run0 := by decide +kernel

private def box29713_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram44_run0.bind (run row29713Orientation.signs 10 0xb396b6a5b3a563a453a496849463867296b143a1))).map Grid.toRows)
private def box29713_15_gram44_run32 : Option (Grid 12) := box29713_15_gram44_run32Rows.map Grid.ofRows
private theorem box29713_15_gram44_run32_eq : (box29713_15_gram44_run0.bind (run row29713Orientation.signs 10 0xb396b6a5b3a563a453a496849463867296b143a1)) = box29713_15_gram44_run32 := by decide +kernel

private theorem box29713_15_gram44_run : box29713_15_gram43_left.bind (run row29713Orientation.signs 42 0xb396b6a5b3a563a453a496849463867296b143a19681a451a54187218621b1a0a470531063ba21a750a764b5b6a576a5b4a5b3a571a561a5b0a5a275b075b36576a475a453a461a450a4a15443a150a140a1a451) = box29713_15_gram44_run32 :=
  run_from_eq row29713Orientation.signs 32 10 0xb396b6a5b3a563a453a496849463867296b143a19681a451a54187218621b1a0a470531063ba21a750a764b5b6a576a5b4a5b3a571a561a5b0a5a275b075b36576a475a453a461a450a4a15443a150a140a1a451 box29713_15_gram44_run0_eq (box29713_15_gram44_run32_eq)

def box29713_15_gram44 : Tree 12 := .close 42 0xb396b6a5b3a563a453a496849463867296b143a19681a451a54187218621b1a0a470531063ba21a750a764b5b6a576a5b4a5b3a571a561a5b0a5a275b075b36576a475a453a461a450a4a15443a150a140a1a451
private theorem box29713_15_gram44_checked : box29713_15_gram44.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box29713_15_gram44_run (by decide +kernel)

private def box29713_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram43_right.bind (run row29713Orientation.signs 32 0x918696b586b56195815495a391a3a953854396b1b891534183b9a9b695b685a6438664b5b3a5b185836461838543a8b196b186b1b89196815381b861b461a83163ba83b995b861a8b39885a6438664b581748364b1548543a8b187a1b891b861b461a83183b964b581748364b154867287a1b861b461a83171b063ba83b964b5b3a58174b364b1548672706287a1b8618561b46171b060ba64b5b7a5b6a576a5b4a561a5b0a5))).map Grid.toRows)
private def box29713_15_gram45_run0 : Option (Grid 12) := box29713_15_gram45_run0Rows.map Grid.ofRows
private theorem box29713_15_gram45_run0_eq : (box29713_15_gram43_right.bind (run row29713Orientation.signs 32 0x918696b586b56195815495a391a3a953854396b1b891534183b9a9b695b685a6438664b5b3a5b185836461838543a8b196b186b1b89196815381b861b461a83163ba83b995b861a8b39885a6438664b581748364b1548543a8b187a1b891b861b461a83183b964b581748364b154867287a1b861b461a83171b063ba83b964b5b3a58174b364b1548672706287a1b8618561b46171b060ba64b5b7a5b6a576a5b4a561a5b0a5)) = box29713_15_gram45_run0 := by decide +kernel

private def box29713_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram45_run0.bind (run row29713Orientation.signs 32 0x918696b586b56195815495a391a3a953854396b1b891534183b9a9b695b685a6438664b5b3a5b185836461838543a8b196b186b1b89196815381b861b461a83163ba83b995b861a8b39885a6438664b581748364b1548543a8b187a1b891b861b461a83183b9))).map Grid.toRows)
private def box29713_15_gram45_run32 : Option (Grid 12) := box29713_15_gram45_run32Rows.map Grid.ofRows
private theorem box29713_15_gram45_run32_eq : (box29713_15_gram45_run0.bind (run row29713Orientation.signs 32 0x918696b586b56195815495a391a3a953854396b1b891534183b9a9b695b685a6438664b5b3a5b185836461838543a8b196b186b1b89196815381b861b461a83163ba83b995b861a8b39885a6438664b581748364b1548543a8b187a1b891b861b461a83183b9)) = box29713_15_gram45_run32 := by decide +kernel

private def box29713_15_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram45_run32.bind (run row29713Orientation.signs 19 0x918696b586b56195815495a391a3a953854396b1b891534183b9a9b695b685a6438664b5b3a5))).map Grid.toRows)
private def box29713_15_gram45_run64 : Option (Grid 12) := box29713_15_gram45_run64Rows.map Grid.ofRows
private theorem box29713_15_gram45_run64_eq : (box29713_15_gram45_run32.bind (run row29713Orientation.signs 19 0x918696b586b56195815495a391a3a953854396b1b891534183b9a9b695b685a6438664b5b3a5)) = box29713_15_gram45_run64 := by decide +kernel

private theorem box29713_15_gram45_run : box29713_15_gram43_right.bind (run row29713Orientation.signs 83 0x918696b586b56195815495a391a3a953854396b1b891534183b9a9b695b685a6438664b5b3a5b185836461838543a8b196b186b1b89196815381b861b461a83163ba83b995b861a8b39885a6438664b581748364b1548543a8b187a1b891b861b461a83183b964b581748364b154867287a1b861b461a83171b063ba83b964b5b3a58174b364b1548672706287a1b8618561b46171b060ba64b5b7a5b6a576a5b4a561a5b0a5) = box29713_15_gram45_run64 :=
  run_from_eq row29713Orientation.signs 32 51 0x918696b586b56195815495a391a3a953854396b1b891534183b9a9b695b685a6438664b5b3a5b185836461838543a8b196b186b1b89196815381b861b461a83163ba83b995b861a8b39885a6438664b581748364b1548543a8b187a1b891b861b461a83183b964b581748364b154867287a1b861b461a83171b063ba83b964b5b3a58174b364b1548672706287a1b8618561b46171b060ba64b5b7a5b6a576a5b4a561a5b0a5 box29713_15_gram45_run0_eq (run_from_eq row29713Orientation.signs 32 19 0x918696b586b56195815495a391a3a953854396b1b891534183b9a9b695b685a6438664b5b3a5b185836461838543a8b196b186b1b89196815381b861b461a83163ba83b995b861a8b39885a6438664b581748364b1548543a8b187a1b891b861b461a83183b9 box29713_15_gram45_run32_eq (box29713_15_gram45_run64_eq))

def box29713_15_gram45 : Tree 12 := .close 83 0x918696b586b56195815495a391a3a953854396b1b891534183b9a9b695b685a6438664b5b3a5b185836461838543a8b196b186b1b89196815381b861b461a83163ba83b995b861a8b39885a6438664b581748364b1548543a8b187a1b891b861b461a83183b964b581748364b154867287a1b861b461a83171b063ba83b964b5b3a58174b364b1548672706287a1b8618561b46171b060ba64b5b7a5b6a576a5b4a561a5b0a5
private theorem box29713_15_gram45_checked : box29713_15_gram45.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box29713_15_gram45_run (by decide +kernel)

def box29713_15_gram43 : Tree 12 := .split 40 0x8174867287a1817487a1817487a176a5a874a864706287a143a1a54171a0a47064b576a58174706296b187a1b461405176a075a071a060bab4a561a5b0a5b065a874604343a1b0a150a1a451a541a031 5 10 (-80447338434251) box29713_15_gram44 box29713_15_gram45
private theorem box29713_15_gram43_checked : box29713_15_gram43.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box29713_15_gram43_run box29713_15_gram43_left_eq box29713_15_gram43_right_eq box29713_15_gram44_checked box29713_15_gram45_checked

private def box29713_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram42_right.bind (run row29713Orientation.signs 1 0xa051))).map Grid.toRows)
private def box29713_15_gram46_run0 : Option (Grid 12) := box29713_15_gram46_run0Rows.map Grid.ofRows
private theorem box29713_15_gram46_run0_eq : (box29713_15_gram42_right.bind (run row29713Orientation.signs 1 0xa051)) = box29713_15_gram46_run0 := by decide +kernel

private theorem box29713_15_gram46_run : box29713_15_gram42_right.bind (run row29713Orientation.signs 1 0xa051) = box29713_15_gram46_run0 :=
  box29713_15_gram46_run0_eq

def box29713_15_gram46 : Tree 12 := .close 1 0xa051
private theorem box29713_15_gram46_checked : box29713_15_gram46.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box29713_15_gram46_run (by decide +kernel)

def box29713_15_gram42 : Tree 12 := .split 5 0x4051b6a550a1a541a031 1 10 (129287018635935) box29713_15_gram43 box29713_15_gram46
private theorem box29713_15_gram42_checked : box29713_15_gram42.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box29713_15_gram42_run box29713_15_gram42_left_eq box29713_15_gram42_right_eq box29713_15_gram43_checked box29713_15_gram46_checked

private def box29713_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram41_right.bind (run row29713Orientation.signs 1 0xa051))).map Grid.toRows)
private def box29713_15_gram47_run0 : Option (Grid 12) := box29713_15_gram47_run0Rows.map Grid.ofRows
private theorem box29713_15_gram47_run0_eq : (box29713_15_gram41_right.bind (run row29713Orientation.signs 1 0xa051)) = box29713_15_gram47_run0 := by decide +kernel

private theorem box29713_15_gram47_run : box29713_15_gram41_right.bind (run row29713Orientation.signs 1 0xa051) = box29713_15_gram47_run0 :=
  box29713_15_gram47_run0_eq

def box29713_15_gram47 : Tree 12 := .close 1 0xa051
private theorem box29713_15_gram47_checked : box29713_15_gram47.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box29713_15_gram47_run (by decide +kernel)

def box29713_15_gram41 : Tree 12 := .split 4 0x50a771a591a3a153 1 10 (142667794755569) box29713_15_gram42 box29713_15_gram47
private theorem box29713_15_gram41_checked : box29713_15_gram41.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box29713_15_gram41_run box29713_15_gram41_left_eq box29713_15_gram41_right_eq box29713_15_gram42_checked box29713_15_gram47_checked

private def box29713_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram40_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5))).map Grid.toRows)
private def box29713_15_gram48_run0 : Option (Grid 12) := box29713_15_gram48_run0Rows.map Grid.ofRows
private theorem box29713_15_gram48_run0_eq : (box29713_15_gram40_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5)) = box29713_15_gram48_run0 := by decide +kernel

private theorem box29713_15_gram48_run : box29713_15_gram40_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5) = box29713_15_gram48_run0 :=
  box29713_15_gram48_run0_eq

def box29713_15_gram48 : Tree 12 := .close 2 0xb5a6b6a5
private theorem box29713_15_gram48_checked : box29713_15_gram48.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box29713_15_gram48_run (by decide +kernel)

def box29713_15_gram40 : Tree 12 := .split 1 0xa9b1 5 10 (-71079014408971) box29713_15_gram41 box29713_15_gram48
theorem box29713_15_gram40_checked : box29713_15_gram40.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_15_gram40_run box29713_15_gram40_left_eq box29713_15_gram40_right_eq box29713_15_gram41_checked box29713_15_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
