module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box14.Bounds

/-! # Gram checks for row 29713 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29713_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1))).map Grid.toRows)
private def box29713_14_gram38_run0 : Option (Grid 12) := box29713_14_gram38_run0Rows.map Grid.ofRows
private theorem box29713_14_gram38_run0_eq : (box29713_14_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1)) = box29713_14_gram38_run0 := by decide +kernel

private theorem box29713_14_gram38_run : box29713_14_gram0_right.bind (run row29713Orientation.signs 1 0xa9b1) = box29713_14_gram38_run0 :=
  box29713_14_gram38_run0_eq

private def box29713_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram38_run0 0 0 5 10 (-71435377121449) false).map Grid.toRows)
private def box29713_14_gram38_left : Option (Grid 12) := box29713_14_gram38_leftRows.map Grid.ofRows
private theorem box29713_14_gram38_left_eq : splitChild? row29713Orientation.signs box29713_14_gram38_run0 0 0 5 10 (-71435377121449) false = box29713_14_gram38_left := by decide +kernel

private def box29713_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram38_run0 0 0 5 10 (-71435377121449) true).map Grid.toRows)
private def box29713_14_gram38_right : Option (Grid 12) := box29713_14_gram38_rightRows.map Grid.ofRows
private theorem box29713_14_gram38_right_eq : splitChild? row29713Orientation.signs box29713_14_gram38_run0 0 0 5 10 (-71435377121449) true = box29713_14_gram38_right := by decide +kernel

private def box29713_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram38_left.bind (run row29713Orientation.signs 3 0x71a591a3a153))).map Grid.toRows)
private def box29713_14_gram39_run0 : Option (Grid 12) := box29713_14_gram39_run0Rows.map Grid.ofRows
private theorem box29713_14_gram39_run0_eq : (box29713_14_gram38_left.bind (run row29713Orientation.signs 3 0x71a591a3a153)) = box29713_14_gram39_run0 := by decide +kernel

private theorem box29713_14_gram39_run : box29713_14_gram38_left.bind (run row29713Orientation.signs 3 0x71a591a3a153) = box29713_14_gram39_run0 :=
  box29713_14_gram39_run0_eq

private def box29713_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram39_run0 0 0 1 10 (142649349091153) false).map Grid.toRows)
private def box29713_14_gram39_left : Option (Grid 12) := box29713_14_gram39_leftRows.map Grid.ofRows
private theorem box29713_14_gram39_left_eq : splitChild? row29713Orientation.signs box29713_14_gram39_run0 0 0 1 10 (142649349091153) false = box29713_14_gram39_left := by decide +kernel

private def box29713_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram39_run0 0 0 1 10 (142649349091153) true).map Grid.toRows)
private def box29713_14_gram39_right : Option (Grid 12) := box29713_14_gram39_rightRows.map Grid.ofRows
private theorem box29713_14_gram39_right_eq : splitChild? row29713Orientation.signs box29713_14_gram39_run0 0 0 1 10 (142649349091153) true = box29713_14_gram39_right := by decide +kernel

private theorem box29713_14_gram40_run : box29713_14_gram39_left.bind (run row29713Orientation.signs 0 0x0) = box29713_14_gram39_left :=
  run_from_zero row29713Orientation.signs 0 box29713_14_gram39_left

private def box29713_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram39_left 0 0 1 10 (129254881654845) false).map Grid.toRows)
private def box29713_14_gram40_left : Option (Grid 12) := box29713_14_gram40_leftRows.map Grid.ofRows
private theorem box29713_14_gram40_left_eq : splitChild? row29713Orientation.signs box29713_14_gram39_left 0 0 1 10 (129254881654845) false = box29713_14_gram40_left := by decide +kernel

private def box29713_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram39_left 0 0 1 10 (129254881654845) true).map Grid.toRows)
private def box29713_14_gram40_right : Option (Grid 12) := box29713_14_gram40_rightRows.map Grid.ofRows
private theorem box29713_14_gram40_right_eq : splitChild? row29713Orientation.signs box29713_14_gram39_left 0 0 1 10 (129254881654845) true = box29713_14_gram40_right := by decide +kernel

private def box29713_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram40_left.bind (run row29713Orientation.signs 32 0x87a1b891817487a18174a86487a164b5a874817496b187a1b46176a0b4a5a8748174a864604387a143a140a1a541a47064b5a87487a1b461405175a071a0b6a5b4a561a5a87450a1a451a541a031))).map Grid.toRows)
private def box29713_14_gram41_run0 : Option (Grid 12) := box29713_14_gram41_run0Rows.map Grid.ofRows
private theorem box29713_14_gram41_run0_eq : (box29713_14_gram40_left.bind (run row29713Orientation.signs 32 0x87a1b891817487a18174a86487a164b5a874817496b187a1b46176a0b4a5a8748174a864604387a143a140a1a541a47064b5a87487a1b461405175a071a0b6a5b4a561a5a87450a1a451a541a031)) = box29713_14_gram41_run0 := by decide +kernel

private def box29713_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram41_run0.bind (run row29713Orientation.signs 7 0x87a1b891817487a18174a86487a1))).map Grid.toRows)
private def box29713_14_gram41_run32 : Option (Grid 12) := box29713_14_gram41_run32Rows.map Grid.ofRows
private theorem box29713_14_gram41_run32_eq : (box29713_14_gram41_run0.bind (run row29713Orientation.signs 7 0x87a1b891817487a18174a86487a1)) = box29713_14_gram41_run32 := by decide +kernel

private theorem box29713_14_gram41_run : box29713_14_gram40_left.bind (run row29713Orientation.signs 39 0x87a1b891817487a18174a86487a164b5a874817496b187a1b46176a0b4a5a8748174a864604387a143a140a1a541a47064b5a87487a1b461405175a071a0b6a5b4a561a5a87450a1a451a541a031) = box29713_14_gram41_run32 :=
  run_from_eq row29713Orientation.signs 32 7 0x87a1b891817487a18174a86487a164b5a874817496b187a1b46176a0b4a5a8748174a864604387a143a140a1a541a47064b5a87487a1b461405175a071a0b6a5b4a561a5a87450a1a451a541a031 box29713_14_gram41_run0_eq (box29713_14_gram41_run32_eq)

private def box29713_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram41_run32 0 0 5 10 (-81404677584366) false).map Grid.toRows)
private def box29713_14_gram41_left : Option (Grid 12) := box29713_14_gram41_leftRows.map Grid.ofRows
private theorem box29713_14_gram41_left_eq : splitChild? row29713Orientation.signs box29713_14_gram41_run32 0 0 5 10 (-81404677584366) false = box29713_14_gram41_left := by decide +kernel

private def box29713_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_14_gram41_run32 0 0 5 10 (-81404677584366) true).map Grid.toRows)
private def box29713_14_gram41_right : Option (Grid 12) := box29713_14_gram41_rightRows.map Grid.ofRows
private theorem box29713_14_gram41_right_eq : splitChild? row29713Orientation.signs box29713_14_gram41_run32 0 0 5 10 (-81404677584366) true = box29713_14_gram41_right := by decide +kernel

private def box29713_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram41_left.bind (run row29713Orientation.signs 32 0xb196b186b6a561a561a4968481749463867296b143a19681a451a5418721a47063ba64b5b6a576a5b4a5b3a571a561a5b36576a475a453a4a15443a140a1a451))).map Grid.toRows)
private def box29713_14_gram42_run0 : Option (Grid 12) := box29713_14_gram42_run0Rows.map Grid.ofRows
private theorem box29713_14_gram42_run0_eq : (box29713_14_gram41_left.bind (run row29713Orientation.signs 32 0xb196b186b6a561a561a4968481749463867296b143a19681a451a5418721a47063ba64b5b6a576a5b4a5b3a571a561a5b36576a475a453a4a15443a140a1a451)) = box29713_14_gram42_run0 := by decide +kernel

private theorem box29713_14_gram42_run : box29713_14_gram41_left.bind (run row29713Orientation.signs 32 0xb196b186b6a561a561a4968481749463867296b143a19681a451a5418721a47063ba64b5b6a576a5b4a5b3a571a561a5b36576a475a453a4a15443a140a1a451) = box29713_14_gram42_run0 :=
  box29713_14_gram42_run0_eq

def box29713_14_gram42 : Tree 12 := .close 32 0xb196b186b6a561a561a4968481749463867296b143a19681a451a5418721a47063ba64b5b6a576a5b4a5b3a571a561a5b36576a475a453a4a15443a140a1a451
private theorem box29713_14_gram42_checked : box29713_14_gram42.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box29713_14_gram42_run (by decide +kernel)

private def box29713_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram41_right.bind (run row29713Orientation.signs 32 0x643163ba61b991b8b398b198438686b564b5b3a5b485b18583648154854396b143a1b891b861b4615341a43163ba83b9b39885a64386b3a5b185a865836461838543b89196815381b861a83163ba83b9b39885a6438664b581748364b154854387a1b891b861b461a83183b985a6438664b581748364b154867287a1b861b461a83163ba83b964b5b3a5b364b1548672b861b46164b5b6a576a5b4a561a5))).map Grid.toRows)
private def box29713_14_gram43_run0 : Option (Grid 12) := box29713_14_gram43_run0Rows.map Grid.ofRows
private theorem box29713_14_gram43_run0_eq : (box29713_14_gram41_right.bind (run row29713Orientation.signs 32 0x643163ba61b991b8b398b198438686b564b5b3a5b485b18583648154854396b143a1b891b861b4615341a43163ba83b9b39885a64386b3a5b185a865836461838543b89196815381b861a83163ba83b9b39885a6438664b581748364b154854387a1b891b861b461a83183b985a6438664b581748364b154867287a1b861b461a83163ba83b964b5b3a5b364b1548672b861b46164b5b6a576a5b4a561a5)) = box29713_14_gram43_run0 := by decide +kernel

private def box29713_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram43_run0.bind (run row29713Orientation.signs 32 0x643163ba61b991b8b398b198438686b564b5b3a5b485b18583648154854396b143a1b891b861b4615341a43163ba83b9b39885a64386b3a5b185a865836461838543b89196815381b861a83163ba83b9b39885a6438664b581748364b154))).map Grid.toRows)
private def box29713_14_gram43_run32 : Option (Grid 12) := box29713_14_gram43_run32Rows.map Grid.ofRows
private theorem box29713_14_gram43_run32_eq : (box29713_14_gram43_run0.bind (run row29713Orientation.signs 32 0x643163ba61b991b8b398b198438686b564b5b3a5b485b18583648154854396b143a1b891b861b4615341a43163ba83b9b39885a64386b3a5b185a865836461838543b89196815381b861a83163ba83b9b39885a6438664b581748364b154)) = box29713_14_gram43_run32 := by decide +kernel

private def box29713_14_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram43_run32.bind (run row29713Orientation.signs 15 0x643163ba61b991b8b398b198438686b564b5b3a5b485b185836481548543))).map Grid.toRows)
private def box29713_14_gram43_run64 : Option (Grid 12) := box29713_14_gram43_run64Rows.map Grid.ofRows
private theorem box29713_14_gram43_run64_eq : (box29713_14_gram43_run32.bind (run row29713Orientation.signs 15 0x643163ba61b991b8b398b198438686b564b5b3a5b485b185836481548543)) = box29713_14_gram43_run64 := by decide +kernel

private theorem box29713_14_gram43_run : box29713_14_gram41_right.bind (run row29713Orientation.signs 79 0x643163ba61b991b8b398b198438686b564b5b3a5b485b18583648154854396b143a1b891b861b4615341a43163ba83b9b39885a64386b3a5b185a865836461838543b89196815381b861a83163ba83b9b39885a6438664b581748364b154854387a1b891b861b461a83183b985a6438664b581748364b154867287a1b861b461a83163ba83b964b5b3a5b364b1548672b861b46164b5b6a576a5b4a561a5) = box29713_14_gram43_run64 :=
  run_from_eq row29713Orientation.signs 32 47 0x643163ba61b991b8b398b198438686b564b5b3a5b485b18583648154854396b143a1b891b861b4615341a43163ba83b9b39885a64386b3a5b185a865836461838543b89196815381b861a83163ba83b9b39885a6438664b581748364b154854387a1b891b861b461a83183b985a6438664b581748364b154867287a1b861b461a83163ba83b964b5b3a5b364b1548672b861b46164b5b6a576a5b4a561a5 box29713_14_gram43_run0_eq (run_from_eq row29713Orientation.signs 32 15 0x643163ba61b991b8b398b198438686b564b5b3a5b485b18583648154854396b143a1b891b861b4615341a43163ba83b9b39885a64386b3a5b185a865836461838543b89196815381b861a83163ba83b9b39885a6438664b581748364b154 box29713_14_gram43_run32_eq (box29713_14_gram43_run64_eq))

def box29713_14_gram43 : Tree 12 := .close 79 0x643163ba61b991b8b398b198438686b564b5b3a5b485b18583648154854396b143a1b891b861b4615341a43163ba83b9b39885a64386b3a5b185a865836461838543b89196815381b861a83163ba83b9b39885a6438664b581748364b154854387a1b891b861b461a83183b985a6438664b581748364b154867287a1b861b461a83163ba83b964b5b3a5b364b1548672b861b46164b5b6a576a5b4a561a5
private theorem box29713_14_gram43_checked : box29713_14_gram43.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box29713_14_gram43_run (by decide +kernel)

def box29713_14_gram41 : Tree 12 := .split 39 0x87a1b891817487a18174a86487a164b5a874817496b187a1b46176a0b4a5a8748174a864604387a143a140a1a541a47064b5a87487a1b461405175a071a0b6a5b4a561a5a87450a1a451a541a031 5 10 (-81404677584366) box29713_14_gram42 box29713_14_gram43
private theorem box29713_14_gram41_checked : box29713_14_gram41.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box29713_14_gram41_run box29713_14_gram41_left_eq box29713_14_gram41_right_eq box29713_14_gram42_checked box29713_14_gram43_checked

private def box29713_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram40_right.bind (run row29713Orientation.signs 1 0xa451))).map Grid.toRows)
private def box29713_14_gram44_run0 : Option (Grid 12) := box29713_14_gram44_run0Rows.map Grid.ofRows
private theorem box29713_14_gram44_run0_eq : (box29713_14_gram40_right.bind (run row29713Orientation.signs 1 0xa451)) = box29713_14_gram44_run0 := by decide +kernel

private theorem box29713_14_gram44_run : box29713_14_gram40_right.bind (run row29713Orientation.signs 1 0xa451) = box29713_14_gram44_run0 :=
  box29713_14_gram44_run0_eq

def box29713_14_gram44 : Tree 12 := .close 1 0xa451
private theorem box29713_14_gram44_checked : box29713_14_gram44.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box29713_14_gram44_run (by decide +kernel)

def box29713_14_gram40 : Tree 12 := .split 0 0x0 1 10 (129254881654845) box29713_14_gram41 box29713_14_gram44
private theorem box29713_14_gram40_checked : box29713_14_gram40.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box29713_14_gram40_run box29713_14_gram40_left_eq box29713_14_gram40_right_eq box29713_14_gram41_checked box29713_14_gram44_checked

private def box29713_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram39_right.bind (run row29713Orientation.signs 1 0xa051))).map Grid.toRows)
private def box29713_14_gram45_run0 : Option (Grid 12) := box29713_14_gram45_run0Rows.map Grid.ofRows
private theorem box29713_14_gram45_run0_eq : (box29713_14_gram39_right.bind (run row29713Orientation.signs 1 0xa051)) = box29713_14_gram45_run0 := by decide +kernel

private theorem box29713_14_gram45_run : box29713_14_gram39_right.bind (run row29713Orientation.signs 1 0xa051) = box29713_14_gram45_run0 :=
  box29713_14_gram45_run0_eq

def box29713_14_gram45 : Tree 12 := .close 1 0xa051
private theorem box29713_14_gram45_checked : box29713_14_gram45.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box29713_14_gram45_run (by decide +kernel)

def box29713_14_gram39 : Tree 12 := .split 3 0x71a591a3a153 1 10 (142649349091153) box29713_14_gram40 box29713_14_gram45
private theorem box29713_14_gram39_checked : box29713_14_gram39.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box29713_14_gram39_run box29713_14_gram39_left_eq box29713_14_gram39_right_eq box29713_14_gram40_checked box29713_14_gram45_checked

private def box29713_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_14_gram38_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5))).map Grid.toRows)
private def box29713_14_gram46_run0 : Option (Grid 12) := box29713_14_gram46_run0Rows.map Grid.ofRows
private theorem box29713_14_gram46_run0_eq : (box29713_14_gram38_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5)) = box29713_14_gram46_run0 := by decide +kernel

private theorem box29713_14_gram46_run : box29713_14_gram38_right.bind (run row29713Orientation.signs 2 0xb5a6b6a5) = box29713_14_gram46_run0 :=
  box29713_14_gram46_run0_eq

def box29713_14_gram46 : Tree 12 := .close 2 0xb5a6b6a5
private theorem box29713_14_gram46_checked : box29713_14_gram46.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box29713_14_gram46_run (by decide +kernel)

def box29713_14_gram38 : Tree 12 := .split 1 0xa9b1 5 10 (-71435377121449) box29713_14_gram39 box29713_14_gram46
theorem box29713_14_gram38_checked : box29713_14_gram38.checkToFrom row29713Orientation.signs (fun _ => false) box29713_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box29713_14_gram38_run box29713_14_gram38_left_eq box29713_14_gram38_right_eq box29713_14_gram39_checked box29713_14_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
