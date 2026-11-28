module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_9_gram872_run : box27686_9_gram871_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram871_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram871_left

private def box27686_9_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram871_left 0 0 1 7 (-88640651402745) false).map Grid.toRows)
private def box27686_9_gram872_left : Option (Grid 12) := box27686_9_gram872_leftRows.map Grid.ofRows
private theorem box27686_9_gram872_left_eq : splitChild? row27686Orientation.signs box27686_9_gram871_left 0 0 1 7 (-88640651402745) false = box27686_9_gram872_left := by decide +kernel

private def box27686_9_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram871_left 0 0 1 7 (-88640651402745) true).map Grid.toRows)
private def box27686_9_gram872_right : Option (Grid 12) := box27686_9_gram872_rightRows.map Grid.ofRows
private theorem box27686_9_gram872_right_eq : splitChild? row27686Orientation.signs box27686_9_gram871_left 0 0 1 7 (-88640651402745) true = box27686_9_gram872_right := by decide +kernel

private def box27686_9_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram872_left.bind (run row27686Orientation.signs 6 0xa9745073a471437175317031))).map Grid.toRows)
private def box27686_9_gram873_run0 : Option (Grid 12) := box27686_9_gram873_run0Rows.map Grid.ofRows
private theorem box27686_9_gram873_run0_eq : (box27686_9_gram872_left.bind (run row27686Orientation.signs 6 0xa9745073a471437175317031)) = box27686_9_gram873_run0 := by decide +kernel

private theorem box27686_9_gram873_run : box27686_9_gram872_left.bind (run row27686Orientation.signs 6 0xa9745073a471437175317031) = box27686_9_gram873_run0 :=
  box27686_9_gram873_run0_eq

private def box27686_9_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram873_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram873_left : Option (Grid 12) := box27686_9_gram873_leftRows.map Grid.ofRows
private theorem box27686_9_gram873_left_eq : splitChild? row27686Orientation.signs box27686_9_gram873_run0 0 0 1 10 (135438415910916) false = box27686_9_gram873_left := by decide +kernel

private def box27686_9_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram873_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram873_right : Option (Grid 12) := box27686_9_gram873_rightRows.map Grid.ofRows
private theorem box27686_9_gram873_right_eq : splitChild? row27686Orientation.signs box27686_9_gram873_run0 0 0 1 10 (135438415910916) true = box27686_9_gram873_right := by decide +kernel

private def box27686_9_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram873_left.bind (run row27686Orientation.signs 7 0xa3414031435175a154a1a471a051))).map Grid.toRows)
private def box27686_9_gram874_run0 : Option (Grid 12) := box27686_9_gram874_run0Rows.map Grid.ofRows
private theorem box27686_9_gram874_run0_eq : (box27686_9_gram873_left.bind (run row27686Orientation.signs 7 0xa3414031435175a154a1a471a051)) = box27686_9_gram874_run0 := by decide +kernel

private theorem box27686_9_gram874_run : box27686_9_gram873_left.bind (run row27686Orientation.signs 7 0xa3414031435175a154a1a471a051) = box27686_9_gram874_run0 :=
  box27686_9_gram874_run0_eq

private def box27686_9_gram874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram874_run0 0 0 3 7 (73244783899034) false).map Grid.toRows)
private def box27686_9_gram874_left : Option (Grid 12) := box27686_9_gram874_leftRows.map Grid.ofRows
private theorem box27686_9_gram874_left_eq : splitChild? row27686Orientation.signs box27686_9_gram874_run0 0 0 3 7 (73244783899034) false = box27686_9_gram874_left := by decide +kernel

private def box27686_9_gram874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram874_run0 0 0 3 7 (73244783899034) true).map Grid.toRows)
private def box27686_9_gram874_right : Option (Grid 12) := box27686_9_gram874_rightRows.map Grid.ofRows
private theorem box27686_9_gram874_right_eq : splitChild? row27686Orientation.signs box27686_9_gram874_run0 0 0 3 7 (73244783899034) true = box27686_9_gram874_right := by decide +kernel

private def box27686_9_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram874_left.bind (run row27686Orientation.signs 32 0x71a887a481a481939173874184a0a4908490a980984090a880a4a08491749783807387a084a0a4908490a98098408493a983807387a084a0983084a58573807387a0a940a0738073a3415431403187a0a073807343717031))).map Grid.toRows)
private def box27686_9_gram875_run0 : Option (Grid 12) := box27686_9_gram875_run0Rows.map Grid.ofRows
private theorem box27686_9_gram875_run0_eq : (box27686_9_gram874_left.bind (run row27686Orientation.signs 32 0x71a887a481a481939173874184a0a4908490a980984090a880a4a08491749783807387a084a0a4908490a98098408493a983807387a084a0983084a58573807387a0a940a0738073a3415431403187a0a073807343717031)) = box27686_9_gram875_run0 := by decide +kernel

private def box27686_9_gram875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram875_run0.bind (run row27686Orientation.signs 12 0x71a887a481a481939173874184a0a4908490a980984090a8))).map Grid.toRows)
private def box27686_9_gram875_run32 : Option (Grid 12) := box27686_9_gram875_run32Rows.map Grid.ofRows
private theorem box27686_9_gram875_run32_eq : (box27686_9_gram875_run0.bind (run row27686Orientation.signs 12 0x71a887a481a481939173874184a0a4908490a980984090a8)) = box27686_9_gram875_run32 := by decide +kernel

private theorem box27686_9_gram875_run : box27686_9_gram874_left.bind (run row27686Orientation.signs 44 0x71a887a481a481939173874184a0a4908490a980984090a880a4a08491749783807387a084a0a4908490a98098408493a983807387a084a0983084a58573807387a0a940a0738073a3415431403187a0a073807343717031) = box27686_9_gram875_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x71a887a481a481939173874184a0a4908490a980984090a880a4a08491749783807387a084a0a4908490a98098408493a983807387a084a0983084a58573807387a0a940a0738073a3415431403187a0a073807343717031 box27686_9_gram875_run0_eq (box27686_9_gram875_run32_eq)

def box27686_9_gram875 : Tree 12 := .close 44 0x71a887a481a481939173874184a0a4908490a980984090a880a4a08491749783807387a084a0a4908490a98098408493a983807387a084a0983084a58573807387a0a940a0738073a3415431403187a0a073807343717031
private theorem box27686_9_gram875_checked : box27686_9_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram874_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram875_run (by decide +kernel)

private def box27686_9_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram874_right.bind (run row27686Orientation.signs 15 0xa094a98398a0a940984084a7a3758493a983a07380734371873175317031))).map Grid.toRows)
private def box27686_9_gram876_run0 : Option (Grid 12) := box27686_9_gram876_run0Rows.map Grid.ofRows
private theorem box27686_9_gram876_run0_eq : (box27686_9_gram874_right.bind (run row27686Orientation.signs 15 0xa094a98398a0a940984084a7a3758493a983a07380734371873175317031)) = box27686_9_gram876_run0 := by decide +kernel

private theorem box27686_9_gram876_run : box27686_9_gram874_right.bind (run row27686Orientation.signs 15 0xa094a98398a0a940984084a7a3758493a983a07380734371873175317031) = box27686_9_gram876_run0 :=
  box27686_9_gram876_run0_eq

def box27686_9_gram876 : Tree 12 := .close 15 0xa094a98398a0a940984084a7a3758493a983a07380734371873175317031
private theorem box27686_9_gram876_checked : box27686_9_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram874_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram876_run (by decide +kernel)

def box27686_9_gram874 : Tree 12 := .split 7 0xa3414031435175a154a1a471a051 3 7 (73244783899034) box27686_9_gram875 box27686_9_gram876
private theorem box27686_9_gram874_checked : box27686_9_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram873_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram874_run box27686_9_gram874_left_eq box27686_9_gram874_right_eq box27686_9_gram875_checked box27686_9_gram876_checked

private def box27686_9_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram873_right.bind (run row27686Orientation.signs 32 0xa175a174715475a354715371a45173517541a34154a743a771a5a375a17475a35371a4517541a34154a771a5a174a49090a3a983a073a341a940a37575a390a3a983a07353714351a3414031a94043a7a37575a390a3a983a073547153714351a490a940a37575a390a3a983a0735471a37575a3a341403198a0a94098408493a983a0738073a4514351a3415431403184a7a37587a3547153714351a341a37575a154a1a471a051))).map Grid.toRows)
private def box27686_9_gram877_run0 : Option (Grid 12) := box27686_9_gram877_run0Rows.map Grid.ofRows
private theorem box27686_9_gram877_run0_eq : (box27686_9_gram873_right.bind (run row27686Orientation.signs 32 0xa175a174715475a354715371a45173517541a34154a743a771a5a375a17475a35371a4517541a34154a771a5a174a49090a3a983a073a341a940a37575a390a3a983a07353714351a3414031a94043a7a37575a390a3a983a073547153714351a490a940a37575a390a3a983a0735471a37575a3a341403198a0a94098408493a983a0738073a4514351a3415431403184a7a37587a3547153714351a341a37575a154a1a471a051)) = box27686_9_gram877_run0 := by decide +kernel

private def box27686_9_gram877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram877_run0.bind (run row27686Orientation.signs 32 0xa175a174715475a354715371a45173517541a34154a743a771a5a375a17475a35371a4517541a34154a771a5a174a49090a3a983a073a341a940a37575a390a3a983a07353714351a3414031a94043a7a37575a390a3a983a073547153714351a490a940a37575a3))).map Grid.toRows)
private def box27686_9_gram877_run32 : Option (Grid 12) := box27686_9_gram877_run32Rows.map Grid.ofRows
private theorem box27686_9_gram877_run32_eq : (box27686_9_gram877_run0.bind (run row27686Orientation.signs 32 0xa175a174715475a354715371a45173517541a34154a743a771a5a375a17475a35371a4517541a34154a771a5a174a49090a3a983a073a341a940a37575a390a3a983a07353714351a3414031a94043a7a37575a390a3a983a073547153714351a490a940a37575a3)) = box27686_9_gram877_run32 := by decide +kernel

private def box27686_9_gram877_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram877_run32.bind (run row27686Orientation.signs 20 0xa175a174715475a354715371a45173517541a34154a743a771a5a375a17475a35371a4517541a341))).map Grid.toRows)
private def box27686_9_gram877_run64 : Option (Grid 12) := box27686_9_gram877_run64Rows.map Grid.ofRows
private theorem box27686_9_gram877_run64_eq : (box27686_9_gram877_run32.bind (run row27686Orientation.signs 20 0xa175a174715475a354715371a45173517541a34154a743a771a5a375a17475a35371a4517541a341)) = box27686_9_gram877_run64 := by decide +kernel

private theorem box27686_9_gram877_run : box27686_9_gram873_right.bind (run row27686Orientation.signs 84 0xa175a174715475a354715371a45173517541a34154a743a771a5a375a17475a35371a4517541a34154a771a5a174a49090a3a983a073a341a940a37575a390a3a983a07353714351a3414031a94043a7a37575a390a3a983a073547153714351a490a940a37575a390a3a983a0735471a37575a3a341403198a0a94098408493a983a0738073a4514351a3415431403184a7a37587a3547153714351a341a37575a154a1a471a051) = box27686_9_gram877_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0xa175a174715475a354715371a45173517541a34154a743a771a5a375a17475a35371a4517541a34154a771a5a174a49090a3a983a073a341a940a37575a390a3a983a07353714351a3414031a94043a7a37575a390a3a983a073547153714351a490a940a37575a390a3a983a0735471a37575a3a341403198a0a94098408493a983a0738073a4514351a3415431403184a7a37587a3547153714351a341a37575a154a1a471a051 box27686_9_gram877_run0_eq (run_from_eq row27686Orientation.signs 32 20 0xa175a174715475a354715371a45173517541a34154a743a771a5a375a17475a35371a4517541a34154a771a5a174a49090a3a983a073a341a940a37575a390a3a983a07353714351a3414031a94043a7a37575a390a3a983a073547153714351a490a940a37575a3 box27686_9_gram877_run32_eq (box27686_9_gram877_run64_eq))

def box27686_9_gram877 : Tree 12 := .close 84 0xa175a174715475a354715371a45173517541a34154a743a771a5a375a17475a35371a4517541a34154a771a5a174a49090a3a983a073a341a940a37575a390a3a983a07353714351a3414031a94043a7a37575a390a3a983a073547153714351a490a940a37575a390a3a983a0735471a37575a3a341403198a0a94098408493a983a0738073a4514351a3415431403184a7a37587a3547153714351a341a37575a154a1a471a051
private theorem box27686_9_gram877_checked : box27686_9_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram873_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram877_run (by decide +kernel)

def box27686_9_gram873 : Tree 12 := .split 6 0xa9745073a471437175317031 1 10 (135438415910916) box27686_9_gram874 box27686_9_gram877
private theorem box27686_9_gram873_checked : box27686_9_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram872_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram873_run box27686_9_gram873_left_eq box27686_9_gram873_right_eq box27686_9_gram874_checked box27686_9_gram877_checked

private def box27686_9_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram872_right.bind (run row27686Orientation.signs 6 0x95414351a941a47154717031))).map Grid.toRows)
private def box27686_9_gram878_run0 : Option (Grid 12) := box27686_9_gram878_run0Rows.map Grid.ofRows
private theorem box27686_9_gram878_run0_eq : (box27686_9_gram872_right.bind (run row27686Orientation.signs 6 0x95414351a941a47154717031)) = box27686_9_gram878_run0 := by decide +kernel

private theorem box27686_9_gram878_run : box27686_9_gram872_right.bind (run row27686Orientation.signs 6 0x95414351a941a47154717031) = box27686_9_gram878_run0 :=
  box27686_9_gram878_run0_eq

private def box27686_9_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram878_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
private def box27686_9_gram878_left : Option (Grid 12) := box27686_9_gram878_leftRows.map Grid.ofRows
private theorem box27686_9_gram878_left_eq : splitChild? row27686Orientation.signs box27686_9_gram878_run0 0 0 1 10 (135438415910916) false = box27686_9_gram878_left := by decide +kernel

private def box27686_9_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram878_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
private def box27686_9_gram878_right : Option (Grid 12) := box27686_9_gram878_rightRows.map Grid.ofRows
private theorem box27686_9_gram878_right_eq : splitChild? row27686Orientation.signs box27686_9_gram878_run0 0 0 1 10 (135438415910916) true = box27686_9_gram878_right := by decide +kernel

private def box27686_9_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram878_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_9_gram879_run0 : Option (Grid 12) := box27686_9_gram879_run0Rows.map Grid.ofRows
private theorem box27686_9_gram879_run0_eq : (box27686_9_gram878_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_9_gram879_run0 := by decide +kernel

private theorem box27686_9_gram879_run : box27686_9_gram878_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_9_gram879_run0 :=
  box27686_9_gram879_run0_eq

private def box27686_9_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram879_run0 0 0 3 7 (73244783899034) false).map Grid.toRows)
private def box27686_9_gram879_left : Option (Grid 12) := box27686_9_gram879_leftRows.map Grid.ofRows
private theorem box27686_9_gram879_left_eq : splitChild? row27686Orientation.signs box27686_9_gram879_run0 0 0 3 7 (73244783899034) false = box27686_9_gram879_left := by decide +kernel

private def box27686_9_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram879_run0 0 0 3 7 (73244783899034) true).map Grid.toRows)
private def box27686_9_gram879_right : Option (Grid 12) := box27686_9_gram879_rightRows.map Grid.ofRows
private theorem box27686_9_gram879_right_eq : splitChild? row27686Orientation.signs box27686_9_gram879_run0 0 0 3 7 (73244783899034) true = box27686_9_gram879_right := by decide +kernel

private def box27686_9_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram879_left.bind (run row27686Orientation.signs 6 0x857387a3a3414031a3714371))).map Grid.toRows)
private def box27686_9_gram880_run0 : Option (Grid 12) := box27686_9_gram880_run0Rows.map Grid.ofRows
private theorem box27686_9_gram880_run0_eq : (box27686_9_gram879_left.bind (run row27686Orientation.signs 6 0x857387a3a3414031a3714371)) = box27686_9_gram880_run0 := by decide +kernel

private theorem box27686_9_gram880_run : box27686_9_gram879_left.bind (run row27686Orientation.signs 6 0x857387a3a3414031a3714371) = box27686_9_gram880_run0 :=
  box27686_9_gram880_run0_eq

private def box27686_9_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram880_run0 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram880_left : Option (Grid 12) := box27686_9_gram880_leftRows.map Grid.ofRows
private theorem box27686_9_gram880_left_eq : splitChild? row27686Orientation.signs box27686_9_gram880_run0 0 0 1 7 (-76941210275702) false = box27686_9_gram880_left := by decide +kernel

private def box27686_9_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram880_run0 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram880_right : Option (Grid 12) := box27686_9_gram880_rightRows.map Grid.ofRows
private theorem box27686_9_gram880_right_eq : splitChild? row27686Orientation.signs box27686_9_gram880_run0 0 0 1 7 (-76941210275702) true = box27686_9_gram880_right := by decide +kernel

private def box27686_9_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram880_left.bind (run row27686Orientation.signs 32 0x40a8409884a787a490a480a498a387a3a983a08380738741a34198a084a0a49080a4a08487a38493a98380738471a341403198a084a0a9409840843087a380a38493a983a07398539543a4715471a371537143717031))).map Grid.toRows)
private def box27686_9_gram881_run0 : Option (Grid 12) := box27686_9_gram881_run0Rows.map Grid.ofRows
private theorem box27686_9_gram881_run0_eq : (box27686_9_gram880_left.bind (run row27686Orientation.signs 32 0x40a8409884a787a490a480a498a387a3a983a08380738741a34198a084a0a49080a4a08487a38493a98380738471a341403198a084a0a9409840843087a380a38493a983a07398539543a4715471a371537143717031)) = box27686_9_gram881_run0 := by decide +kernel

private def box27686_9_gram881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram881_run0.bind (run row27686Orientation.signs 11 0x40a8409884a787a490a480a498a387a3a983a0838073))).map Grid.toRows)
private def box27686_9_gram881_run32 : Option (Grid 12) := box27686_9_gram881_run32Rows.map Grid.ofRows
private theorem box27686_9_gram881_run32_eq : (box27686_9_gram881_run0.bind (run row27686Orientation.signs 11 0x40a8409884a787a490a480a498a387a3a983a0838073)) = box27686_9_gram881_run32 := by decide +kernel

private theorem box27686_9_gram881_run : box27686_9_gram880_left.bind (run row27686Orientation.signs 43 0x40a8409884a787a490a480a498a387a3a983a08380738741a34198a084a0a49080a4a08487a38493a98380738471a341403198a084a0a9409840843087a380a38493a983a07398539543a4715471a371537143717031) = box27686_9_gram881_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x40a8409884a787a490a480a498a387a3a983a08380738741a34198a084a0a49080a4a08487a38493a98380738471a341403198a084a0a9409840843087a380a38493a983a07398539543a4715471a371537143717031 box27686_9_gram881_run0_eq (box27686_9_gram881_run32_eq)

def box27686_9_gram881 : Tree 12 := .close 43 0x40a8409884a787a490a480a498a387a3a983a08380738741a34198a084a0a49080a4a08487a38493a98380738471a341403198a084a0a9409840843087a380a38493a983a07398539543a4715471a371537143717031
private theorem box27686_9_gram881_checked : box27686_9_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram880_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram881_run (by decide +kernel)

private def box27686_9_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram880_right.bind (run row27686Orientation.signs 32 0x87a18741849081939173809190319180984084a791749783807387a1a481874184a084938193987398a0a940974091408073403187a3a0739143a471a371437197317031))).map Grid.toRows)
private def box27686_9_gram882_run0 : Option (Grid 12) := box27686_9_gram882_run0Rows.map Grid.ofRows
private theorem box27686_9_gram882_run0_eq : (box27686_9_gram880_right.bind (run row27686Orientation.signs 32 0x87a18741849081939173809190319180984084a791749783807387a1a481874184a084938193987398a0a940974091408073403187a3a0739143a471a371437197317031)) = box27686_9_gram882_run0 := by decide +kernel

private def box27686_9_gram882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram882_run0.bind (run row27686Orientation.signs 2 0x87a18741))).map Grid.toRows)
private def box27686_9_gram882_run32 : Option (Grid 12) := box27686_9_gram882_run32Rows.map Grid.ofRows
private theorem box27686_9_gram882_run32_eq : (box27686_9_gram882_run0.bind (run row27686Orientation.signs 2 0x87a18741)) = box27686_9_gram882_run32 := by decide +kernel

private theorem box27686_9_gram882_run : box27686_9_gram880_right.bind (run row27686Orientation.signs 34 0x87a18741849081939173809190319180984084a791749783807387a1a481874184a084938193987398a0a940974091408073403187a3a0739143a471a371437197317031) = box27686_9_gram882_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x87a18741849081939173809190319180984084a791749783807387a1a481874184a084938193987398a0a940974091408073403187a3a0739143a471a371437197317031 box27686_9_gram882_run0_eq (box27686_9_gram882_run32_eq)

def box27686_9_gram882 : Tree 12 := .close 34 0x87a18741849081939173809190319180984084a791749783807387a1a481874184a084938193987398a0a940974091408073403187a3a0739143a471a371437197317031
private theorem box27686_9_gram882_checked : box27686_9_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram880_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram882_run (by decide +kernel)

def box27686_9_gram880 : Tree 12 := .split 6 0x857387a3a3414031a3714371 1 7 (-76941210275702) box27686_9_gram881 box27686_9_gram882
private theorem box27686_9_gram880_checked : box27686_9_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram879_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram880_run box27686_9_gram880_left_eq box27686_9_gram880_right_eq box27686_9_gram881_checked box27686_9_gram882_checked

private def box27686_9_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram879_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_9_gram883_run0 : Option (Grid 12) := box27686_9_gram883_run0Rows.map Grid.ofRows
private theorem box27686_9_gram883_run0_eq : (box27686_9_gram879_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_9_gram883_run0 := by decide +kernel

private theorem box27686_9_gram883_run : box27686_9_gram879_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_9_gram883_run0 :=
  box27686_9_gram883_run0_eq

private def box27686_9_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram883_run0 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram883_left : Option (Grid 12) := box27686_9_gram883_leftRows.map Grid.ofRows
private theorem box27686_9_gram883_left_eq : splitChild? row27686Orientation.signs box27686_9_gram883_run0 0 0 1 7 (-76941210275702) false = box27686_9_gram883_left := by decide +kernel

private def box27686_9_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram883_run0 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram883_right : Option (Grid 12) := box27686_9_gram883_rightRows.map Grid.ofRows
private theorem box27686_9_gram883_right_eq : splitChild? row27686Orientation.signs box27686_9_gram883_run0 0 0 1 7 (-76941210275702) true = box27686_9_gram883_right := by decide +kernel

private def box27686_9_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram883_left.bind (run row27686Orientation.signs 32 0xa084807387a184a0a490a980a084849381938073403198a084a0a940984084a787a38493a9839173a0738073985395439143a4715471a3715371437175317031))).map Grid.toRows)
private def box27686_9_gram884_run0 : Option (Grid 12) := box27686_9_gram884_run0Rows.map Grid.ofRows
private theorem box27686_9_gram884_run0_eq : (box27686_9_gram883_left.bind (run row27686Orientation.signs 32 0xa084807387a184a0a490a980a084849381938073403198a084a0a940984084a787a38493a9839173a0738073985395439143a4715471a3715371437175317031)) = box27686_9_gram884_run0 := by decide +kernel

private theorem box27686_9_gram884_run : box27686_9_gram883_left.bind (run row27686Orientation.signs 32 0xa084807387a184a0a490a980a084849381938073403198a084a0a940984084a787a38493a9839173a0738073985395439143a4715471a3715371437175317031) = box27686_9_gram884_run0 :=
  box27686_9_gram884_run0_eq

def box27686_9_gram884 : Tree 12 := .close 32 0xa084807387a184a0a490a980a084849381938073403198a084a0a940984084a787a38493a9839173a0738073985395439143a4715471a3715371437175317031
private theorem box27686_9_gram884_checked : box27686_9_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram883_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram884_run (by decide +kernel)

private def box27686_9_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram883_right.bind (run row27686Orientation.signs 32 0x91a881a787a4a1848193917384a0a4908490a980a940984090a884a7a08491749783807387a18741a940a084819384a0984084938073403198a084a0a940984084a787a380a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_9_gram885_run0 : Option (Grid 12) := box27686_9_gram885_run0Rows.map Grid.ofRows
private theorem box27686_9_gram885_run0_eq : (box27686_9_gram883_right.bind (run row27686Orientation.signs 32 0x91a881a787a4a1848193917384a0a4908490a980a940984090a884a7a08491749783807387a18741a940a084819384a0984084938073403198a084a0a940984084a787a380a38493a0739143a471a37143717031)) = box27686_9_gram885_run0 := by decide +kernel

private def box27686_9_gram885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram885_run0.bind (run row27686Orientation.signs 10 0x91a881a787a4a1848193917384a0a4908490a980))).map Grid.toRows)
private def box27686_9_gram885_run32 : Option (Grid 12) := box27686_9_gram885_run32Rows.map Grid.ofRows
private theorem box27686_9_gram885_run32_eq : (box27686_9_gram885_run0.bind (run row27686Orientation.signs 10 0x91a881a787a4a1848193917384a0a4908490a980)) = box27686_9_gram885_run32 := by decide +kernel

private theorem box27686_9_gram885_run : box27686_9_gram883_right.bind (run row27686Orientation.signs 42 0x91a881a787a4a1848193917384a0a4908490a980a940984090a884a7a08491749783807387a18741a940a084819384a0984084938073403198a084a0a940984084a787a380a38493a0739143a471a37143717031) = box27686_9_gram885_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x91a881a787a4a1848193917384a0a4908490a980a940984090a884a7a08491749783807387a18741a940a084819384a0984084938073403198a084a0a940984084a787a380a38493a0739143a471a37143717031 box27686_9_gram885_run0_eq (box27686_9_gram885_run32_eq)

def box27686_9_gram885 : Tree 12 := .close 42 0x91a881a787a4a1848193917384a0a4908490a980a940984090a884a7a08491749783807387a18741a940a084819384a0984084938073403198a084a0a940984084a787a380a38493a0739143a471a37143717031
private theorem box27686_9_gram885_checked : box27686_9_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram883_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram885_run (by decide +kernel)

def box27686_9_gram883 : Tree 12 := .split 2 0x40314371 1 7 (-76941210275702) box27686_9_gram884 box27686_9_gram885
private theorem box27686_9_gram883_checked : box27686_9_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram879_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram883_run box27686_9_gram883_left_eq box27686_9_gram883_right_eq box27686_9_gram884_checked box27686_9_gram885_checked

def box27686_9_gram879 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (73244783899034) box27686_9_gram880 box27686_9_gram883
private theorem box27686_9_gram879_checked : box27686_9_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram878_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram879_run box27686_9_gram879_left_eq box27686_9_gram879_right_eq box27686_9_gram880_checked box27686_9_gram883_checked

private def box27686_9_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram878_right.bind (run row27686Orientation.signs 3 0x923061a575a1))).map Grid.toRows)
private def box27686_9_gram886_run0 : Option (Grid 12) := box27686_9_gram886_run0Rows.map Grid.ofRows
private theorem box27686_9_gram886_run0_eq : (box27686_9_gram878_right.bind (run row27686Orientation.signs 3 0x923061a575a1)) = box27686_9_gram886_run0 := by decide +kernel

private theorem box27686_9_gram886_run : box27686_9_gram878_right.bind (run row27686Orientation.signs 3 0x923061a575a1) = box27686_9_gram886_run0 :=
  box27686_9_gram886_run0_eq

private def box27686_9_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram886_run0 0 0 3 7 (73244783899034) false).map Grid.toRows)
private def box27686_9_gram886_left : Option (Grid 12) := box27686_9_gram886_leftRows.map Grid.ofRows
private theorem box27686_9_gram886_left_eq : splitChild? row27686Orientation.signs box27686_9_gram886_run0 0 0 3 7 (73244783899034) false = box27686_9_gram886_left := by decide +kernel

private def box27686_9_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram886_run0 0 0 3 7 (73244783899034) true).map Grid.toRows)
private def box27686_9_gram886_right : Option (Grid 12) := box27686_9_gram886_rightRows.map Grid.ofRows
private theorem box27686_9_gram886_right_eq : splitChild? row27686Orientation.signs box27686_9_gram886_run0 0 0 3 7 (73244783899034) true = box27686_9_gram886_right := by decide +kernel

private theorem box27686_9_gram887_run : box27686_9_gram886_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram886_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram886_left

private def box27686_9_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram886_left 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram887_left : Option (Grid 12) := box27686_9_gram887_leftRows.map Grid.ofRows
private theorem box27686_9_gram887_left_eq : splitChild? row27686Orientation.signs box27686_9_gram886_left 0 0 1 7 (-76941210275702) false = box27686_9_gram887_left := by decide +kernel

private def box27686_9_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram886_left 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram887_right : Option (Grid 12) := box27686_9_gram887_rightRows.map Grid.ofRows
private theorem box27686_9_gram887_right_eq : splitChild? row27686Orientation.signs box27686_9_gram886_left 0 0 1 7 (-76941210275702) true = box27686_9_gram887_right := by decide +kernel

private def box27686_9_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram887_left.bind (run row27686Orientation.signs 23 0x87938493a9409840974084a787a38493a0738073a34140313270507398539543a471547153714371973175317031))).map Grid.toRows)
private def box27686_9_gram888_run0 : Option (Grid 12) := box27686_9_gram888_run0Rows.map Grid.ofRows
private theorem box27686_9_gram888_run0_eq : (box27686_9_gram887_left.bind (run row27686Orientation.signs 23 0x87938493a9409840974084a787a38493a0738073a34140313270507398539543a471547153714371973175317031)) = box27686_9_gram888_run0 := by decide +kernel

private theorem box27686_9_gram888_run : box27686_9_gram887_left.bind (run row27686Orientation.signs 23 0x87938493a9409840974084a787a38493a0738073a34140313270507398539543a471547153714371973175317031) = box27686_9_gram888_run0 :=
  box27686_9_gram888_run0_eq

private def box27686_9_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram888_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram888_left : Option (Grid 12) := box27686_9_gram888_leftRows.map Grid.ofRows
private theorem box27686_9_gram888_left_eq : splitChild? row27686Orientation.signs box27686_9_gram888_run0 0 0 1 10 (147137857037959) false = box27686_9_gram888_left := by decide +kernel

private def box27686_9_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram888_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram888_right : Option (Grid 12) := box27686_9_gram888_rightRows.map Grid.ofRows
private theorem box27686_9_gram888_right_eq : splitChild? row27686Orientation.signs box27686_9_gram888_run0 0 0 1 10 (147137857037959) true = box27686_9_gram888_right := by decide +kernel

private def box27686_9_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram888_left.bind (run row27686Orientation.signs 11 0x93a898a3a983a341a940984084a787a3a471a051a341))).map Grid.toRows)
private def box27686_9_gram889_run0 : Option (Grid 12) := box27686_9_gram889_run0Rows.map Grid.ofRows
private theorem box27686_9_gram889_run0_eq : (box27686_9_gram888_left.bind (run row27686Orientation.signs 11 0x93a898a3a983a341a940984084a787a3a471a051a341)) = box27686_9_gram889_run0 := by decide +kernel

private theorem box27686_9_gram889_run : box27686_9_gram888_left.bind (run row27686Orientation.signs 11 0x93a898a3a983a341a940984084a787a3a471a051a341) = box27686_9_gram889_run0 :=
  box27686_9_gram889_run0_eq

def box27686_9_gram889 : Tree 12 := .close 11 0x93a898a3a983a341a940984084a787a3a471a051a341
private theorem box27686_9_gram889_checked : box27686_9_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram888_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram889_run (by decide +kernel)

private def box27686_9_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram888_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a595a363529571a621862182a032a0a94098409740914084a782a761a587a390a3879384938193a983a273527321738073914363725371a3414031a62132a021a0a94098409740914084a743a732a761a5a67587a390a380a3a983a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_9_gram890_run0 : Option (Grid 12) := box27686_9_gram890_run0Rows.map Grid.ofRows
private theorem box27686_9_gram890_run0_eq : (box27686_9_gram888_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a595a363529571a621862182a032a0a94098409740914084a782a761a587a390a3879384938193a983a273527321738073914363725371a3414031a62132a021a0a94098409740914084a743a732a761a5a67587a390a380a3a983a273a07375a1a471a051a341)) = box27686_9_gram890_run0 := by decide +kernel

private def box27686_9_gram890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram890_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696a595a363529571a621862182a032a0a94098409740914084a782a761a587a390a3879384938193))).map Grid.toRows)
private def box27686_9_gram890_run32 : Option (Grid 12) := box27686_9_gram890_run32Rows.map Grid.ofRows
private theorem box27686_9_gram890_run32_eq : (box27686_9_gram890_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696a595a363529571a621862182a032a0a94098409740914084a782a761a587a390a3879384938193)) = box27686_9_gram890_run32 := by decide +kernel

private theorem box27686_9_gram890_run : box27686_9_gram888_right.bind (run row27686Orientation.signs 56 0x63b996b8b39898b696a595a363529571a621862182a032a0a94098409740914084a782a761a587a390a3879384938193a983a273527321738073914363725371a3414031a62132a021a0a94098409740914084a743a732a761a5a67587a390a380a3a983a273a07375a1a471a051a341) = box27686_9_gram890_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b696a595a363529571a621862182a032a0a94098409740914084a782a761a587a390a3879384938193a983a273527321738073914363725371a3414031a62132a021a0a94098409740914084a743a732a761a5a67587a390a380a3a983a273a07375a1a471a051a341 box27686_9_gram890_run0_eq (box27686_9_gram890_run32_eq)

def box27686_9_gram890 : Tree 12 := .close 56 0x63b996b8b39898b696a595a363529571a621862182a032a0a94098409740914084a782a761a587a390a3879384938193a983a273527321738073914363725371a3414031a62132a021a0a94098409740914084a743a732a761a5a67587a390a380a3a983a273a07375a1a471a051a341
private theorem box27686_9_gram890_checked : box27686_9_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram888_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram890_run (by decide +kernel)

def box27686_9_gram888 : Tree 12 := .split 23 0x87938493a9409840974084a787a38493a0738073a34140313270507398539543a471547153714371973175317031 1 10 (147137857037959) box27686_9_gram889 box27686_9_gram890
private theorem box27686_9_gram888_checked : box27686_9_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram887_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram888_run box27686_9_gram888_left_eq box27686_9_gram888_right_eq box27686_9_gram889_checked box27686_9_gram890_checked

private def box27686_9_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram887_right.bind (run row27686Orientation.signs 7 0x217332705073a471537143717031))).map Grid.toRows)
private def box27686_9_gram891_run0 : Option (Grid 12) := box27686_9_gram891_run0Rows.map Grid.ofRows
private theorem box27686_9_gram891_run0_eq : (box27686_9_gram887_right.bind (run row27686Orientation.signs 7 0x217332705073a471537143717031)) = box27686_9_gram891_run0 := by decide +kernel

private theorem box27686_9_gram891_run : box27686_9_gram887_right.bind (run row27686Orientation.signs 7 0x217332705073a471537143717031) = box27686_9_gram891_run0 :=
  box27686_9_gram891_run0_eq

private def box27686_9_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram891_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram891_left : Option (Grid 12) := box27686_9_gram891_leftRows.map Grid.ofRows
private theorem box27686_9_gram891_left_eq : splitChild? row27686Orientation.signs box27686_9_gram891_run0 0 0 1 10 (147137857037959) false = box27686_9_gram891_left := by decide +kernel

private def box27686_9_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram891_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram891_right : Option (Grid 12) := box27686_9_gram891_rightRows.map Grid.ofRows
private theorem box27686_9_gram891_right_eq : splitChild? row27686Orientation.signs box27686_9_gram891_run0 0 0 1 10 (147137857037959) true = box27686_9_gram891_right := by decide +kernel

private def box27686_9_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram891_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba92b792b398b26598a3b2a3b573b79292a0a9409740b398b79498a392a390a3a98397839873a273a051a3415031a9409840974084a743a797a387a3527380735371a3414031a94043a787a375a1a471a051a341))).map Grid.toRows)
private def box27686_9_gram892_run0 : Option (Grid 12) := box27686_9_gram892_run0Rows.map Grid.ofRows
private theorem box27686_9_gram892_run0_eq : (box27686_9_gram891_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba92b792b398b26598a3b2a3b573b79292a0a9409740b398b79498a392a390a3a98397839873a273a051a3415031a9409840974084a743a797a387a3527380735371a3414031a94043a787a375a1a471a051a341)) = box27686_9_gram892_run0 := by decide +kernel

private def box27686_9_gram892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram892_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573ba92b792b398b26598a3b2a3b573b79292a0a940))).map Grid.toRows)
private def box27686_9_gram892_run32 : Option (Grid 12) := box27686_9_gram892_run32Rows.map Grid.ofRows
private theorem box27686_9_gram892_run32_eq : (box27686_9_gram892_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573ba92b792b398b26598a3b2a3b573b79292a0a940)) = box27686_9_gram892_run32 := by decide +kernel

private theorem box27686_9_gram892_run : box27686_9_gram891_left.bind (run row27686Orientation.signs 45 0x52b6b2a3b573ba92b792b398b26598a3b2a3b573b79292a0a9409740b398b79498a392a390a3a98397839873a273a051a3415031a9409840974084a743a797a387a3527380735371a3414031a94043a787a375a1a471a051a341) = box27686_9_gram892_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b2a3b573ba92b792b398b26598a3b2a3b573b79292a0a9409740b398b79498a392a390a3a98397839873a273a051a3415031a9409840974084a743a797a387a3527380735371a3414031a94043a787a375a1a471a051a341 box27686_9_gram892_run0_eq (box27686_9_gram892_run32_eq)

def box27686_9_gram892 : Tree 12 := .close 45 0x52b6b2a3b573ba92b792b398b26598a3b2a3b573b79292a0a9409740b398b79498a392a390a3a98397839873a273a051a3415031a9409840974084a743a797a387a3527380735371a3414031a94043a787a375a1a471a051a341
private theorem box27686_9_gram892_checked : box27686_9_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram891_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram892_run (by decide +kernel)

private def box27686_9_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram891_right.bind (run row27686Orientation.signs 32 0x96b898b6987396719741862176219740914061a58193827321739143904376a297414031a62132a09840914084a743a732a761a587a380a38493a2732173a3414031a62132a0984084a743a761a587a380a3a27382a1a471a051a341))).map Grid.toRows)
private def box27686_9_gram893_run0 : Option (Grid 12) := box27686_9_gram893_run0Rows.map Grid.ofRows
private theorem box27686_9_gram893_run0_eq : (box27686_9_gram891_right.bind (run row27686Orientation.signs 32 0x96b898b6987396719741862176219740914061a58193827321739143904376a297414031a62132a09840914084a743a732a761a587a380a38493a2732173a3414031a62132a0984084a743a761a587a380a3a27382a1a471a051a341)) = box27686_9_gram893_run0 := by decide +kernel

private def box27686_9_gram893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram893_run0.bind (run row27686Orientation.signs 14 0x96b898b6987396719741862176219740914061a58193827321739143))).map Grid.toRows)
private def box27686_9_gram893_run32 : Option (Grid 12) := box27686_9_gram893_run32Rows.map Grid.ofRows
private theorem box27686_9_gram893_run32_eq : (box27686_9_gram893_run0.bind (run row27686Orientation.signs 14 0x96b898b6987396719741862176219740914061a58193827321739143)) = box27686_9_gram893_run32 := by decide +kernel

private theorem box27686_9_gram893_run : box27686_9_gram891_right.bind (run row27686Orientation.signs 46 0x96b898b6987396719741862176219740914061a58193827321739143904376a297414031a62132a09840914084a743a732a761a587a380a38493a2732173a3414031a62132a0984084a743a761a587a380a3a27382a1a471a051a341) = box27686_9_gram893_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x96b898b6987396719741862176219740914061a58193827321739143904376a297414031a62132a09840914084a743a732a761a587a380a38493a2732173a3414031a62132a0984084a743a761a587a380a3a27382a1a471a051a341 box27686_9_gram893_run0_eq (box27686_9_gram893_run32_eq)

def box27686_9_gram893 : Tree 12 := .close 46 0x96b898b6987396719741862176219740914061a58193827321739143904376a297414031a62132a09840914084a743a732a761a587a380a38493a2732173a3414031a62132a0984084a743a761a587a380a3a27382a1a471a051a341
private theorem box27686_9_gram893_checked : box27686_9_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram891_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram893_run (by decide +kernel)

def box27686_9_gram891 : Tree 12 := .split 7 0x217332705073a471537143717031 1 10 (147137857037959) box27686_9_gram892 box27686_9_gram893
private theorem box27686_9_gram891_checked : box27686_9_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram887_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram891_run box27686_9_gram891_left_eq box27686_9_gram891_right_eq box27686_9_gram892_checked box27686_9_gram893_checked

def box27686_9_gram887 : Tree 12 := .split 0 0x0 1 7 (-76941210275702) box27686_9_gram888 box27686_9_gram891
private theorem box27686_9_gram887_checked : box27686_9_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram886_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram887_run box27686_9_gram887_left_eq box27686_9_gram887_right_eq box27686_9_gram888_checked box27686_9_gram891_checked

private def box27686_9_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram886_right.bind (run row27686Orientation.signs 2 0x50739753))).map Grid.toRows)
private def box27686_9_gram894_run0 : Option (Grid 12) := box27686_9_gram894_run0Rows.map Grid.ofRows
private theorem box27686_9_gram894_run0_eq : (box27686_9_gram886_right.bind (run row27686Orientation.signs 2 0x50739753)) = box27686_9_gram894_run0 := by decide +kernel

private theorem box27686_9_gram894_run : box27686_9_gram886_right.bind (run row27686Orientation.signs 2 0x50739753) = box27686_9_gram894_run0 :=
  box27686_9_gram894_run0_eq

private def box27686_9_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram894_run0 0 0 1 7 (-76941210275702) false).map Grid.toRows)
private def box27686_9_gram894_left : Option (Grid 12) := box27686_9_gram894_leftRows.map Grid.ofRows
private theorem box27686_9_gram894_left_eq : splitChild? row27686Orientation.signs box27686_9_gram894_run0 0 0 1 7 (-76941210275702) false = box27686_9_gram894_left := by decide +kernel

private def box27686_9_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram894_run0 0 0 1 7 (-76941210275702) true).map Grid.toRows)
private def box27686_9_gram894_right : Option (Grid 12) := box27686_9_gram894_rightRows.map Grid.ofRows
private theorem box27686_9_gram894_right_eq : splitChild? row27686Orientation.signs box27686_9_gram894_run0 0 0 1 7 (-76941210275702) true = box27686_9_gram894_right := by decide +kernel

private def box27686_9_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram894_left.bind (run row27686Orientation.signs 26 0x93a898a3a9839873a341a9409840974084a7a37587a38493a073807375a1a4715371a051a3414031a375a17575a1437175317031))).map Grid.toRows)
private def box27686_9_gram895_run0 : Option (Grid 12) := box27686_9_gram895_run0Rows.map Grid.ofRows
private theorem box27686_9_gram895_run0_eq : (box27686_9_gram894_left.bind (run row27686Orientation.signs 26 0x93a898a3a9839873a341a9409840974084a7a37587a38493a073807375a1a4715371a051a3414031a375a17575a1437175317031)) = box27686_9_gram895_run0 := by decide +kernel

private theorem box27686_9_gram895_run : box27686_9_gram894_left.bind (run row27686Orientation.signs 26 0x93a898a3a9839873a341a9409840974084a7a37587a38493a073807375a1a4715371a051a3414031a375a17575a1437175317031) = box27686_9_gram895_run0 :=
  box27686_9_gram895_run0_eq

def box27686_9_gram895 : Tree 12 := .close 26 0x93a898a3a9839873a341a9409840974084a7a37587a38493a073807375a1a4715371a051a3414031a375a17575a1437175317031
private theorem box27686_9_gram895_checked : box27686_9_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram894_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram895_run (by decide +kernel)

private def box27686_9_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram894_right.bind (run row27686Orientation.signs 7 0x5031403132708073537143717031))).map Grid.toRows)
private def box27686_9_gram896_run0 : Option (Grid 12) := box27686_9_gram896_run0Rows.map Grid.ofRows
private theorem box27686_9_gram896_run0_eq : (box27686_9_gram894_right.bind (run row27686Orientation.signs 7 0x5031403132708073537143717031)) = box27686_9_gram896_run0 := by decide +kernel

private theorem box27686_9_gram896_run : box27686_9_gram894_right.bind (run row27686Orientation.signs 7 0x5031403132708073537143717031) = box27686_9_gram896_run0 :=
  box27686_9_gram896_run0_eq

private def box27686_9_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram896_run0 0 0 1 10 (147137857037959) false).map Grid.toRows)
private def box27686_9_gram896_left : Option (Grid 12) := box27686_9_gram896_leftRows.map Grid.ofRows
private theorem box27686_9_gram896_left_eq : splitChild? row27686Orientation.signs box27686_9_gram896_run0 0 0 1 10 (147137857037959) false = box27686_9_gram896_left := by decide +kernel

private def box27686_9_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram896_run0 0 0 1 10 (147137857037959) true).map Grid.toRows)
private def box27686_9_gram896_right : Option (Grid 12) := box27686_9_gram896_rightRows.map Grid.ofRows
private theorem box27686_9_gram896_right_eq : splitChild? row27686Orientation.signs box27686_9_gram896_run0 0 0 1 10 (147137857037959) true = box27686_9_gram896_right := by decide +kernel

private def box27686_9_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram896_left.bind (run row27686Orientation.signs 32 0x862186b996b896a561a59672a621862182a021a0a98098409740954082a761a58073769287a187414031a62184a092a061a590a384938193a9839783a27380739543914387a1a62132a021a0a9408193a273a051a3415431503198a03270a94043a732a780739143547153717051a34143a787a375a1a471a371a051))).map Grid.toRows)
private def box27686_9_gram897_run0 : Option (Grid 12) := box27686_9_gram897_run0Rows.map Grid.ofRows
private theorem box27686_9_gram897_run0_eq : (box27686_9_gram896_left.bind (run row27686Orientation.signs 32 0x862186b996b896a561a59672a621862182a021a0a98098409740954082a761a58073769287a187414031a62184a092a061a590a384938193a9839783a27380739543914387a1a62132a021a0a9408193a273a051a3415431503198a03270a94043a732a780739143547153717051a34143a787a375a1a471a371a051)) = box27686_9_gram897_run0 := by decide +kernel

private def box27686_9_gram897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram897_run0.bind (run row27686Orientation.signs 30 0x862186b996b896a561a59672a621862182a021a0a98098409740954082a761a58073769287a187414031a62184a092a061a590a384938193a9839783))).map Grid.toRows)
private def box27686_9_gram897_run32 : Option (Grid 12) := box27686_9_gram897_run32Rows.map Grid.ofRows
private theorem box27686_9_gram897_run32_eq : (box27686_9_gram897_run0.bind (run row27686Orientation.signs 30 0x862186b996b896a561a59672a621862182a021a0a98098409740954082a761a58073769287a187414031a62184a092a061a590a384938193a9839783)) = box27686_9_gram897_run32 := by decide +kernel

private theorem box27686_9_gram897_run : box27686_9_gram896_left.bind (run row27686Orientation.signs 62 0x862186b996b896a561a59672a621862182a021a0a98098409740954082a761a58073769287a187414031a62184a092a061a590a384938193a9839783a27380739543914387a1a62132a021a0a9408193a273a051a3415431503198a03270a94043a732a780739143547153717051a34143a787a375a1a471a371a051) = box27686_9_gram897_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x862186b996b896a561a59672a621862182a021a0a98098409740954082a761a58073769287a187414031a62184a092a061a590a384938193a9839783a27380739543914387a1a62132a021a0a9408193a273a051a3415431503198a03270a94043a732a780739143547153717051a34143a787a375a1a471a371a051 box27686_9_gram897_run0_eq (box27686_9_gram897_run32_eq)

def box27686_9_gram897 : Tree 12 := .close 62 0x862186b996b896a561a59672a621862182a021a0a98098409740954082a761a58073769287a187414031a62184a092a061a590a384938193a9839783a27380739543914387a1a62132a021a0a9408193a273a051a3415431503198a03270a94043a732a780739143547153717051a34143a787a375a1a471a371a051
private theorem box27686_9_gram897_checked : box27686_9_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram896_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram897_run (by decide +kernel)

private def box27686_9_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram896_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671862176219840213086b984a782a732a796a561a587a390a3819382738073954391439571a351a62132a0a94098409740213043a732a761a587a38493a27391439043637254715371a4517051a34154314031a62184a032a09840213084a743a732a761a5a67587a3a27375a1a471a371a051))).map Grid.toRows)
private def box27686_9_gram898_run0 : Option (Grid 12) := box27686_9_gram898_run0Rows.map Grid.ofRows
private theorem box27686_9_gram898_run0_eq : (box27686_9_gram896_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671862176219840213086b984a782a732a796a561a587a390a3819382738073954391439571a351a62132a0a94098409740213043a732a761a587a38493a27391439043637254715371a4517051a34154314031a62184a032a09840213084a743a732a761a5a67587a3a27375a1a471a371a051)) = box27686_9_gram898_run0 := by decide +kernel

private def box27686_9_gram898_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram898_run0.bind (run row27686Orientation.signs 31 0x63b996b8b39898b663759671862176219840213086b984a782a732a796a561a587a390a3819382738073954391439571a351a62132a0a940984097402130))).map Grid.toRows)
private def box27686_9_gram898_run32 : Option (Grid 12) := box27686_9_gram898_run32Rows.map Grid.ofRows
private theorem box27686_9_gram898_run32_eq : (box27686_9_gram898_run0.bind (run row27686Orientation.signs 31 0x63b996b8b39898b663759671862176219840213086b984a782a732a796a561a587a390a3819382738073954391439571a351a62132a0a940984097402130)) = box27686_9_gram898_run32 := by decide +kernel

private theorem box27686_9_gram898_run : box27686_9_gram896_right.bind (run row27686Orientation.signs 63 0x63b996b8b39898b663759671862176219840213086b984a782a732a796a561a587a390a3819382738073954391439571a351a62132a0a94098409740213043a732a761a587a38493a27391439043637254715371a4517051a34154314031a62184a032a09840213084a743a732a761a5a67587a3a27375a1a471a371a051) = box27686_9_gram898_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x63b996b8b39898b663759671862176219840213086b984a782a732a796a561a587a390a3819382738073954391439571a351a62132a0a94098409740213043a732a761a587a38493a27391439043637254715371a4517051a34154314031a62184a032a09840213084a743a732a761a5a67587a3a27375a1a471a371a051 box27686_9_gram898_run0_eq (box27686_9_gram898_run32_eq)

def box27686_9_gram898 : Tree 12 := .close 63 0x63b996b8b39898b663759671862176219840213086b984a782a732a796a561a587a390a3819382738073954391439571a351a62132a0a94098409740213043a732a761a587a38493a27391439043637254715371a4517051a34154314031a62184a032a09840213084a743a732a761a5a67587a3a27375a1a471a371a051
private theorem box27686_9_gram898_checked : box27686_9_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram896_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram898_run (by decide +kernel)

def box27686_9_gram896 : Tree 12 := .split 7 0x5031403132708073537143717031 1 10 (147137857037959) box27686_9_gram897 box27686_9_gram898
private theorem box27686_9_gram896_checked : box27686_9_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram894_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram896_run box27686_9_gram896_left_eq box27686_9_gram896_right_eq box27686_9_gram897_checked box27686_9_gram898_checked

def box27686_9_gram894 : Tree 12 := .split 2 0x50739753 1 7 (-76941210275702) box27686_9_gram895 box27686_9_gram896
private theorem box27686_9_gram894_checked : box27686_9_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram886_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram894_run box27686_9_gram894_left_eq box27686_9_gram894_right_eq box27686_9_gram895_checked box27686_9_gram896_checked

def box27686_9_gram886 : Tree 12 := .split 3 0x923061a575a1 3 7 (73244783899034) box27686_9_gram887 box27686_9_gram894
private theorem box27686_9_gram886_checked : box27686_9_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram878_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram886_run box27686_9_gram886_left_eq box27686_9_gram886_right_eq box27686_9_gram887_checked box27686_9_gram894_checked

def box27686_9_gram878 : Tree 12 := .split 6 0x95414351a941a47154717031 1 10 (135438415910916) box27686_9_gram879 box27686_9_gram886
private theorem box27686_9_gram878_checked : box27686_9_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram872_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram878_run box27686_9_gram878_left_eq box27686_9_gram878_right_eq box27686_9_gram879_checked box27686_9_gram886_checked

def box27686_9_gram872 : Tree 12 := .split 0 0x0 1 7 (-88640651402745) box27686_9_gram873 box27686_9_gram878
theorem box27686_9_gram872_checked : box27686_9_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram871_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram872_run box27686_9_gram872_left_eq box27686_9_gram872_right_eq box27686_9_gram873_checked box27686_9_gram878_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
