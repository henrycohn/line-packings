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
private def box27686_29_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram402_left.bind (run row27686Orientation.signs 5 0xa341a9319143a4714371))).map Grid.toRows)
private def box27686_29_gram403_run0 : Option (Grid 12) := box27686_29_gram403_run0Rows.map Grid.ofRows
private theorem box27686_29_gram403_run0_eq : (box27686_29_gram402_left.bind (run row27686Orientation.signs 5 0xa341a9319143a4714371)) = box27686_29_gram403_run0 := by decide +kernel

private theorem box27686_29_gram403_run : box27686_29_gram402_left.bind (run row27686Orientation.signs 5 0xa341a9319143a4714371) = box27686_29_gram403_run0 :=
  box27686_29_gram403_run0_eq

private def box27686_29_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram403_run0 0 0 3 7 (-13858654528021) false).map Grid.toRows)
private def box27686_29_gram403_left : Option (Grid 12) := box27686_29_gram403_leftRows.map Grid.ofRows
private theorem box27686_29_gram403_left_eq : splitChild? row27686Orientation.signs box27686_29_gram403_run0 0 0 3 7 (-13858654528021) false = box27686_29_gram403_left := by decide +kernel

private def box27686_29_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram403_run0 0 0 3 7 (-13858654528021) true).map Grid.toRows)
private def box27686_29_gram403_right : Option (Grid 12) := box27686_29_gram403_rightRows.map Grid.ofRows
private theorem box27686_29_gram403_right_eq : splitChild? row27686Orientation.signs box27686_29_gram403_run0 0 0 3 7 (-13858654528021) true = box27686_29_gram403_right := by decide +kernel

private def box27686_29_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram403_left.bind (run row27686Orientation.signs 6 0x9140403187a3914343717031))).map Grid.toRows)
private def box27686_29_gram404_run0 : Option (Grid 12) := box27686_29_gram404_run0Rows.map Grid.ofRows
private theorem box27686_29_gram404_run0_eq : (box27686_29_gram403_left.bind (run row27686Orientation.signs 6 0x9140403187a3914343717031)) = box27686_29_gram404_run0 := by decide +kernel

private theorem box27686_29_gram404_run : box27686_29_gram403_left.bind (run row27686Orientation.signs 6 0x9140403187a3914343717031) = box27686_29_gram404_run0 :=
  box27686_29_gram404_run0_eq

private def box27686_29_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram404_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram404_left : Option (Grid 12) := box27686_29_gram404_leftRows.map Grid.ofRows
private theorem box27686_29_gram404_left_eq : splitChild? row27686Orientation.signs box27686_29_gram404_run0 0 0 1 10 (108078129635756) false = box27686_29_gram404_left := by decide +kernel

private def box27686_29_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram404_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram404_right : Option (Grid 12) := box27686_29_gram404_rightRows.map Grid.ofRows
private theorem box27686_29_gram404_right_eq : splitChild? row27686Orientation.signs box27686_29_gram404_run0 0 0 1 10 (108078129635756) true = box27686_29_gram404_right := by decide +kernel

private def box27686_29_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram404_left.bind (run row27686Orientation.signs 32 0xa1848174849387a184a14391a481a4717194917497839173817387a1874184939783817387a1874198408493817387a184a18471981084738173807387a1a471))).map Grid.toRows)
private def box27686_29_gram405_run0 : Option (Grid 12) := box27686_29_gram405_run0Rows.map Grid.ofRows
private theorem box27686_29_gram405_run0_eq : (box27686_29_gram404_left.bind (run row27686Orientation.signs 32 0xa1848174849387a184a14391a481a4717194917497839173817387a1874184939783817387a1874198408493817387a184a18471981084738173807387a1a471)) = box27686_29_gram405_run0 := by decide +kernel

private theorem box27686_29_gram405_run : box27686_29_gram404_left.bind (run row27686Orientation.signs 32 0xa1848174849387a184a14391a481a4717194917497839173817387a1874184939783817387a1874198408493817387a184a18471981084738173807387a1a471) = box27686_29_gram405_run0 :=
  box27686_29_gram405_run0_eq

def box27686_29_gram405 : Tree 12 := .close 32 0xa1848174849387a184a14391a481a4717194917497839173817387a1874184939783817387a1874198408493817387a184a18471981084738173807387a1a471
private theorem box27686_29_gram405_checked : box27686_29_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram404_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram405_run (by decide +kernel)

private theorem box27686_29_gram406_run : box27686_29_gram404_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram404_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram404_right

private def box27686_29_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram404_right 0 0 1 7 (-108078129635757) false).map Grid.toRows)
private def box27686_29_gram406_left : Option (Grid 12) := box27686_29_gram406_leftRows.map Grid.ofRows
private theorem box27686_29_gram406_left_eq : splitChild? row27686Orientation.signs box27686_29_gram404_right 0 0 1 7 (-108078129635757) false = box27686_29_gram406_left := by decide +kernel

private def box27686_29_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram404_right 0 0 1 7 (-108078129635757) true).map Grid.toRows)
private def box27686_29_gram406_right : Option (Grid 12) := box27686_29_gram406_rightRows.map Grid.ofRows
private theorem box27686_29_gram406_right_eq : splitChild? row27686Orientation.signs box27686_29_gram404_right 0 0 1 7 (-108078129635757) true = box27686_29_gram406_right := by decide +kernel

private def box27686_29_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram406_left.bind (run row27686Orientation.signs 16 0x40a884a780a7a09487938493a98380739871974087a3a073a471a37197417031))).map Grid.toRows)
private def box27686_29_gram407_run0 : Option (Grid 12) := box27686_29_gram407_run0Rows.map Grid.ofRows
private theorem box27686_29_gram407_run0_eq : (box27686_29_gram406_left.bind (run row27686Orientation.signs 16 0x40a884a780a7a09487938493a98380739871974087a3a073a471a37197417031)) = box27686_29_gram407_run0 := by decide +kernel

private theorem box27686_29_gram407_run : box27686_29_gram406_left.bind (run row27686Orientation.signs 16 0x40a884a780a7a09487938493a98380739871974087a3a073a471a37197417031) = box27686_29_gram407_run0 :=
  box27686_29_gram407_run0_eq

def box27686_29_gram407 : Tree 12 := .close 16 0x40a884a780a7a09487938493a98380739871974087a3a073a471a37197417031
private theorem box27686_29_gram407_checked : box27686_29_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram406_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram407_run (by decide +kernel)

private def box27686_29_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram406_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b398b198b785b794917497839873b573857387a1b78185718741b198b193817384719740b398b7948793849397839873527391739871537140313270974087a375a1a371437197417031))).map Grid.toRows)
private def box27686_29_gram408_run0 : Option (Grid 12) := box27686_29_gram408_run0Rows.map Grid.ofRows
private theorem box27686_29_gram408_run0_eq : (box27686_29_gram406_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b398b198b785b794917497839873b573857387a1b78185718741b198b193817384719740b398b7948793849397839873527391739871537140313270974087a375a1a371437197417031)) = box27686_29_gram408_run0 := by decide +kernel

private def box27686_29_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram408_run0.bind (run row27686Orientation.signs 11 0x52b6b265b573b273b753b781b398b198b785b7949174))).map Grid.toRows)
private def box27686_29_gram408_run32 : Option (Grid 12) := box27686_29_gram408_run32Rows.map Grid.ofRows
private theorem box27686_29_gram408_run32_eq : (box27686_29_gram408_run0.bind (run row27686Orientation.signs 11 0x52b6b265b573b273b753b781b398b198b785b7949174)) = box27686_29_gram408_run32 := by decide +kernel

private theorem box27686_29_gram408_run : box27686_29_gram406_right.bind (run row27686Orientation.signs 43 0x52b6b265b573b273b753b781b398b198b785b794917497839873b573857387a1b78185718741b198b193817384719740b398b7948793849397839873527391739871537140313270974087a375a1a371437197417031) = box27686_29_gram408_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b265b573b273b753b781b398b198b785b794917497839873b573857387a1b78185718741b198b193817384719740b398b7948793849397839873527391739871537140313270974087a375a1a371437197417031 box27686_29_gram408_run0_eq (box27686_29_gram408_run32_eq)

def box27686_29_gram408 : Tree 12 := .close 43 0x52b6b265b573b273b753b781b398b198b785b794917497839873b573857387a1b78185718741b198b193817384719740b398b7948793849397839873527391739871537140313270974087a375a1a371437197417031
private theorem box27686_29_gram408_checked : box27686_29_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram406_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram408_run (by decide +kernel)

def box27686_29_gram406 : Tree 12 := .split 0 0x0 1 7 (-108078129635757) box27686_29_gram407 box27686_29_gram408
private theorem box27686_29_gram406_checked : box27686_29_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram404_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram406_run box27686_29_gram406_left_eq box27686_29_gram406_right_eq box27686_29_gram407_checked box27686_29_gram408_checked

def box27686_29_gram404 : Tree 12 := .split 6 0x9140403187a3914343717031 1 10 (108078129635756) box27686_29_gram405 box27686_29_gram406
private theorem box27686_29_gram404_checked : box27686_29_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram403_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram404_run box27686_29_gram404_left_eq box27686_29_gram404_right_eq box27686_29_gram405_checked box27686_29_gram406_checked

private def box27686_29_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram403_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_29_gram409_run0 : Option (Grid 12) := box27686_29_gram409_run0Rows.map Grid.ofRows
private theorem box27686_29_gram409_run0_eq : (box27686_29_gram403_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_29_gram409_run0 := by decide +kernel

private theorem box27686_29_gram409_run : box27686_29_gram403_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_29_gram409_run0 :=
  box27686_29_gram409_run0_eq

private def box27686_29_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram409_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram409_left : Option (Grid 12) := box27686_29_gram409_leftRows.map Grid.ofRows
private theorem box27686_29_gram409_left_eq : splitChild? row27686Orientation.signs box27686_29_gram409_run0 0 0 1 10 (108078129635756) false = box27686_29_gram409_left := by decide +kernel

private def box27686_29_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram409_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram409_right : Option (Grid 12) := box27686_29_gram409_rightRows.map Grid.ofRows
private theorem box27686_29_gram409_right_eq : splitChild? row27686Orientation.signs box27686_29_gram409_run0 0 0 1 10 (108078129635756) true = box27686_29_gram409_right := by decide +kernel

private def box27686_29_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram409_left.bind (run row27686Orientation.signs 22 0x91749783917387a1819098109174978390839873807387a18091973191749783817387a198108173807387a1))).map Grid.toRows)
private def box27686_29_gram410_run0 : Option (Grid 12) := box27686_29_gram410_run0Rows.map Grid.ofRows
private theorem box27686_29_gram410_run0_eq : (box27686_29_gram409_left.bind (run row27686Orientation.signs 22 0x91749783917387a1819098109174978390839873807387a18091973191749783817387a198108173807387a1)) = box27686_29_gram410_run0 := by decide +kernel

private theorem box27686_29_gram410_run : box27686_29_gram409_left.bind (run row27686Orientation.signs 22 0x91749783917387a1819098109174978390839873807387a18091973191749783817387a198108173807387a1) = box27686_29_gram410_run0 :=
  box27686_29_gram410_run0_eq

def box27686_29_gram410 : Tree 12 := .close 22 0x91749783917387a1819098109174978390839873807387a18091973191749783817387a198108173807387a1
private theorem box27686_29_gram410_checked : box27686_29_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram409_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram410_run (by decide +kernel)

private def box27686_29_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram409_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_29_gram411_run0 : Option (Grid 12) := box27686_29_gram411_run0Rows.map Grid.ofRows
private theorem box27686_29_gram411_run0_eq : (box27686_29_gram409_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_29_gram411_run0 := by decide +kernel

private theorem box27686_29_gram411_run : box27686_29_gram409_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_29_gram411_run0 :=
  box27686_29_gram411_run0_eq

private def box27686_29_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram411_run0 0 0 1 7 (-108078129635757) false).map Grid.toRows)
private def box27686_29_gram411_left : Option (Grid 12) := box27686_29_gram411_leftRows.map Grid.ofRows
private theorem box27686_29_gram411_left_eq : splitChild? row27686Orientation.signs box27686_29_gram411_run0 0 0 1 7 (-108078129635757) false = box27686_29_gram411_left := by decide +kernel

private def box27686_29_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram411_run0 0 0 1 7 (-108078129635757) true).map Grid.toRows)
private def box27686_29_gram411_right : Option (Grid 12) := box27686_29_gram411_rightRows.map Grid.ofRows
private theorem box27686_29_gram411_right_eq : splitChild? row27686Orientation.signs box27686_29_gram411_run0 0 0 1 7 (-108078129635757) true = box27686_29_gram411_right := by decide +kernel

private def box27686_29_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram411_left.bind (run row27686Orientation.signs 24 0x80a7a09490a38793a9839873807398717051a341a0414031a940974087a3a073507375a1a471a3715371437197417031))).map Grid.toRows)
private def box27686_29_gram412_run0 : Option (Grid 12) := box27686_29_gram412_run0Rows.map Grid.ofRows
private theorem box27686_29_gram412_run0_eq : (box27686_29_gram411_left.bind (run row27686Orientation.signs 24 0x80a7a09490a38793a9839873807398717051a341a0414031a940974087a3a073507375a1a471a3715371437197417031)) = box27686_29_gram412_run0 := by decide +kernel

private theorem box27686_29_gram412_run : box27686_29_gram411_left.bind (run row27686Orientation.signs 24 0x80a7a09490a38793a9839873807398717051a341a0414031a940974087a3a073507375a1a471a3715371437197417031) = box27686_29_gram412_run0 :=
  box27686_29_gram412_run0_eq

def box27686_29_gram412 : Tree 12 := .close 24 0x80a7a09490a38793a9839873807398717051a341a0414031a940974087a3a073507375a1a471a3715371437197417031
private theorem box27686_29_gram412_checked : box27686_29_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram411_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram412_run (by decide +kernel)

private def box27686_29_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram411_right.bind (run row27686Orientation.signs 32 0x93a8a3878793987387a19741a940a0949174a98397839173817397a187a18741a341a490a094917490a38493a98397839173817384718741a940984097a387a38493a98381738471a341a0414031a940981087a380a38473a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_29_gram413_run0 : Option (Grid 12) := box27686_29_gram413_run0Rows.map Grid.ofRows
private theorem box27686_29_gram413_run0_eq : (box27686_29_gram411_right.bind (run row27686Orientation.signs 32 0x93a8a3878793987387a19741a940a0949174a98397839173817397a187a18741a341a490a094917490a38493a98397839173817384718741a940984097a387a38493a98381738471a341a0414031a940981087a380a38473a07380739143a471a37143717031)) = box27686_29_gram413_run0 := by decide +kernel

private def box27686_29_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram413_run0.bind (run row27686Orientation.signs 19 0x93a8a3878793987387a19741a940a0949174a98397839173817397a187a18741a341a490a094))).map Grid.toRows)
private def box27686_29_gram413_run32 : Option (Grid 12) := box27686_29_gram413_run32Rows.map Grid.ofRows
private theorem box27686_29_gram413_run32_eq : (box27686_29_gram413_run0.bind (run row27686Orientation.signs 19 0x93a8a3878793987387a19741a940a0949174a98397839173817397a187a18741a341a490a094)) = box27686_29_gram413_run32 := by decide +kernel

private theorem box27686_29_gram413_run : box27686_29_gram411_right.bind (run row27686Orientation.signs 51 0x93a8a3878793987387a19741a940a0949174a98397839173817397a187a18741a341a490a094917490a38493a98397839173817384718741a940984097a387a38493a98381738471a341a0414031a940981087a380a38473a07380739143a471a37143717031) = box27686_29_gram413_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x93a8a3878793987387a19741a940a0949174a98397839173817397a187a18741a341a490a094917490a38493a98397839173817384718741a940984097a387a38493a98381738471a341a0414031a940981087a380a38473a07380739143a471a37143717031 box27686_29_gram413_run0_eq (box27686_29_gram413_run32_eq)

def box27686_29_gram413 : Tree 12 := .close 51 0x93a8a3878793987387a19741a940a0949174a98397839173817397a187a18741a341a490a094917490a38493a98397839173817384718741a940984097a387a38493a98381738471a341a0414031a940981087a380a38473a07380739143a471a37143717031
private theorem box27686_29_gram413_checked : box27686_29_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram411_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram413_run (by decide +kernel)

def box27686_29_gram411 : Tree 12 := .split 1 0x75a1 1 7 (-108078129635757) box27686_29_gram412 box27686_29_gram413
private theorem box27686_29_gram411_checked : box27686_29_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram409_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram411_run box27686_29_gram411_left_eq box27686_29_gram411_right_eq box27686_29_gram412_checked box27686_29_gram413_checked

def box27686_29_gram409 : Tree 12 := .split 3 0x87a3a3717031 1 10 (108078129635756) box27686_29_gram410 box27686_29_gram411
private theorem box27686_29_gram409_checked : box27686_29_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram403_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram409_run box27686_29_gram409_left_eq box27686_29_gram409_right_eq box27686_29_gram410_checked box27686_29_gram411_checked

def box27686_29_gram403 : Tree 12 := .split 5 0xa341a9319143a4714371 3 7 (-13858654528021) box27686_29_gram404 box27686_29_gram409
theorem box27686_29_gram403_checked : box27686_29_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram402_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram403_run box27686_29_gram403_left_eq box27686_29_gram403_right_eq box27686_29_gram404_checked box27686_29_gram409_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
