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
private def box27686_29_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram172_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_29_gram204_run0 : Option (Grid 12) := box27686_29_gram204_run0Rows.map Grid.ofRows
private theorem box27686_29_gram204_run0_eq : (box27686_29_gram172_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_29_gram204_run0 := by decide +kernel

private theorem box27686_29_gram204_run : box27686_29_gram172_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_29_gram204_run0 :=
  box27686_29_gram204_run0_eq

private def box27686_29_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram204_run0 0 0 1 7 (-139518174666795) false).map Grid.toRows)
private def box27686_29_gram204_left : Option (Grid 12) := box27686_29_gram204_leftRows.map Grid.ofRows
private theorem box27686_29_gram204_left_eq : splitChild? row27686Orientation.signs box27686_29_gram204_run0 0 0 1 7 (-139518174666795) false = box27686_29_gram204_left := by decide +kernel

private def box27686_29_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram204_run0 0 0 1 7 (-139518174666795) true).map Grid.toRows)
private def box27686_29_gram204_right : Option (Grid 12) := box27686_29_gram204_rightRows.map Grid.ofRows
private theorem box27686_29_gram204_right_eq : splitChild? row27686Orientation.signs box27686_29_gram204_run0 0 0 1 7 (-139518174666795) true = box27686_29_gram204_right := by decide +kernel

private def box27686_29_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram204_left.bind (run row27686Orientation.signs 14 0x907387939870974087a380a3a341a04140319574a471437197417031))).map Grid.toRows)
private def box27686_29_gram205_run0 : Option (Grid 12) := box27686_29_gram205_run0Rows.map Grid.ofRows
private theorem box27686_29_gram205_run0_eq : (box27686_29_gram204_left.bind (run row27686Orientation.signs 14 0x907387939870974087a380a3a341a04140319574a471437197417031)) = box27686_29_gram205_run0 := by decide +kernel

private theorem box27686_29_gram205_run : box27686_29_gram204_left.bind (run row27686Orientation.signs 14 0x907387939870974087a380a3a341a04140319574a471437197417031) = box27686_29_gram205_run0 :=
  box27686_29_gram205_run0_eq

private def box27686_29_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram205_run0 0 0 3 7 (-13858654528021) false).map Grid.toRows)
private def box27686_29_gram205_left : Option (Grid 12) := box27686_29_gram205_leftRows.map Grid.ofRows
private theorem box27686_29_gram205_left_eq : splitChild? row27686Orientation.signs box27686_29_gram205_run0 0 0 3 7 (-13858654528021) false = box27686_29_gram205_left := by decide +kernel

private def box27686_29_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram205_run0 0 0 3 7 (-13858654528021) true).map Grid.toRows)
private def box27686_29_gram205_right : Option (Grid 12) := box27686_29_gram205_rightRows.map Grid.ofRows
private theorem box27686_29_gram205_right_eq : splitChild? row27686Orientation.signs box27686_29_gram205_run0 0 0 3 7 (-13858654528021) true = box27686_29_gram205_right := by decide +kernel

private def box27686_29_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram205_left.bind (run row27686Orientation.signs 16 0x90738073987097408793917340319870974087a3879390738073507343717031))).map Grid.toRows)
private def box27686_29_gram206_run0 : Option (Grid 12) := box27686_29_gram206_run0Rows.map Grid.ofRows
private theorem box27686_29_gram206_run0_eq : (box27686_29_gram205_left.bind (run row27686Orientation.signs 16 0x90738073987097408793917340319870974087a3879390738073507343717031)) = box27686_29_gram206_run0 := by decide +kernel

private theorem box27686_29_gram206_run : box27686_29_gram205_left.bind (run row27686Orientation.signs 16 0x90738073987097408793917340319870974087a3879390738073507343717031) = box27686_29_gram206_run0 :=
  box27686_29_gram206_run0_eq

private def box27686_29_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram206_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram206_left : Option (Grid 12) := box27686_29_gram206_leftRows.map Grid.ofRows
private theorem box27686_29_gram206_left_eq : splitChild? row27686Orientation.signs box27686_29_gram206_run0 0 0 1 10 (153078703905422) false = box27686_29_gram206_left := by decide +kernel

private def box27686_29_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram206_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram206_right : Option (Grid 12) := box27686_29_gram206_rightRows.map Grid.ofRows
private theorem box27686_29_gram206_right_eq : splitChild? row27686Orientation.signs box27686_29_gram206_run0 0 0 1 10 (153078703905422) true = box27686_29_gram206_right := by decide +kernel

private def box27686_29_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram206_left.bind (run row27686Orientation.signs 10 0x9873b39887a39873a341a04187a3a471a051a341))).map Grid.toRows)
private def box27686_29_gram207_run0 : Option (Grid 12) := box27686_29_gram207_run0Rows.map Grid.ofRows
private theorem box27686_29_gram207_run0_eq : (box27686_29_gram206_left.bind (run row27686Orientation.signs 10 0x9873b39887a39873a341a04187a3a471a051a341)) = box27686_29_gram207_run0 := by decide +kernel

private theorem box27686_29_gram207_run : box27686_29_gram206_left.bind (run row27686Orientation.signs 10 0x9873b39887a39873a341a04187a3a471a051a341) = box27686_29_gram207_run0 :=
  box27686_29_gram207_run0_eq

private def box27686_29_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram207_run0 0 0 1 7 (-149613125398606) false).map Grid.toRows)
private def box27686_29_gram207_left : Option (Grid 12) := box27686_29_gram207_leftRows.map Grid.ofRows
private theorem box27686_29_gram207_left_eq : splitChild? row27686Orientation.signs box27686_29_gram207_run0 0 0 1 7 (-149613125398606) false = box27686_29_gram207_left := by decide +kernel

private def box27686_29_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram207_run0 0 0 1 7 (-149613125398606) true).map Grid.toRows)
private def box27686_29_gram207_right : Option (Grid 12) := box27686_29_gram207_rightRows.map Grid.ofRows
private theorem box27686_29_gram207_right_eq : splitChild? row27686Orientation.signs box27686_29_gram207_run0 0 0 1 7 (-149613125398606) true = box27686_29_gram207_right := by decide +kernel

private def box27686_29_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram207_left.bind (run row27686Orientation.signs 17 0xa9b8ba81a940b198b1939873917381739073a0414031974087a3a471a37143717031))).map Grid.toRows)
private def box27686_29_gram208_run0 : Option (Grid 12) := box27686_29_gram208_run0Rows.map Grid.ofRows
private theorem box27686_29_gram208_run0_eq : (box27686_29_gram207_left.bind (run row27686Orientation.signs 17 0xa9b8ba81a940b198b1939873917381739073a0414031974087a3a471a37143717031)) = box27686_29_gram208_run0 := by decide +kernel

private theorem box27686_29_gram208_run : box27686_29_gram207_left.bind (run row27686Orientation.signs 17 0xa9b8ba81a940b198b1939873917381739073a0414031974087a3a471a37143717031) = box27686_29_gram208_run0 :=
  box27686_29_gram208_run0_eq

def box27686_29_gram208 : Tree 12 := .close 17 0xa9b8ba81a940b198b1939873917381739073a0414031974087a3a471a37143717031
private theorem box27686_29_gram208_checked : box27686_29_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram207_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram208_run (by decide +kernel)

private def box27686_29_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram207_right.bind (run row27686Orientation.signs 32 0xb19797b5b1a591a4917497a3b783ba73b5739573b753b781a34197a0a490a9409740b3a940a9a9b8b7a8b19887939873b57391738173ba81b7815371a9409740b7a8b19887a3b19391738173907375a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram209_run0 : Option (Grid 12) := box27686_29_gram209_run0Rows.map Grid.ofRows
private theorem box27686_29_gram209_run0_eq : (box27686_29_gram207_right.bind (run row27686Orientation.signs 32 0xb19797b5b1a591a4917497a3b783ba73b5739573b753b781a34197a0a490a9409740b3a940a9a9b8b7a8b19887939873b57391738173ba81b7815371a9409740b7a8b19887a3b19391738173907375a1a471a3717031)) = box27686_29_gram209_run0 := by decide +kernel

private def box27686_29_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram209_run0.bind (run row27686Orientation.signs 11 0xb19797b5b1a591a4917497a3b783ba73b5739573b753))).map Grid.toRows)
private def box27686_29_gram209_run32 : Option (Grid 12) := box27686_29_gram209_run32Rows.map Grid.ofRows
private theorem box27686_29_gram209_run32_eq : (box27686_29_gram209_run0.bind (run row27686Orientation.signs 11 0xb19797b5b1a591a4917497a3b783ba73b5739573b753)) = box27686_29_gram209_run32 := by decide +kernel

private theorem box27686_29_gram209_run : box27686_29_gram207_right.bind (run row27686Orientation.signs 43 0xb19797b5b1a591a4917497a3b783ba73b5739573b753b781a34197a0a490a9409740b3a940a9a9b8b7a8b19887939873b57391738173ba81b7815371a9409740b7a8b19887a3b19391738173907375a1a471a3717031) = box27686_29_gram209_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb19797b5b1a591a4917497a3b783ba73b5739573b753b781a34197a0a490a9409740b3a940a9a9b8b7a8b19887939873b57391738173ba81b7815371a9409740b7a8b19887a3b19391738173907375a1a471a3717031 box27686_29_gram209_run0_eq (box27686_29_gram209_run32_eq)

def box27686_29_gram209 : Tree 12 := .close 43 0xb19797b5b1a591a4917497a3b783ba73b5739573b753b781a34197a0a490a9409740b3a940a9a9b8b7a8b19887939873b57391738173ba81b7815371a9409740b7a8b19887a3b19391738173907375a1a471a3717031
private theorem box27686_29_gram209_checked : box27686_29_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram207_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram209_run (by decide +kernel)

def box27686_29_gram207 : Tree 12 := .split 10 0x9873b39887a39873a341a04187a3a471a051a341 1 7 (-149613125398606) box27686_29_gram208 box27686_29_gram209
private theorem box27686_29_gram207_checked : box27686_29_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram206_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram207_run box27686_29_gram207_left_eq box27686_29_gram207_right_eq box27686_29_gram208_checked box27686_29_gram209_checked

private def box27686_29_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram206_right.bind (run row27686Orientation.signs 32 0x803181b9b1a5917497a380a3b5739173a34197a0a490b3a9a9b8b7a8b783ba81b398b198b19398738173a940b39887a39873a341a04187a375a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram210_run0 : Option (Grid 12) := box27686_29_gram210_run0Rows.map Grid.ofRows
private theorem box27686_29_gram210_run0_eq : (box27686_29_gram206_right.bind (run row27686Orientation.signs 32 0x803181b9b1a5917497a380a3b5739173a34197a0a490b3a9a9b8b7a8b783ba81b398b198b19398738173a940b39887a39873a341a04187a375a1a471a051a341)) = box27686_29_gram210_run0 := by decide +kernel

private theorem box27686_29_gram210_run : box27686_29_gram206_right.bind (run row27686Orientation.signs 32 0x803181b9b1a5917497a380a3b5739173a34197a0a490b3a9a9b8b7a8b783ba81b398b198b19398738173a940b39887a39873a341a04187a375a1a471a051a341) = box27686_29_gram210_run0 :=
  box27686_29_gram210_run0_eq

def box27686_29_gram210 : Tree 12 := .close 32 0x803181b9b1a5917497a380a3b5739173a34197a0a490b3a9a9b8b7a8b783ba81b398b198b19398738173a940b39887a39873a341a04187a375a1a471a051a341
private theorem box27686_29_gram210_checked : box27686_29_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram206_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram210_run (by decide +kernel)

def box27686_29_gram206 : Tree 12 := .split 16 0x90738073987097408793917340319870974087a3879390738073507343717031 1 10 (153078703905422) box27686_29_gram207 box27686_29_gram210
private theorem box27686_29_gram206_checked : box27686_29_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram205_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram206_run box27686_29_gram206_left_eq box27686_29_gram206_right_eq box27686_29_gram207_checked box27686_29_gram210_checked

private def box27686_29_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram205_right.bind (run row27686Orientation.signs 13 0x8793917390739870974087a38793907380735073753170319870))).map Grid.toRows)
private def box27686_29_gram211_run0 : Option (Grid 12) := box27686_29_gram211_run0Rows.map Grid.ofRows
private theorem box27686_29_gram211_run0_eq : (box27686_29_gram205_right.bind (run row27686Orientation.signs 13 0x8793917390739870974087a38793907380735073753170319870)) = box27686_29_gram211_run0 := by decide +kernel

private theorem box27686_29_gram211_run : box27686_29_gram205_right.bind (run row27686Orientation.signs 13 0x8793917390739870974087a38793907380735073753170319870) = box27686_29_gram211_run0 :=
  box27686_29_gram211_run0_eq

private def box27686_29_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram211_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram211_left : Option (Grid 12) := box27686_29_gram211_leftRows.map Grid.ofRows
private theorem box27686_29_gram211_left_eq : splitChild? row27686Orientation.signs box27686_29_gram211_run0 0 0 1 10 (153078703905422) false = box27686_29_gram211_left := by decide +kernel

private def box27686_29_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram211_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram211_right : Option (Grid 12) := box27686_29_gram211_rightRows.map Grid.ofRows
private theorem box27686_29_gram211_right_eq : splitChild? row27686Orientation.signs box27686_29_gram211_run0 0 0 1 10 (153078703905422) true = box27686_29_gram211_right := by decide +kernel

private def box27686_29_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram211_left.bind (run row27686Orientation.signs 5 0xb398987387a3a051a341))).map Grid.toRows)
private def box27686_29_gram212_run0 : Option (Grid 12) := box27686_29_gram212_run0Rows.map Grid.ofRows
private theorem box27686_29_gram212_run0_eq : (box27686_29_gram211_left.bind (run row27686Orientation.signs 5 0xb398987387a3a051a341)) = box27686_29_gram212_run0 := by decide +kernel

private theorem box27686_29_gram212_run : box27686_29_gram211_left.bind (run row27686Orientation.signs 5 0xb398987387a3a051a341) = box27686_29_gram212_run0 :=
  box27686_29_gram212_run0_eq

private def box27686_29_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram212_run0 0 0 1 7 (-149613125398606) false).map Grid.toRows)
private def box27686_29_gram212_left : Option (Grid 12) := box27686_29_gram212_leftRows.map Grid.ofRows
private theorem box27686_29_gram212_left_eq : splitChild? row27686Orientation.signs box27686_29_gram212_run0 0 0 1 7 (-149613125398606) false = box27686_29_gram212_left := by decide +kernel

private def box27686_29_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram212_run0 0 0 1 7 (-149613125398606) true).map Grid.toRows)
private def box27686_29_gram212_right : Option (Grid 12) := box27686_29_gram212_rightRows.map Grid.ofRows
private theorem box27686_29_gram212_right_eq : splitChild? row27686Orientation.signs box27686_29_gram212_run0 0 0 1 7 (-149613125398606) true = box27686_29_gram212_right := by decide +kernel

private def box27686_29_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram212_left.bind (run row27686Orientation.signs 16 0xa9b8ba81a940b198b193819398739173a0414031974087a3a471a37143717031))).map Grid.toRows)
private def box27686_29_gram213_run0 : Option (Grid 12) := box27686_29_gram213_run0Rows.map Grid.ofRows
private theorem box27686_29_gram213_run0_eq : (box27686_29_gram212_left.bind (run row27686Orientation.signs 16 0xa9b8ba81a940b198b193819398739173a0414031974087a3a471a37143717031)) = box27686_29_gram213_run0 := by decide +kernel

private theorem box27686_29_gram213_run : box27686_29_gram212_left.bind (run row27686Orientation.signs 16 0xa9b8ba81a940b198b193819398739173a0414031974087a3a471a37143717031) = box27686_29_gram213_run0 :=
  box27686_29_gram213_run0_eq

def box27686_29_gram213 : Tree 12 := .close 16 0xa9b8ba81a940b198b193819398739173a0414031974087a3a471a37143717031
private theorem box27686_29_gram213_checked : box27686_29_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram212_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram213_run (by decide +kernel)

private def box27686_29_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram212_right.bind (run row27686Orientation.signs 16 0x40a9a9b8ba81a940b198b193987391738173974087a3a0414031a471a3714371))).map Grid.toRows)
private def box27686_29_gram214_run0 : Option (Grid 12) := box27686_29_gram214_run0Rows.map Grid.ofRows
private theorem box27686_29_gram214_run0_eq : (box27686_29_gram212_right.bind (run row27686Orientation.signs 16 0x40a9a9b8ba81a940b198b193987391738173974087a3a0414031a471a3714371)) = box27686_29_gram214_run0 := by decide +kernel

private theorem box27686_29_gram214_run : box27686_29_gram212_right.bind (run row27686Orientation.signs 16 0x40a9a9b8ba81a940b198b193987391738173974087a3a0414031a471a3714371) = box27686_29_gram214_run0 :=
  box27686_29_gram214_run0_eq

def box27686_29_gram214 : Tree 12 := .close 16 0x40a9a9b8ba81a940b198b193987391738173974087a3a0414031a471a3714371
private theorem box27686_29_gram214_checked : box27686_29_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram212_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram214_run (by decide +kernel)

def box27686_29_gram212 : Tree 12 := .split 5 0xb398987387a3a051a341 1 7 (-149613125398606) box27686_29_gram213 box27686_29_gram214
private theorem box27686_29_gram212_checked : box27686_29_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram211_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram212_run box27686_29_gram212_left_eq box27686_29_gram212_right_eq box27686_29_gram213_checked box27686_29_gram214_checked

private def box27686_29_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram211_right.bind (run row27686Orientation.signs 32 0x987398b19731b197b1a5917497a387a38193b783b5739173a34197a0a490b3a9a9b8b7a8b783ba81b3a9a9b8b198b193ba73b7a8b398b7839873ba81b39887a3b19381939873a351a940b39891a587a3987395735371a341a041a94087a375a1a471a051a341a041))).map Grid.toRows)
private def box27686_29_gram215_run0 : Option (Grid 12) := box27686_29_gram215_run0Rows.map Grid.ofRows
private theorem box27686_29_gram215_run0_eq : (box27686_29_gram211_right.bind (run row27686Orientation.signs 32 0x987398b19731b197b1a5917497a387a38193b783b5739173a34197a0a490b3a9a9b8b7a8b783ba81b3a9a9b8b198b193ba73b7a8b398b7839873ba81b39887a3b19381939873a351a940b39891a587a3987395735371a341a041a94087a375a1a471a051a341a041)) = box27686_29_gram215_run0 := by decide +kernel

private def box27686_29_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram215_run0.bind (run row27686Orientation.signs 20 0x987398b19731b197b1a5917497a387a38193b783b5739173a34197a0a490b3a9a9b8b7a8b783ba81))).map Grid.toRows)
private def box27686_29_gram215_run32 : Option (Grid 12) := box27686_29_gram215_run32Rows.map Grid.ofRows
private theorem box27686_29_gram215_run32_eq : (box27686_29_gram215_run0.bind (run row27686Orientation.signs 20 0x987398b19731b197b1a5917497a387a38193b783b5739173a34197a0a490b3a9a9b8b7a8b783ba81)) = box27686_29_gram215_run32 := by decide +kernel

private theorem box27686_29_gram215_run : box27686_29_gram211_right.bind (run row27686Orientation.signs 52 0x987398b19731b197b1a5917497a387a38193b783b5739173a34197a0a490b3a9a9b8b7a8b783ba81b3a9a9b8b198b193ba73b7a8b398b7839873ba81b39887a3b19381939873a351a940b39891a587a3987395735371a341a041a94087a375a1a471a051a341a041) = box27686_29_gram215_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x987398b19731b197b1a5917497a387a38193b783b5739173a34197a0a490b3a9a9b8b7a8b783ba81b3a9a9b8b198b193ba73b7a8b398b7839873ba81b39887a3b19381939873a351a940b39891a587a3987395735371a341a041a94087a375a1a471a051a341a041 box27686_29_gram215_run0_eq (box27686_29_gram215_run32_eq)

def box27686_29_gram215 : Tree 12 := .close 52 0x987398b19731b197b1a5917497a387a38193b783b5739173a34197a0a490b3a9a9b8b7a8b783ba81b3a9a9b8b198b193ba73b7a8b398b7839873ba81b39887a3b19381939873a351a940b39891a587a3987395735371a341a041a94087a375a1a471a051a341a041
private theorem box27686_29_gram215_checked : box27686_29_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram211_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram215_run (by decide +kernel)

def box27686_29_gram211 : Tree 12 := .split 13 0x8793917390739870974087a38793907380735073753170319870 1 10 (153078703905422) box27686_29_gram212 box27686_29_gram215
private theorem box27686_29_gram211_checked : box27686_29_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram205_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram211_run box27686_29_gram211_left_eq box27686_29_gram211_right_eq box27686_29_gram212_checked box27686_29_gram215_checked

def box27686_29_gram205 : Tree 12 := .split 14 0x907387939870974087a380a3a341a04140319574a471437197417031 3 7 (-13858654528021) box27686_29_gram206 box27686_29_gram211
private theorem box27686_29_gram205_checked : box27686_29_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram204_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram205_run box27686_29_gram205_left_eq box27686_29_gram205_right_eq box27686_29_gram206_checked box27686_29_gram211_checked

private def box27686_29_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram204_right.bind (run row27686Orientation.signs 7 0x9740974140319143a47143717031))).map Grid.toRows)
private def box27686_29_gram216_run0 : Option (Grid 12) := box27686_29_gram216_run0Rows.map Grid.ofRows
private theorem box27686_29_gram216_run0_eq : (box27686_29_gram204_right.bind (run row27686Orientation.signs 7 0x9740974140319143a47143717031)) = box27686_29_gram216_run0 := by decide +kernel

private theorem box27686_29_gram216_run : box27686_29_gram204_right.bind (run row27686Orientation.signs 7 0x9740974140319143a47143717031) = box27686_29_gram216_run0 :=
  box27686_29_gram216_run0_eq

private def box27686_29_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram216_run0 0 0 3 7 (-13858654528021) false).map Grid.toRows)
private def box27686_29_gram216_left : Option (Grid 12) := box27686_29_gram216_leftRows.map Grid.ofRows
private theorem box27686_29_gram216_left_eq : splitChild? row27686Orientation.signs box27686_29_gram216_run0 0 0 3 7 (-13858654528021) false = box27686_29_gram216_left := by decide +kernel

private def box27686_29_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram216_run0 0 0 3 7 (-13858654528021) true).map Grid.toRows)
private def box27686_29_gram216_right : Option (Grid 12) := box27686_29_gram216_rightRows.map Grid.ofRows
private theorem box27686_29_gram216_right_eq : splitChild? row27686Orientation.signs box27686_29_gram216_run0 0 0 3 7 (-13858654528021) true = box27686_29_gram216_right := by decide +kernel

private def box27686_29_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram216_left.bind (run row27686Orientation.signs 17 0x847184a787939870974087a380a3907350738091a341a04140319740917343717031))).map Grid.toRows)
private def box27686_29_gram217_run0 : Option (Grid 12) := box27686_29_gram217_run0Rows.map Grid.ofRows
private theorem box27686_29_gram217_run0_eq : (box27686_29_gram216_left.bind (run row27686Orientation.signs 17 0x847184a787939870974087a380a3907350738091a341a04140319740917343717031)) = box27686_29_gram217_run0 := by decide +kernel

private theorem box27686_29_gram217_run : box27686_29_gram216_left.bind (run row27686Orientation.signs 17 0x847184a787939870974087a380a3907350738091a341a04140319740917343717031) = box27686_29_gram217_run0 :=
  box27686_29_gram217_run0_eq

private def box27686_29_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram217_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram217_left : Option (Grid 12) := box27686_29_gram217_leftRows.map Grid.ofRows
private theorem box27686_29_gram217_left_eq : splitChild? row27686Orientation.signs box27686_29_gram217_run0 0 0 1 10 (153078703905422) false = box27686_29_gram217_left := by decide +kernel

private def box27686_29_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram217_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram217_right : Option (Grid 12) := box27686_29_gram217_rightRows.map Grid.ofRows
private theorem box27686_29_gram217_right_eq : splitChild? row27686Orientation.signs box27686_29_gram217_run0 0 0 1 10 (153078703905422) true = box27686_29_gram217_right := by decide +kernel

private def box27686_29_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram217_left.bind (run row27686Orientation.signs 10 0x8793984080a384938471a04187a3a471a051a341))).map Grid.toRows)
private def box27686_29_gram218_run0 : Option (Grid 12) := box27686_29_gram218_run0Rows.map Grid.ofRows
private theorem box27686_29_gram218_run0_eq : (box27686_29_gram217_left.bind (run row27686Orientation.signs 10 0x8793984080a384938471a04187a3a471a051a341)) = box27686_29_gram218_run0 := by decide +kernel

private theorem box27686_29_gram218_run : box27686_29_gram217_left.bind (run row27686Orientation.signs 10 0x8793984080a384938471a04187a3a471a051a341) = box27686_29_gram218_run0 :=
  box27686_29_gram218_run0_eq

private def box27686_29_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram218_run0 0 0 1 7 (-129423223934984) false).map Grid.toRows)
private def box27686_29_gram218_left : Option (Grid 12) := box27686_29_gram218_leftRows.map Grid.ofRows
private theorem box27686_29_gram218_left_eq : splitChild? row27686Orientation.signs box27686_29_gram218_run0 0 0 1 7 (-129423223934984) false = box27686_29_gram218_left := by decide +kernel

private def box27686_29_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram218_run0 0 0 1 7 (-129423223934984) true).map Grid.toRows)
private def box27686_29_gram218_right : Option (Grid 12) := box27686_29_gram218_rightRows.map Grid.ofRows
private theorem box27686_29_gram218_right_eq : splitChild? row27686Orientation.signs box27686_29_gram218_run0 0 0 1 7 (-129423223934984) true = box27686_29_gram218_right := by decide +kernel

private def box27686_29_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram218_left.bind (run row27686Orientation.signs 32 0x75b475b3b793b493b573b75354a1b3a9a9b8b375b783b573ba81a341a490a940b3a9a9b8b7a8b19881739073ba81b1988793b193987391738173a9409740b398987390735371a0414031974087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram219_run0 : Option (Grid 12) := box27686_29_gram219_run0Rows.map Grid.ofRows
private theorem box27686_29_gram219_run0_eq : (box27686_29_gram218_left.bind (run row27686Orientation.signs 32 0x75b475b3b793b493b573b75354a1b3a9a9b8b375b783b573ba81a341a490a940b3a9a9b8b7a8b19881739073ba81b1988793b193987391738173a9409740b398987390735371a0414031974087a375a1a471a37143717031)) = box27686_29_gram219_run0 := by decide +kernel

private def box27686_29_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram219_run0.bind (run row27686Orientation.signs 12 0x75b475b3b793b493b573b75354a1b3a9a9b8b375b783b573))).map Grid.toRows)
private def box27686_29_gram219_run32 : Option (Grid 12) := box27686_29_gram219_run32Rows.map Grid.ofRows
private theorem box27686_29_gram219_run32_eq : (box27686_29_gram219_run0.bind (run row27686Orientation.signs 12 0x75b475b3b793b493b573b75354a1b3a9a9b8b375b783b573)) = box27686_29_gram219_run32 := by decide +kernel

private theorem box27686_29_gram219_run : box27686_29_gram218_left.bind (run row27686Orientation.signs 44 0x75b475b3b793b493b573b75354a1b3a9a9b8b375b783b573ba81a341a490a940b3a9a9b8b7a8b19881739073ba81b1988793b193987391738173a9409740b398987390735371a0414031974087a375a1a471a37143717031) = box27686_29_gram219_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x75b475b3b793b493b573b75354a1b3a9a9b8b375b783b573ba81a341a490a940b3a9a9b8b7a8b19881739073ba81b1988793b193987391738173a9409740b398987390735371a0414031974087a375a1a471a37143717031 box27686_29_gram219_run0_eq (box27686_29_gram219_run32_eq)

def box27686_29_gram219 : Tree 12 := .close 44 0x75b475b3b793b493b573b75354a1b3a9a9b8b375b783b573ba81a341a490a940b3a9a9b8b7a8b19881739073ba81b1988793b193987391738173a9409740b398987390735371a0414031974087a375a1a471a37143717031
private theorem box27686_29_gram219_checked : box27686_29_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram218_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram219_run (by decide +kernel)

private def box27686_29_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram218_right.bind (run row27686Orientation.signs 32 0xba83ba73b791a3b9b3a9a9b8a3b8b7a8b1a5b375ba93b793b193b573a9409140b3a9a9b8b7a8b375ba93b793b37590a3b783b573b3a9a9b8b7a8ba81b781a940b1988793b19398739173817390739740b39887a3879398735371a341a0414031974087a3a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram220_run0 : Option (Grid 12) := box27686_29_gram220_run0Rows.map Grid.ofRows
private theorem box27686_29_gram220_run0_eq : (box27686_29_gram218_right.bind (run row27686Orientation.signs 32 0xba83ba73b791a3b9b3a9a9b8a3b8b7a8b1a5b375ba93b793b193b573a9409140b3a9a9b8b7a8b375ba93b793b37590a3b783b573b3a9a9b8b7a8ba81b781a940b1988793b19398739173817390739740b39887a3879398735371a341a0414031974087a3a073907375a1a471a37143717031)) = box27686_29_gram220_run0 := by decide +kernel

private def box27686_29_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram220_run0.bind (run row27686Orientation.signs 25 0xba83ba73b791a3b9b3a9a9b8a3b8b7a8b1a5b375ba93b793b193b573a9409140b3a9a9b8b7a8b375ba93b793b37590a3b783))).map Grid.toRows)
private def box27686_29_gram220_run32 : Option (Grid 12) := box27686_29_gram220_run32Rows.map Grid.ofRows
private theorem box27686_29_gram220_run32_eq : (box27686_29_gram220_run0.bind (run row27686Orientation.signs 25 0xba83ba73b791a3b9b3a9a9b8a3b8b7a8b1a5b375ba93b793b193b573a9409140b3a9a9b8b7a8b375ba93b793b37590a3b783)) = box27686_29_gram220_run32 := by decide +kernel

private theorem box27686_29_gram220_run : box27686_29_gram218_right.bind (run row27686Orientation.signs 57 0xba83ba73b791a3b9b3a9a9b8a3b8b7a8b1a5b375ba93b793b193b573a9409140b3a9a9b8b7a8b375ba93b793b37590a3b783b573b3a9a9b8b7a8ba81b781a940b1988793b19398739173817390739740b39887a3879398735371a341a0414031974087a3a073907375a1a471a37143717031) = box27686_29_gram220_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xba83ba73b791a3b9b3a9a9b8a3b8b7a8b1a5b375ba93b793b193b573a9409140b3a9a9b8b7a8b375ba93b793b37590a3b783b573b3a9a9b8b7a8ba81b781a940b1988793b19398739173817390739740b39887a3879398735371a341a0414031974087a3a073907375a1a471a37143717031 box27686_29_gram220_run0_eq (box27686_29_gram220_run32_eq)

def box27686_29_gram220 : Tree 12 := .close 57 0xba83ba73b791a3b9b3a9a9b8a3b8b7a8b1a5b375ba93b793b193b573a9409140b3a9a9b8b7a8b375ba93b793b37590a3b783b573b3a9a9b8b7a8ba81b781a940b1988793b19398739173817390739740b39887a3879398735371a341a0414031974087a3a073907375a1a471a37143717031
private theorem box27686_29_gram220_checked : box27686_29_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram218_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram220_run (by decide +kernel)

def box27686_29_gram218 : Tree 12 := .split 10 0x8793984080a384938471a04187a3a471a051a341 1 7 (-129423223934984) box27686_29_gram219 box27686_29_gram220
private theorem box27686_29_gram218_checked : box27686_29_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram217_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram218_run box27686_29_gram218_left_eq box27686_29_gram218_right_eq box27686_29_gram219_checked box27686_29_gram220_checked

private def box27686_29_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram217_right.bind (run row27686Orientation.signs 10 0xb398987387a3a341984080a38493a471a051a041))).map Grid.toRows)
private def box27686_29_gram221_run0 : Option (Grid 12) := box27686_29_gram221_run0Rows.map Grid.ofRows
private theorem box27686_29_gram221_run0_eq : (box27686_29_gram217_right.bind (run row27686Orientation.signs 10 0xb398987387a3a341984080a38493a471a051a041)) = box27686_29_gram221_run0 := by decide +kernel

private theorem box27686_29_gram221_run : box27686_29_gram217_right.bind (run row27686Orientation.signs 10 0xb398987387a3a341984080a38493a471a051a041) = box27686_29_gram221_run0 :=
  box27686_29_gram221_run0_eq

private def box27686_29_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram221_run0 0 0 1 7 (-129423223934984) false).map Grid.toRows)
private def box27686_29_gram221_left : Option (Grid 12) := box27686_29_gram221_leftRows.map Grid.ofRows
private theorem box27686_29_gram221_left_eq : splitChild? row27686Orientation.signs box27686_29_gram221_run0 0 0 1 7 (-129423223934984) false = box27686_29_gram221_left := by decide +kernel

private def box27686_29_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram221_run0 0 0 1 7 (-129423223934984) true).map Grid.toRows)
private def box27686_29_gram221_right : Option (Grid 12) := box27686_29_gram221_rightRows.map Grid.ofRows
private theorem box27686_29_gram221_right_eq : splitChild? row27686Orientation.signs box27686_29_gram221_run0 0 0 1 7 (-129423223934984) true = box27686_29_gram221_right := by decide +kernel

private def box27686_29_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram221_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b19875a38793b1939873917390735371a04140313270974087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram222_run0 : Option (Grid 12) := box27686_29_gram222_run0Rows.map Grid.ofRows
private theorem box27686_29_gram222_run0_eq : (box27686_29_gram221_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b19875a38793b1939873917390735371a04140313270974087a375a1a471a37143717031)) = box27686_29_gram222_run0 := by decide +kernel

private def box27686_29_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram222_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_29_gram222_run32 : Option (Grid 12) := box27686_29_gram222_run32Rows.map Grid.ofRows
private theorem box27686_29_gram222_run32_eq : (box27686_29_gram222_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_29_gram222_run32 := by decide +kernel

private theorem box27686_29_gram222_run : box27686_29_gram221_left.bind (run row27686Orientation.signs 33 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b19875a38793b1939873917390735371a04140313270974087a375a1a471a37143717031) = box27686_29_gram222_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b19875a38793b1939873917390735371a04140313270974087a375a1a471a37143717031 box27686_29_gram222_run0_eq (box27686_29_gram222_run32_eq)

def box27686_29_gram222 : Tree 12 := .close 33 0x52b6b265b573b2735273b753b3a9a9b8b7a8b573ba81b781a940b7a8b398b19875a38793b1939873917390735371a04140313270974087a375a1a471a37143717031
private theorem box27686_29_gram222_checked : box27686_29_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram221_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram222_run (by decide +kernel)

private def box27686_29_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram221_right.bind (run row27686Orientation.signs 32 0x81748493819398b1b1a5b193b5739173b732b375b265917497a3b783b57352738173b781b3a9a9b8b7a887939873ba815371a9409740b398b19887a375a381a390a3b193a983987391735371a341a04140313270a940974087a3a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram223_run0 : Option (Grid 12) := box27686_29_gram223_run0Rows.map Grid.ofRows
private theorem box27686_29_gram223_run0_eq : (box27686_29_gram221_right.bind (run row27686Orientation.signs 32 0x81748493819398b1b1a5b193b5739173b732b375b265917497a3b783b57352738173b781b3a9a9b8b7a887939873ba815371a9409740b398b19887a375a381a390a3b193a983987391735371a341a04140313270a940974087a3a07375a1a471a37143717031)) = box27686_29_gram223_run0 := by decide +kernel

private def box27686_29_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram223_run0.bind (run row27686Orientation.signs 19 0x81748493819398b1b1a5b193b5739173b732b375b265917497a3b783b57352738173b781b3a9))).map Grid.toRows)
private def box27686_29_gram223_run32 : Option (Grid 12) := box27686_29_gram223_run32Rows.map Grid.ofRows
private theorem box27686_29_gram223_run32_eq : (box27686_29_gram223_run0.bind (run row27686Orientation.signs 19 0x81748493819398b1b1a5b193b5739173b732b375b265917497a3b783b57352738173b781b3a9)) = box27686_29_gram223_run32 := by decide +kernel

private theorem box27686_29_gram223_run : box27686_29_gram221_right.bind (run row27686Orientation.signs 51 0x81748493819398b1b1a5b193b5739173b732b375b265917497a3b783b57352738173b781b3a9a9b8b7a887939873ba815371a9409740b398b19887a375a381a390a3b193a983987391735371a341a04140313270a940974087a3a07375a1a471a37143717031) = box27686_29_gram223_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x81748493819398b1b1a5b193b5739173b732b375b265917497a3b783b57352738173b781b3a9a9b8b7a887939873ba815371a9409740b398b19887a375a381a390a3b193a983987391735371a341a04140313270a940974087a3a07375a1a471a37143717031 box27686_29_gram223_run0_eq (box27686_29_gram223_run32_eq)

def box27686_29_gram223 : Tree 12 := .close 51 0x81748493819398b1b1a5b193b5739173b732b375b265917497a3b783b57352738173b781b3a9a9b8b7a887939873ba815371a9409740b398b19887a375a381a390a3b193a983987391735371a341a04140313270a940974087a3a07375a1a471a37143717031
private theorem box27686_29_gram223_checked : box27686_29_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram221_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram223_run (by decide +kernel)

def box27686_29_gram221 : Tree 12 := .split 10 0xb398987387a3a341984080a38493a471a051a041 1 7 (-129423223934984) box27686_29_gram222 box27686_29_gram223
private theorem box27686_29_gram221_checked : box27686_29_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram217_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram221_run box27686_29_gram221_left_eq box27686_29_gram221_right_eq box27686_29_gram222_checked box27686_29_gram223_checked

def box27686_29_gram217 : Tree 12 := .split 17 0x847184a787939870974087a380a3907350738091a341a04140319740917343717031 1 10 (153078703905422) box27686_29_gram218 box27686_29_gram221
private theorem box27686_29_gram217_checked : box27686_29_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram216_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram217_run box27686_29_gram217_left_eq box27686_29_gram217_right_eq box27686_29_gram218_checked box27686_29_gram221_checked

private def box27686_29_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram216_right.bind (run row27686Orientation.signs 4 0x9173974050737031))).map Grid.toRows)
private def box27686_29_gram224_run0 : Option (Grid 12) := box27686_29_gram224_run0Rows.map Grid.ofRows
private theorem box27686_29_gram224_run0_eq : (box27686_29_gram216_right.bind (run row27686Orientation.signs 4 0x9173974050737031)) = box27686_29_gram224_run0 := by decide +kernel

private theorem box27686_29_gram224_run : box27686_29_gram216_right.bind (run row27686Orientation.signs 4 0x9173974050737031) = box27686_29_gram224_run0 :=
  box27686_29_gram224_run0_eq

private def box27686_29_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram224_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram224_left : Option (Grid 12) := box27686_29_gram224_leftRows.map Grid.ofRows
private theorem box27686_29_gram224_left_eq : splitChild? row27686Orientation.signs box27686_29_gram224_run0 0 0 1 10 (153078703905422) false = box27686_29_gram224_left := by decide +kernel

private def box27686_29_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram224_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram224_right : Option (Grid 12) := box27686_29_gram224_rightRows.map Grid.ofRows
private theorem box27686_29_gram224_right_eq : splitChild? row27686Orientation.signs box27686_29_gram224_run0 0 0 1 10 (153078703905422) true = box27686_29_gram224_right := by decide +kernel

private def box27686_29_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram224_left.bind (run row27686Orientation.signs 9 0x84a7879398a3a94087a3a041a471a051a341))).map Grid.toRows)
private def box27686_29_gram225_run0 : Option (Grid 12) := box27686_29_gram225_run0Rows.map Grid.ofRows
private theorem box27686_29_gram225_run0_eq : (box27686_29_gram224_left.bind (run row27686Orientation.signs 9 0x84a7879398a3a94087a3a041a471a051a341)) = box27686_29_gram225_run0 := by decide +kernel

private theorem box27686_29_gram225_run : box27686_29_gram224_left.bind (run row27686Orientation.signs 9 0x84a7879398a3a94087a3a041a471a051a341) = box27686_29_gram225_run0 :=
  box27686_29_gram225_run0_eq

private def box27686_29_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram225_run0 0 0 1 7 (-129423223934984) false).map Grid.toRows)
private def box27686_29_gram225_left : Option (Grid 12) := box27686_29_gram225_leftRows.map Grid.ofRows
private theorem box27686_29_gram225_left_eq : splitChild? row27686Orientation.signs box27686_29_gram225_run0 0 0 1 7 (-129423223934984) false = box27686_29_gram225_left := by decide +kernel

private def box27686_29_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram225_run0 0 0 1 7 (-129423223934984) true).map Grid.toRows)
private def box27686_29_gram225_right : Option (Grid 12) := box27686_29_gram225_rightRows.map Grid.ofRows
private theorem box27686_29_gram225_right_eq : splitChild? row27686Orientation.signs box27686_29_gram225_run0 0 0 1 7 (-129423223934984) true = box27686_29_gram225_right := by decide +kernel

private def box27686_29_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram225_left.bind (run row27686Orientation.signs 32 0x75b4b57475b3b793b493b75354a1a490b3a9a9b8b7a8b375b783ba73b781a341a490b3a9a9b8b7a8b1988173ba81a940b1988793b19398739173817390739740b39887a38793987390735371a341a04140319840974087a38493807375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_29_gram226_run0 : Option (Grid 12) := box27686_29_gram226_run0Rows.map Grid.ofRows
private theorem box27686_29_gram226_run0_eq : (box27686_29_gram225_left.bind (run row27686Orientation.signs 32 0x75b4b57475b3b793b493b75354a1a490b3a9a9b8b7a8b375b783ba73b781a341a490b3a9a9b8b7a8b1988173ba81a940b1988793b19398739173817390739740b39887a38793987390735371a341a04140319840974087a38493807375a1a4718471a37143717031)) = box27686_29_gram226_run0 := by decide +kernel

private def box27686_29_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram226_run0.bind (run row27686Orientation.signs 20 0x75b4b57475b3b793b493b75354a1a490b3a9a9b8b7a8b375b783ba73b781a341a490b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_29_gram226_run32 : Option (Grid 12) := box27686_29_gram226_run32Rows.map Grid.ofRows
private theorem box27686_29_gram226_run32_eq : (box27686_29_gram226_run0.bind (run row27686Orientation.signs 20 0x75b4b57475b3b793b493b75354a1a490b3a9a9b8b7a8b375b783ba73b781a341a490b3a9a9b8b7a8)) = box27686_29_gram226_run32 := by decide +kernel

private theorem box27686_29_gram226_run : box27686_29_gram225_left.bind (run row27686Orientation.signs 52 0x75b4b57475b3b793b493b75354a1a490b3a9a9b8b7a8b375b783ba73b781a341a490b3a9a9b8b7a8b1988173ba81a940b1988793b19398739173817390739740b39887a38793987390735371a341a04140319840974087a38493807375a1a4718471a37143717031) = box27686_29_gram226_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x75b4b57475b3b793b493b75354a1a490b3a9a9b8b7a8b375b783ba73b781a341a490b3a9a9b8b7a8b1988173ba81a940b1988793b19398739173817390739740b39887a38793987390735371a341a04140319840974087a38493807375a1a4718471a37143717031 box27686_29_gram226_run0_eq (box27686_29_gram226_run32_eq)

def box27686_29_gram226 : Tree 12 := .close 52 0x75b4b57475b3b793b493b75354a1a490b3a9a9b8b7a8b375b783ba73b781a341a490b3a9a9b8b7a8b1988173ba81a940b1988793b19398739173817390739740b39887a38793987390735371a341a04140319840974087a38493807375a1a4718471a37143717031
private theorem box27686_29_gram226_checked : box27686_29_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram225_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram226_run (by decide +kernel)

private def box27686_29_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram225_right.bind (run row27686Orientation.signs 12 0x40319840974087a38493807375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_29_gram227_run0 : Option (Grid 12) := box27686_29_gram227_run0Rows.map Grid.ofRows
private theorem box27686_29_gram227_run0_eq : (box27686_29_gram225_right.bind (run row27686Orientation.signs 12 0x40319840974087a38493807375a1a4718471a37143717031)) = box27686_29_gram227_run0 := by decide +kernel

private theorem box27686_29_gram227_run : box27686_29_gram225_right.bind (run row27686Orientation.signs 12 0x40319840974087a38493807375a1a4718471a37143717031) = box27686_29_gram227_run0 :=
  box27686_29_gram227_run0_eq

private def box27686_29_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram227_run0 0 0 3 7 (-7985284099849) false).map Grid.toRows)
private def box27686_29_gram227_left : Option (Grid 12) := box27686_29_gram227_leftRows.map Grid.ofRows
private theorem box27686_29_gram227_left_eq : splitChild? row27686Orientation.signs box27686_29_gram227_run0 0 0 3 7 (-7985284099849) false = box27686_29_gram227_left := by decide +kernel

private def box27686_29_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram227_run0 0 0 3 7 (-7985284099849) true).map Grid.toRows)
private def box27686_29_gram227_right : Option (Grid 12) := box27686_29_gram227_rightRows.map Grid.ofRows
private theorem box27686_29_gram227_right_eq : splitChild? row27686Orientation.signs box27686_29_gram227_run0 0 0 3 7 (-7985284099849) true = box27686_29_gram227_right := by decide +kernel

private def box27686_29_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram227_left.bind (run row27686Orientation.signs 31 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81a940b1988793b19398735273917381739073403132709740b39887a387939873a0739073a37143717031))).map Grid.toRows)
private def box27686_29_gram228_run0 : Option (Grid 12) := box27686_29_gram228_run0Rows.map Grid.ofRows
private theorem box27686_29_gram228_run0_eq : (box27686_29_gram227_left.bind (run row27686Orientation.signs 31 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81a940b1988793b19398735273917381739073403132709740b39887a387939873a0739073a37143717031)) = box27686_29_gram228_run0 := by decide +kernel

private theorem box27686_29_gram228_run : box27686_29_gram227_left.bind (run row27686Orientation.signs 31 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81a940b1988793b19398735273917381739073403132709740b39887a387939873a0739073a37143717031) = box27686_29_gram228_run0 :=
  box27686_29_gram228_run0_eq

def box27686_29_gram228 : Tree 12 := .close 31 0x52b6b265b573b273b781b3a9a9b8b7a88173ba81a940b1988793b19398735273917381739073403132709740b39887a387939873a0739073a37143717031
private theorem box27686_29_gram228_checked : box27686_29_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram227_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram228_run (by decide +kernel)

private def box27686_29_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram227_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a88793ba81a9409740b198b19398735273917381739073a051a3415031403132709740b39887a387939873537143717031))).map Grid.toRows)
private def box27686_29_gram229_run0 : Option (Grid 12) := box27686_29_gram229_run0Rows.map Grid.ofRows
private theorem box27686_29_gram229_run0_eq : (box27686_29_gram227_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a88793ba81a9409740b198b19398735273917381739073a051a3415031403132709740b39887a387939873537143717031)) = box27686_29_gram229_run0 := by decide +kernel

private theorem box27686_29_gram229_run : box27686_29_gram227_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a88793ba81a9409740b198b19398735273917381739073a051a3415031403132709740b39887a387939873537143717031) = box27686_29_gram229_run0 :=
  box27686_29_gram229_run0_eq

def box27686_29_gram229 : Tree 12 := .close 32 0x52b6b265b573b273b781b3a9a9b8b7a88793ba81a9409740b198b19398735273917381739073a051a3415031403132709740b39887a387939873537143717031
private theorem box27686_29_gram229_checked : box27686_29_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram227_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram229_run (by decide +kernel)

def box27686_29_gram227 : Tree 12 := .split 12 0x40319840974087a38493807375a1a4718471a37143717031 3 7 (-7985284099849) box27686_29_gram228 box27686_29_gram229
private theorem box27686_29_gram227_checked : box27686_29_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram225_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram227_run box27686_29_gram227_left_eq box27686_29_gram227_right_eq box27686_29_gram228_checked box27686_29_gram229_checked

def box27686_29_gram225 : Tree 12 := .split 9 0x84a7879398a3a94087a3a041a471a051a341 1 7 (-129423223934984) box27686_29_gram226 box27686_29_gram227
private theorem box27686_29_gram225_checked : box27686_29_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram224_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram225_run box27686_29_gram225_left_eq box27686_29_gram225_right_eq box27686_29_gram226_checked box27686_29_gram227_checked

private def box27686_29_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram224_right.bind (run row27686Orientation.signs 13 0x984084938471981084a787a380a387a180a1a471a051a341a041))).map Grid.toRows)
private def box27686_29_gram230_run0 : Option (Grid 12) := box27686_29_gram230_run0Rows.map Grid.ofRows
private theorem box27686_29_gram230_run0_eq : (box27686_29_gram224_right.bind (run row27686Orientation.signs 13 0x984084938471981084a787a380a387a180a1a471a051a341a041)) = box27686_29_gram230_run0 := by decide +kernel

private theorem box27686_29_gram230_run : box27686_29_gram224_right.bind (run row27686Orientation.signs 13 0x984084938471981084a787a380a387a180a1a471a051a341a041) = box27686_29_gram230_run0 :=
  box27686_29_gram230_run0_eq

private def box27686_29_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram230_run0 0 0 1 7 (-129423223934984) false).map Grid.toRows)
private def box27686_29_gram230_left : Option (Grid 12) := box27686_29_gram230_leftRows.map Grid.ofRows
private theorem box27686_29_gram230_left_eq : splitChild? row27686Orientation.signs box27686_29_gram230_run0 0 0 1 7 (-129423223934984) false = box27686_29_gram230_left := by decide +kernel

private def box27686_29_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram230_run0 0 0 1 7 (-129423223934984) true).map Grid.toRows)
private def box27686_29_gram230_right : Option (Grid 12) := box27686_29_gram230_rightRows.map Grid.ofRows
private theorem box27686_29_gram230_right_eq : splitChild? row27686Orientation.signs box27686_29_gram230_run0 0 0 1 7 (-129423223934984) true = box27686_29_gram230_right := by decide +kernel

private def box27686_29_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram230_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193ba83b3989873527391739073a341a04140313270974087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram231_run0 : Option (Grid 12) := box27686_29_gram231_run0Rows.map Grid.ofRows
private theorem box27686_29_gram231_run0_eq : (box27686_29_gram230_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193ba83b3989873527391739073a341a04140313270974087a375a1a471a37143717031)) = box27686_29_gram231_run0 := by decide +kernel

private def box27686_29_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram231_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_29_gram231_run32 : Option (Grid 12) := box27686_29_gram231_run32Rows.map Grid.ofRows
private theorem box27686_29_gram231_run32_eq : (box27686_29_gram231_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_29_gram231_run32 := by decide +kernel

private theorem box27686_29_gram231_run : box27686_29_gram230_left.bind (run row27686Orientation.signs 33 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193ba83b3989873527391739073a341a04140313270974087a375a1a471a37143717031) = box27686_29_gram231_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193ba83b3989873527391739073a341a04140313270974087a375a1a471a37143717031 box27686_29_gram231_run0_eq (box27686_29_gram231_run32_eq)

def box27686_29_gram231 : Tree 12 := .close 33 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b193ba83b3989873527391739073a341a04140313270974087a375a1a471a37143717031
private theorem box27686_29_gram231_checked : box27686_29_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram230_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram231_run (by decide +kernel)

private def box27686_29_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram230_right.bind (run row27686Orientation.signs 32 0x71b9b1a5b7a3ba73b573b173b791b3a9b1a5b375b573b173b732a940b3a9b375b265b7a3b57391739073b732ba81a940b19852b6b375b265917497a390a3b783b5735273b3a9a9b8b7a8ba81b781a940b198b193917381739073b39887939873974087a375a390735371a341a0414031327075a1a47143717031))).map Grid.toRows)
private def box27686_29_gram232_run0 : Option (Grid 12) := box27686_29_gram232_run0Rows.map Grid.ofRows
private theorem box27686_29_gram232_run0_eq : (box27686_29_gram230_right.bind (run row27686Orientation.signs 32 0x71b9b1a5b7a3ba73b573b173b791b3a9b1a5b375b573b173b732a940b3a9b375b265b7a3b57391739073b732ba81a940b19852b6b375b265917497a390a3b783b5735273b3a9a9b8b7a8ba81b781a940b198b193917381739073b39887939873974087a375a390735371a341a0414031327075a1a47143717031)) = box27686_29_gram232_run0 := by decide +kernel

private def box27686_29_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram232_run0.bind (run row27686Orientation.signs 29 0x71b9b1a5b7a3ba73b573b173b791b3a9b1a5b375b573b173b732a940b3a9b375b265b7a3b57391739073b732ba81a940b19852b6b375b2659174))).map Grid.toRows)
private def box27686_29_gram232_run32 : Option (Grid 12) := box27686_29_gram232_run32Rows.map Grid.ofRows
private theorem box27686_29_gram232_run32_eq : (box27686_29_gram232_run0.bind (run row27686Orientation.signs 29 0x71b9b1a5b7a3ba73b573b173b791b3a9b1a5b375b573b173b732a940b3a9b375b265b7a3b57391739073b732ba81a940b19852b6b375b2659174)) = box27686_29_gram232_run32 := by decide +kernel

private theorem box27686_29_gram232_run : box27686_29_gram230_right.bind (run row27686Orientation.signs 61 0x71b9b1a5b7a3ba73b573b173b791b3a9b1a5b375b573b173b732a940b3a9b375b265b7a3b57391739073b732ba81a940b19852b6b375b265917497a390a3b783b5735273b3a9a9b8b7a8ba81b781a940b198b193917381739073b39887939873974087a375a390735371a341a0414031327075a1a47143717031) = box27686_29_gram232_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x71b9b1a5b7a3ba73b573b173b791b3a9b1a5b375b573b173b732a940b3a9b375b265b7a3b57391739073b732ba81a940b19852b6b375b265917497a390a3b783b5735273b3a9a9b8b7a8ba81b781a940b198b193917381739073b39887939873974087a375a390735371a341a0414031327075a1a47143717031 box27686_29_gram232_run0_eq (box27686_29_gram232_run32_eq)

def box27686_29_gram232 : Tree 12 := .close 61 0x71b9b1a5b7a3ba73b573b173b791b3a9b1a5b375b573b173b732a940b3a9b375b265b7a3b57391739073b732ba81a940b19852b6b375b265917497a390a3b783b5735273b3a9a9b8b7a8ba81b781a940b198b193917381739073b39887939873974087a375a390735371a341a0414031327075a1a47143717031
private theorem box27686_29_gram232_checked : box27686_29_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram230_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram232_run (by decide +kernel)

def box27686_29_gram230 : Tree 12 := .split 13 0x984084938471981084a787a380a387a180a1a471a051a341a041 1 7 (-129423223934984) box27686_29_gram231 box27686_29_gram232
private theorem box27686_29_gram230_checked : box27686_29_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram224_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram230_run box27686_29_gram230_left_eq box27686_29_gram230_right_eq box27686_29_gram231_checked box27686_29_gram232_checked

def box27686_29_gram224 : Tree 12 := .split 4 0x9173974050737031 1 10 (153078703905422) box27686_29_gram225 box27686_29_gram230
private theorem box27686_29_gram224_checked : box27686_29_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram216_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram224_run box27686_29_gram224_left_eq box27686_29_gram224_right_eq box27686_29_gram225_checked box27686_29_gram230_checked

def box27686_29_gram216 : Tree 12 := .split 7 0x9740974140319143a47143717031 3 7 (-13858654528021) box27686_29_gram217 box27686_29_gram224
private theorem box27686_29_gram216_checked : box27686_29_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram204_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram216_run box27686_29_gram216_left_eq box27686_29_gram216_right_eq box27686_29_gram217_checked box27686_29_gram224_checked

def box27686_29_gram204 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139518174666795) box27686_29_gram205 box27686_29_gram216
theorem box27686_29_gram204_checked : box27686_29_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram172_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram204_run box27686_29_gram204_left_eq box27686_29_gram204_right_eq box27686_29_gram205_checked box27686_29_gram216_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
