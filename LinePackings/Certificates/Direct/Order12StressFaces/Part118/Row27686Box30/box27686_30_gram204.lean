module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram172_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_30_gram204_run0 : Option (Grid 12) := box27686_30_gram204_run0Rows.map Grid.ofRows
private theorem box27686_30_gram204_run0_eq : (box27686_30_gram172_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_30_gram204_run0 := by decide +kernel

private theorem box27686_30_gram204_run : box27686_30_gram172_right.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_30_gram204_run0 :=
  box27686_30_gram204_run0_eq

private def box27686_30_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram204_run0 0 0 1 7 (-139506307386800) false).map Grid.toRows)
private def box27686_30_gram204_left : Option (Grid 12) := box27686_30_gram204_leftRows.map Grid.ofRows
private theorem box27686_30_gram204_left_eq : splitChild? row27686Orientation.signs box27686_30_gram204_run0 0 0 1 7 (-139506307386800) false = box27686_30_gram204_left := by decide +kernel

private def box27686_30_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram204_run0 0 0 1 7 (-139506307386800) true).map Grid.toRows)
private def box27686_30_gram204_right : Option (Grid 12) := box27686_30_gram204_rightRows.map Grid.ofRows
private theorem box27686_30_gram204_right_eq : splitChild? row27686Orientation.signs box27686_30_gram204_run0 0 0 1 7 (-139506307386800) true = box27686_30_gram204_right := by decide +kernel

private def box27686_30_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram204_left.bind (run row27686Orientation.signs 14 0x879390739870974087a380a3a341a04140319574a471437197417031))).map Grid.toRows)
private def box27686_30_gram205_run0 : Option (Grid 12) := box27686_30_gram205_run0Rows.map Grid.ofRows
private theorem box27686_30_gram205_run0_eq : (box27686_30_gram204_left.bind (run row27686Orientation.signs 14 0x879390739870974087a380a3a341a04140319574a471437197417031)) = box27686_30_gram205_run0 := by decide +kernel

private theorem box27686_30_gram205_run : box27686_30_gram204_left.bind (run row27686Orientation.signs 14 0x879390739870974087a380a3a341a04140319574a471437197417031) = box27686_30_gram205_run0 :=
  box27686_30_gram205_run0_eq

private def box27686_30_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram205_run0 0 0 3 7 (-13386241291612) false).map Grid.toRows)
private def box27686_30_gram205_left : Option (Grid 12) := box27686_30_gram205_leftRows.map Grid.ofRows
private theorem box27686_30_gram205_left_eq : splitChild? row27686Orientation.signs box27686_30_gram205_run0 0 0 3 7 (-13386241291612) false = box27686_30_gram205_left := by decide +kernel

private def box27686_30_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram205_run0 0 0 3 7 (-13386241291612) true).map Grid.toRows)
private def box27686_30_gram205_right : Option (Grid 12) := box27686_30_gram205_rightRows.map Grid.ofRows
private theorem box27686_30_gram205_right_eq : splitChild? row27686Orientation.signs box27686_30_gram205_run0 0 0 3 7 (-13386241291612) true = box27686_30_gram205_right := by decide +kernel

private def box27686_30_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram205_left.bind (run row27686Orientation.signs 13 0x8793917390739870974087a38793403190738073507343717031))).map Grid.toRows)
private def box27686_30_gram206_run0 : Option (Grid 12) := box27686_30_gram206_run0Rows.map Grid.ofRows
private theorem box27686_30_gram206_run0_eq : (box27686_30_gram205_left.bind (run row27686Orientation.signs 13 0x8793917390739870974087a38793403190738073507343717031)) = box27686_30_gram206_run0 := by decide +kernel

private theorem box27686_30_gram206_run : box27686_30_gram205_left.bind (run row27686Orientation.signs 13 0x8793917390739870974087a38793403190738073507343717031) = box27686_30_gram206_run0 :=
  box27686_30_gram206_run0_eq

private def box27686_30_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram206_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram206_left : Option (Grid 12) := box27686_30_gram206_leftRows.map Grid.ofRows
private theorem box27686_30_gram206_left_eq : splitChild? row27686Orientation.signs box27686_30_gram206_run0 0 0 1 10 (153377337276481) false = box27686_30_gram206_left := by decide +kernel

private def box27686_30_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram206_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram206_right : Option (Grid 12) := box27686_30_gram206_rightRows.map Grid.ofRows
private theorem box27686_30_gram206_right_eq : splitChild? row27686Orientation.signs box27686_30_gram206_run0 0 0 1 10 (153377337276481) true = box27686_30_gram206_right := by decide +kernel

private def box27686_30_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram206_left.bind (run row27686Orientation.signs 10 0xba81b193b3989873817387a3a341a041a471a051))).map Grid.toRows)
private def box27686_30_gram207_run0 : Option (Grid 12) := box27686_30_gram207_run0Rows.map Grid.ofRows
private theorem box27686_30_gram207_run0_eq : (box27686_30_gram206_left.bind (run row27686Orientation.signs 10 0xba81b193b3989873817387a3a341a041a471a051)) = box27686_30_gram207_run0 := by decide +kernel

private theorem box27686_30_gram207_run : box27686_30_gram206_left.bind (run row27686Orientation.signs 10 0xba81b193b3989873817387a3a341a041a471a051) = box27686_30_gram207_run0 :=
  box27686_30_gram207_run0_eq

private def box27686_30_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram207_run0 0 0 1 7 (-149411833167807) false).map Grid.toRows)
private def box27686_30_gram207_left : Option (Grid 12) := box27686_30_gram207_leftRows.map Grid.ofRows
private theorem box27686_30_gram207_left_eq : splitChild? row27686Orientation.signs box27686_30_gram207_run0 0 0 1 7 (-149411833167807) false = box27686_30_gram207_left := by decide +kernel

private def box27686_30_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram207_run0 0 0 1 7 (-149411833167807) true).map Grid.toRows)
private def box27686_30_gram207_right : Option (Grid 12) := box27686_30_gram207_rightRows.map Grid.ofRows
private theorem box27686_30_gram207_right_eq : splitChild? row27686Orientation.signs box27686_30_gram207_run0 0 0 1 7 (-149411833167807) true = box27686_30_gram207_right := by decide +kernel

private def box27686_30_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram207_left.bind (run row27686Orientation.signs 9 0x40a9a9b8ba81a940b19898739740a4717031))).map Grid.toRows)
private def box27686_30_gram208_run0 : Option (Grid 12) := box27686_30_gram208_run0Rows.map Grid.ofRows
private theorem box27686_30_gram208_run0_eq : (box27686_30_gram207_left.bind (run row27686Orientation.signs 9 0x40a9a9b8ba81a940b19898739740a4717031)) = box27686_30_gram208_run0 := by decide +kernel

private theorem box27686_30_gram208_run : box27686_30_gram207_left.bind (run row27686Orientation.signs 9 0x40a9a9b8ba81a940b19898739740a4717031) = box27686_30_gram208_run0 :=
  box27686_30_gram208_run0_eq

def box27686_30_gram208 : Tree 12 := .close 9 0x40a9a9b8ba81a940b19898739740a4717031
private theorem box27686_30_gram208_checked : box27686_30_gram208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram207_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram208_run (by decide +kernel)

private def box27686_30_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram207_right.bind (run row27686Orientation.signs 24 0xb397b387b753b3a9a9b8b7a887939873b573ba81b7815371a9409740b7a8b19887a3b1939173817375a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram209_run0 : Option (Grid 12) := box27686_30_gram209_run0Rows.map Grid.ofRows
private theorem box27686_30_gram209_run0_eq : (box27686_30_gram207_right.bind (run row27686Orientation.signs 24 0xb397b387b753b3a9a9b8b7a887939873b573ba81b7815371a9409740b7a8b19887a3b1939173817375a1a471a3717031)) = box27686_30_gram209_run0 := by decide +kernel

private theorem box27686_30_gram209_run : box27686_30_gram207_right.bind (run row27686Orientation.signs 24 0xb397b387b753b3a9a9b8b7a887939873b573ba81b7815371a9409740b7a8b19887a3b1939173817375a1a471a3717031) = box27686_30_gram209_run0 :=
  box27686_30_gram209_run0_eq

def box27686_30_gram209 : Tree 12 := .close 24 0xb397b387b753b3a9a9b8b7a887939873b573ba81b7815371a9409740b7a8b19887a3b1939173817375a1a471a3717031
private theorem box27686_30_gram209_checked : box27686_30_gram209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram207_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram209_run (by decide +kernel)

def box27686_30_gram207 : Tree 12 := .split 10 0xba81b193b3989873817387a3a341a041a471a051 1 7 (-149411833167807) box27686_30_gram208 box27686_30_gram209
private theorem box27686_30_gram207_checked : box27686_30_gram207.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram206_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram207_run box27686_30_gram207_left_eq box27686_30_gram207_right_eq box27686_30_gram208_checked box27686_30_gram209_checked

private def box27686_30_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram206_right.bind (run row27686Orientation.signs 32 0xb791973171a9b7a8b197b1a5917497a387a3b783b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19398738173a940b39887a398735371a341a04187a375a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram210_run0 : Option (Grid 12) := box27686_30_gram210_run0Rows.map Grid.ofRows
private theorem box27686_30_gram210_run0_eq : (box27686_30_gram206_right.bind (run row27686Orientation.signs 32 0xb791973171a9b7a8b197b1a5917497a387a3b783b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19398738173a940b39887a398735371a341a04187a375a1a471a051a341)) = box27686_30_gram210_run0 := by decide +kernel

private def box27686_30_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram210_run0.bind (run row27686Orientation.signs 4 0xb791973171a9b7a8))).map Grid.toRows)
private def box27686_30_gram210_run32 : Option (Grid 12) := box27686_30_gram210_run32Rows.map Grid.ofRows
private theorem box27686_30_gram210_run32_eq : (box27686_30_gram210_run0.bind (run row27686Orientation.signs 4 0xb791973171a9b7a8)) = box27686_30_gram210_run32 := by decide +kernel

private theorem box27686_30_gram210_run : box27686_30_gram206_right.bind (run row27686Orientation.signs 36 0xb791973171a9b7a8b197b1a5917497a387a3b783b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19398738173a940b39887a398735371a341a04187a375a1a471a051a341) = box27686_30_gram210_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb791973171a9b7a8b197b1a5917497a387a3b783b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19398738173a940b39887a398735371a341a04187a375a1a471a051a341 box27686_30_gram210_run0_eq (box27686_30_gram210_run32_eq)

def box27686_30_gram210 : Tree 12 := .close 36 0xb791973171a9b7a8b197b1a5917497a387a3b783b5739173a34197a0a490b3a9a9b8b7a8ba81b781b198b19398738173a940b39887a398735371a341a04187a375a1a471a051a341
private theorem box27686_30_gram210_checked : box27686_30_gram210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram206_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram210_run (by decide +kernel)

def box27686_30_gram206 : Tree 12 := .split 13 0x8793917390739870974087a38793403190738073507343717031 1 10 (153377337276481) box27686_30_gram207 box27686_30_gram210
private theorem box27686_30_gram206_checked : box27686_30_gram206.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram205_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram206_run box27686_30_gram206_left_eq box27686_30_gram206_right_eq box27686_30_gram207_checked box27686_30_gram210_checked

private def box27686_30_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram205_right.bind (run row27686Orientation.signs 14 0x87939873917390739870974087a38793907380735073753170319870))).map Grid.toRows)
private def box27686_30_gram211_run0 : Option (Grid 12) := box27686_30_gram211_run0Rows.map Grid.ofRows
private theorem box27686_30_gram211_run0_eq : (box27686_30_gram205_right.bind (run row27686Orientation.signs 14 0x87939873917390739870974087a38793907380735073753170319870)) = box27686_30_gram211_run0 := by decide +kernel

private theorem box27686_30_gram211_run : box27686_30_gram205_right.bind (run row27686Orientation.signs 14 0x87939873917390739870974087a38793907380735073753170319870) = box27686_30_gram211_run0 :=
  box27686_30_gram211_run0_eq

private def box27686_30_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram211_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram211_left : Option (Grid 12) := box27686_30_gram211_leftRows.map Grid.ofRows
private theorem box27686_30_gram211_left_eq : splitChild? row27686Orientation.signs box27686_30_gram211_run0 0 0 1 10 (153377337276481) false = box27686_30_gram211_left := by decide +kernel

private def box27686_30_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram211_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram211_right : Option (Grid 12) := box27686_30_gram211_rightRows.map Grid.ofRows
private theorem box27686_30_gram211_right_eq : splitChild? row27686Orientation.signs box27686_30_gram211_run0 0 0 1 10 (153377337276481) true = box27686_30_gram211_right := by decide +kernel

private def box27686_30_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram211_left.bind (run row27686Orientation.signs 5 0xb398987387a3a051a341))).map Grid.toRows)
private def box27686_30_gram212_run0 : Option (Grid 12) := box27686_30_gram212_run0Rows.map Grid.ofRows
private theorem box27686_30_gram212_run0_eq : (box27686_30_gram211_left.bind (run row27686Orientation.signs 5 0xb398987387a3a051a341)) = box27686_30_gram212_run0 := by decide +kernel

private theorem box27686_30_gram212_run : box27686_30_gram211_left.bind (run row27686Orientation.signs 5 0xb398987387a3a051a341) = box27686_30_gram212_run0 :=
  box27686_30_gram212_run0_eq

private def box27686_30_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram212_run0 0 0 1 7 (-149411833167807) false).map Grid.toRows)
private def box27686_30_gram212_left : Option (Grid 12) := box27686_30_gram212_leftRows.map Grid.ofRows
private theorem box27686_30_gram212_left_eq : splitChild? row27686Orientation.signs box27686_30_gram212_run0 0 0 1 7 (-149411833167807) false = box27686_30_gram212_left := by decide +kernel

private def box27686_30_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram212_run0 0 0 1 7 (-149411833167807) true).map Grid.toRows)
private def box27686_30_gram212_right : Option (Grid 12) := box27686_30_gram212_rightRows.map Grid.ofRows
private theorem box27686_30_gram212_right_eq : splitChild? row27686Orientation.signs box27686_30_gram212_run0 0 0 1 7 (-149411833167807) true = box27686_30_gram212_right := by decide +kernel

private def box27686_30_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram212_left.bind (run row27686Orientation.signs 18 0xa9b89873ba81a9409740b198b193819398739173a0414031974087a3a471a37143717031))).map Grid.toRows)
private def box27686_30_gram213_run0 : Option (Grid 12) := box27686_30_gram213_run0Rows.map Grid.ofRows
private theorem box27686_30_gram213_run0_eq : (box27686_30_gram212_left.bind (run row27686Orientation.signs 18 0xa9b89873ba81a9409740b198b193819398739173a0414031974087a3a471a37143717031)) = box27686_30_gram213_run0 := by decide +kernel

private theorem box27686_30_gram213_run : box27686_30_gram212_left.bind (run row27686Orientation.signs 18 0xa9b89873ba81a9409740b198b193819398739173a0414031974087a3a471a37143717031) = box27686_30_gram213_run0 :=
  box27686_30_gram213_run0_eq

def box27686_30_gram213 : Tree 12 := .close 18 0xa9b89873ba81a9409740b198b193819398739173a0414031974087a3a471a37143717031
private theorem box27686_30_gram213_checked : box27686_30_gram213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram212_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram213_run (by decide +kernel)

private def box27686_30_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram212_right.bind (run row27686Orientation.signs 16 0x40a9a9b8ba81a940b198b19381939873917390739740a0414031a47143717031))).map Grid.toRows)
private def box27686_30_gram214_run0 : Option (Grid 12) := box27686_30_gram214_run0Rows.map Grid.ofRows
private theorem box27686_30_gram214_run0_eq : (box27686_30_gram212_right.bind (run row27686Orientation.signs 16 0x40a9a9b8ba81a940b198b19381939873917390739740a0414031a47143717031)) = box27686_30_gram214_run0 := by decide +kernel

private theorem box27686_30_gram214_run : box27686_30_gram212_right.bind (run row27686Orientation.signs 16 0x40a9a9b8ba81a940b198b19381939873917390739740a0414031a47143717031) = box27686_30_gram214_run0 :=
  box27686_30_gram214_run0_eq

def box27686_30_gram214 : Tree 12 := .close 16 0x40a9a9b8ba81a940b198b19381939873917390739740a0414031a47143717031
private theorem box27686_30_gram214_checked : box27686_30_gram214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram212_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram214_run (by decide +kernel)

def box27686_30_gram212 : Tree 12 := .split 5 0xb398987387a3a051a341 1 7 (-149411833167807) box27686_30_gram213 box27686_30_gram214
private theorem box27686_30_gram212_checked : box27686_30_gram212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram211_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram212_run box27686_30_gram212_left_eq box27686_30_gram212_right_eq box27686_30_gram213_checked box27686_30_gram214_checked

private def box27686_30_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram211_right.bind (run row27686Orientation.signs 32 0x53b7b397b793b7539731b397b375917497a375a3b783a341a490b3a9a9b8b7a8ba81b198b1a5ba73b573b7a89873ba81b39891a587a3b1938193b7839873a351a940b39891a587a3987395735371a341a041a94087a375a1a471a051a341))).map Grid.toRows)
private def box27686_30_gram215_run0 : Option (Grid 12) := box27686_30_gram215_run0Rows.map Grid.ofRows
private theorem box27686_30_gram215_run0_eq : (box27686_30_gram211_right.bind (run row27686Orientation.signs 32 0x53b7b397b793b7539731b397b375917497a375a3b783a341a490b3a9a9b8b7a8ba81b198b1a5ba73b573b7a89873ba81b39891a587a3b1938193b7839873a351a940b39891a587a3987395735371a341a041a94087a375a1a471a051a341)) = box27686_30_gram215_run0 := by decide +kernel

private def box27686_30_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram215_run0.bind (run row27686Orientation.signs 15 0x53b7b397b793b7539731b397b375917497a375a3b783a341a490b3a9a9b8))).map Grid.toRows)
private def box27686_30_gram215_run32 : Option (Grid 12) := box27686_30_gram215_run32Rows.map Grid.ofRows
private theorem box27686_30_gram215_run32_eq : (box27686_30_gram215_run0.bind (run row27686Orientation.signs 15 0x53b7b397b793b7539731b397b375917497a375a3b783a341a490b3a9a9b8)) = box27686_30_gram215_run32 := by decide +kernel

private theorem box27686_30_gram215_run : box27686_30_gram211_right.bind (run row27686Orientation.signs 47 0x53b7b397b793b7539731b397b375917497a375a3b783a341a490b3a9a9b8b7a8ba81b198b1a5ba73b573b7a89873ba81b39891a587a3b1938193b7839873a351a940b39891a587a3987395735371a341a041a94087a375a1a471a051a341) = box27686_30_gram215_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x53b7b397b793b7539731b397b375917497a375a3b783a341a490b3a9a9b8b7a8ba81b198b1a5ba73b573b7a89873ba81b39891a587a3b1938193b7839873a351a940b39891a587a3987395735371a341a041a94087a375a1a471a051a341 box27686_30_gram215_run0_eq (box27686_30_gram215_run32_eq)

def box27686_30_gram215 : Tree 12 := .close 47 0x53b7b397b793b7539731b397b375917497a375a3b783a341a490b3a9a9b8b7a8ba81b198b1a5ba73b573b7a89873ba81b39891a587a3b1938193b7839873a351a940b39891a587a3987395735371a341a041a94087a375a1a471a051a341
private theorem box27686_30_gram215_checked : box27686_30_gram215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram211_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram215_run (by decide +kernel)

def box27686_30_gram211 : Tree 12 := .split 14 0x87939873917390739870974087a38793907380735073753170319870 1 10 (153377337276481) box27686_30_gram212 box27686_30_gram215
private theorem box27686_30_gram211_checked : box27686_30_gram211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram205_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram211_run box27686_30_gram211_left_eq box27686_30_gram211_right_eq box27686_30_gram212_checked box27686_30_gram215_checked

def box27686_30_gram205 : Tree 12 := .split 14 0x879390739870974087a380a3a341a04140319574a471437197417031 3 7 (-13386241291612) box27686_30_gram206 box27686_30_gram211
private theorem box27686_30_gram205_checked : box27686_30_gram205.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram204_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram205_run box27686_30_gram205_left_eq box27686_30_gram205_right_eq box27686_30_gram206_checked box27686_30_gram211_checked

private def box27686_30_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram204_right.bind (run row27686Orientation.signs 8 0x97409741a34140319143a47143717031))).map Grid.toRows)
private def box27686_30_gram216_run0 : Option (Grid 12) := box27686_30_gram216_run0Rows.map Grid.ofRows
private theorem box27686_30_gram216_run0_eq : (box27686_30_gram204_right.bind (run row27686Orientation.signs 8 0x97409741a34140319143a47143717031)) = box27686_30_gram216_run0 := by decide +kernel

private theorem box27686_30_gram216_run : box27686_30_gram204_right.bind (run row27686Orientation.signs 8 0x97409741a34140319143a47143717031) = box27686_30_gram216_run0 :=
  box27686_30_gram216_run0_eq

private def box27686_30_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram216_run0 0 0 3 7 (-13386241291612) false).map Grid.toRows)
private def box27686_30_gram216_left : Option (Grid 12) := box27686_30_gram216_leftRows.map Grid.ofRows
private theorem box27686_30_gram216_left_eq : splitChild? row27686Orientation.signs box27686_30_gram216_run0 0 0 3 7 (-13386241291612) false = box27686_30_gram216_left := by decide +kernel

private def box27686_30_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram216_run0 0 0 3 7 (-13386241291612) true).map Grid.toRows)
private def box27686_30_gram216_right : Option (Grid 12) := box27686_30_gram216_rightRows.map Grid.ofRows
private theorem box27686_30_gram216_right_eq : splitChild? row27686Orientation.signs box27686_30_gram216_run0 0 0 3 7 (-13386241291612) true = box27686_30_gram216_right := by decide +kernel

private def box27686_30_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram216_left.bind (run row27686Orientation.signs 19 0x847184a787939870974087a380a3907350738091a341a0414031974091409173907343717031))).map Grid.toRows)
private def box27686_30_gram217_run0 : Option (Grid 12) := box27686_30_gram217_run0Rows.map Grid.ofRows
private theorem box27686_30_gram217_run0_eq : (box27686_30_gram216_left.bind (run row27686Orientation.signs 19 0x847184a787939870974087a380a3907350738091a341a0414031974091409173907343717031)) = box27686_30_gram217_run0 := by decide +kernel

private theorem box27686_30_gram217_run : box27686_30_gram216_left.bind (run row27686Orientation.signs 19 0x847184a787939870974087a380a3907350738091a341a0414031974091409173907343717031) = box27686_30_gram217_run0 :=
  box27686_30_gram217_run0_eq

private def box27686_30_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram217_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram217_left : Option (Grid 12) := box27686_30_gram217_leftRows.map Grid.ofRows
private theorem box27686_30_gram217_left_eq : splitChild? row27686Orientation.signs box27686_30_gram217_run0 0 0 1 10 (153377337276481) false = box27686_30_gram217_left := by decide +kernel

private def box27686_30_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram217_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram217_right : Option (Grid 12) := box27686_30_gram217_rightRows.map Grid.ofRows
private theorem box27686_30_gram217_right_eq : splitChild? row27686Orientation.signs box27686_30_gram217_run0 0 0 1 10 (153377337276481) true = box27686_30_gram217_right := by decide +kernel

private def box27686_30_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram217_left.bind (run row27686Orientation.signs 8 0x984080a38493a04198408493a471a051))).map Grid.toRows)
private def box27686_30_gram218_run0 : Option (Grid 12) := box27686_30_gram218_run0Rows.map Grid.ofRows
private theorem box27686_30_gram218_run0_eq : (box27686_30_gram217_left.bind (run row27686Orientation.signs 8 0x984080a38493a04198408493a471a051)) = box27686_30_gram218_run0 := by decide +kernel

private theorem box27686_30_gram218_run : box27686_30_gram217_left.bind (run row27686Orientation.signs 8 0x984080a38493a04198408493a471a051) = box27686_30_gram218_run0 :=
  box27686_30_gram218_run0_eq

private def box27686_30_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram218_run0 0 0 1 7 (-129600781605794) false).map Grid.toRows)
private def box27686_30_gram218_left : Option (Grid 12) := box27686_30_gram218_leftRows.map Grid.ofRows
private theorem box27686_30_gram218_left_eq : splitChild? row27686Orientation.signs box27686_30_gram218_run0 0 0 1 7 (-129600781605794) false = box27686_30_gram218_left := by decide +kernel

private def box27686_30_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram218_run0 0 0 1 7 (-129600781605794) true).map Grid.toRows)
private def box27686_30_gram218_right : Option (Grid 12) := box27686_30_gram218_rightRows.map Grid.ofRows
private theorem box27686_30_gram218_right_eq : splitChild? row27686Orientation.signs box27686_30_gram218_run0 0 0 1 7 (-129600781605794) true = box27686_30_gram218_right := by decide +kernel

private def box27686_30_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram218_left.bind (run row27686Orientation.signs 32 0xb397b375b793b753b3a9b7a8b37587a3b783b573b781a341a490a940b3a9a9b8b7a8ba81b1988793b1939873917381739073a9409740b3988793987390735371a0414031974087a3907375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram219_run0 : Option (Grid 12) := box27686_30_gram219_run0Rows.map Grid.ofRows
private theorem box27686_30_gram219_run0_eq : (box27686_30_gram218_left.bind (run row27686Orientation.signs 32 0xb397b375b793b753b3a9b7a8b37587a3b783b573b781a341a490a940b3a9a9b8b7a8ba81b1988793b1939873917381739073a9409740b3988793987390735371a0414031974087a3907375a1a471a37143717031)) = box27686_30_gram219_run0 := by decide +kernel

private def box27686_30_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram219_run0.bind (run row27686Orientation.signs 10 0xb397b375b793b753b3a9b7a8b37587a3b783b573))).map Grid.toRows)
private def box27686_30_gram219_run32 : Option (Grid 12) := box27686_30_gram219_run32Rows.map Grid.ofRows
private theorem box27686_30_gram219_run32_eq : (box27686_30_gram219_run0.bind (run row27686Orientation.signs 10 0xb397b375b793b753b3a9b7a8b37587a3b783b573)) = box27686_30_gram219_run32 := by decide +kernel

private theorem box27686_30_gram219_run : box27686_30_gram218_left.bind (run row27686Orientation.signs 42 0xb397b375b793b753b3a9b7a8b37587a3b783b573b781a341a490a940b3a9a9b8b7a8ba81b1988793b1939873917381739073a9409740b3988793987390735371a0414031974087a3907375a1a471a37143717031) = box27686_30_gram219_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb397b375b793b753b3a9b7a8b37587a3b783b573b781a341a490a940b3a9a9b8b7a8ba81b1988793b1939873917381739073a9409740b3988793987390735371a0414031974087a3907375a1a471a37143717031 box27686_30_gram219_run0_eq (box27686_30_gram219_run32_eq)

def box27686_30_gram219 : Tree 12 := .close 42 0xb397b375b793b753b3a9b7a8b37587a3b783b573b781a341a490a940b3a9a9b8b7a8ba81b1988793b1939873917381739073a9409740b3988793987390735371a0414031974087a3907375a1a471a37143717031
private theorem box27686_30_gram219_checked : box27686_30_gram219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram218_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram219_run (by decide +kernel)

private def box27686_30_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram218_right.bind (run row27686Orientation.signs 32 0xb7a3ba93b793ba83a3b9b3a9a9b8a3b8b375b7a3ba93b793b573b3a9a9b8b375ba93b793b573a940b375b7939073b37597a3b783b573b3a9a9b8b397ba81b781a940b7a8b19881739073ba819740b398b1988793b19398739173817390739740b39887a3879398735371a341a0414031974087a3a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram220_run0 : Option (Grid 12) := box27686_30_gram220_run0Rows.map Grid.ofRows
private theorem box27686_30_gram220_run0_eq : (box27686_30_gram218_right.bind (run row27686Orientation.signs 32 0xb7a3ba93b793ba83a3b9b3a9a9b8a3b8b375b7a3ba93b793b573b3a9a9b8b375ba93b793b573a940b375b7939073b37597a3b783b573b3a9a9b8b397ba81b781a940b7a8b19881739073ba819740b398b1988793b19398739173817390739740b39887a3879398735371a341a0414031974087a3a073907375a1a471a37143717031)) = box27686_30_gram220_run0 := by decide +kernel

private def box27686_30_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram220_run0.bind (run row27686Orientation.signs 32 0xb7a3ba93b793ba83a3b9b3a9a9b8a3b8b375b7a3ba93b793b573b3a9a9b8b375ba93b793b573a940b375b7939073b37597a3b783b573b3a9a9b8b397ba81b781a940))).map Grid.toRows)
private def box27686_30_gram220_run32 : Option (Grid 12) := box27686_30_gram220_run32Rows.map Grid.ofRows
private theorem box27686_30_gram220_run32_eq : (box27686_30_gram220_run0.bind (run row27686Orientation.signs 32 0xb7a3ba93b793ba83a3b9b3a9a9b8a3b8b375b7a3ba93b793b573b3a9a9b8b375ba93b793b573a940b375b7939073b37597a3b783b573b3a9a9b8b397ba81b781a940)) = box27686_30_gram220_run32 := by decide +kernel

private def box27686_30_gram220_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram220_run32.bind (run row27686Orientation.signs 1 0xb7a3))).map Grid.toRows)
private def box27686_30_gram220_run64 : Option (Grid 12) := box27686_30_gram220_run64Rows.map Grid.ofRows
private theorem box27686_30_gram220_run64_eq : (box27686_30_gram220_run32.bind (run row27686Orientation.signs 1 0xb7a3)) = box27686_30_gram220_run64 := by decide +kernel

private theorem box27686_30_gram220_run : box27686_30_gram218_right.bind (run row27686Orientation.signs 65 0xb7a3ba93b793ba83a3b9b3a9a9b8a3b8b375b7a3ba93b793b573b3a9a9b8b375ba93b793b573a940b375b7939073b37597a3b783b573b3a9a9b8b397ba81b781a940b7a8b19881739073ba819740b398b1988793b19398739173817390739740b39887a3879398735371a341a0414031974087a3a073907375a1a471a37143717031) = box27686_30_gram220_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb7a3ba93b793ba83a3b9b3a9a9b8a3b8b375b7a3ba93b793b573b3a9a9b8b375ba93b793b573a940b375b7939073b37597a3b783b573b3a9a9b8b397ba81b781a940b7a8b19881739073ba819740b398b1988793b19398739173817390739740b39887a3879398735371a341a0414031974087a3a073907375a1a471a37143717031 box27686_30_gram220_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb7a3ba93b793ba83a3b9b3a9a9b8a3b8b375b7a3ba93b793b573b3a9a9b8b375ba93b793b573a940b375b7939073b37597a3b783b573b3a9a9b8b397ba81b781a940 box27686_30_gram220_run32_eq (box27686_30_gram220_run64_eq))

def box27686_30_gram220 : Tree 12 := .close 65 0xb7a3ba93b793ba83a3b9b3a9a9b8a3b8b375b7a3ba93b793b573b3a9a9b8b375ba93b793b573a940b375b7939073b37597a3b783b573b3a9a9b8b397ba81b781a940b7a8b19881739073ba819740b398b1988793b19398739173817390739740b39887a3879398735371a341a0414031974087a3a073907375a1a471a37143717031
private theorem box27686_30_gram220_checked : box27686_30_gram220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram218_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram220_run (by decide +kernel)

def box27686_30_gram218 : Tree 12 := .split 8 0x984080a38493a04198408493a471a051 1 7 (-129600781605794) box27686_30_gram219 box27686_30_gram220
private theorem box27686_30_gram218_checked : box27686_30_gram218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram217_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram218_run box27686_30_gram218_left_eq box27686_30_gram218_right_eq box27686_30_gram219_checked box27686_30_gram220_checked

private def box27686_30_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram217_right.bind (run row27686Orientation.signs 9 0xb398987387a3a341984080a38493a471a041))).map Grid.toRows)
private def box27686_30_gram221_run0 : Option (Grid 12) := box27686_30_gram221_run0Rows.map Grid.ofRows
private theorem box27686_30_gram221_run0_eq : (box27686_30_gram217_right.bind (run row27686Orientation.signs 9 0xb398987387a3a341984080a38493a471a041)) = box27686_30_gram221_run0 := by decide +kernel

private theorem box27686_30_gram221_run : box27686_30_gram217_right.bind (run row27686Orientation.signs 9 0xb398987387a3a341984080a38493a471a041) = box27686_30_gram221_run0 :=
  box27686_30_gram221_run0_eq

private def box27686_30_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram221_run0 0 0 1 7 (-129600781605794) false).map Grid.toRows)
private def box27686_30_gram221_left : Option (Grid 12) := box27686_30_gram221_leftRows.map Grid.ofRows
private theorem box27686_30_gram221_left_eq : splitChild? row27686Orientation.signs box27686_30_gram221_run0 0 0 1 7 (-129600781605794) false = box27686_30_gram221_left := by decide +kernel

private def box27686_30_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram221_run0 0 0 1 7 (-129600781605794) true).map Grid.toRows)
private def box27686_30_gram221_right : Option (Grid 12) := box27686_30_gram221_rightRows.map Grid.ofRows
private theorem box27686_30_gram221_right_eq : splitChild? row27686Orientation.signs box27686_30_gram221_run0 0 0 1 7 (-129600781605794) true = box27686_30_gram221_right := by decide +kernel

private def box27686_30_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram221_left.bind (run row27686Orientation.signs 27 0x803181b9b1a5917497a3b57381738091b3a9a9b8b7a8ba98ba81b19881a78793b193a97398739173974087a3a983907375a1a3717031))).map Grid.toRows)
private def box27686_30_gram222_run0 : Option (Grid 12) := box27686_30_gram222_run0Rows.map Grid.ofRows
private theorem box27686_30_gram222_run0_eq : (box27686_30_gram221_left.bind (run row27686Orientation.signs 27 0x803181b9b1a5917497a3b57381738091b3a9a9b8b7a8ba98ba81b19881a78793b193a97398739173974087a3a983907375a1a3717031)) = box27686_30_gram222_run0 := by decide +kernel

private theorem box27686_30_gram222_run : box27686_30_gram221_left.bind (run row27686Orientation.signs 27 0x803181b9b1a5917497a3b57381738091b3a9a9b8b7a8ba98ba81b19881a78793b193a97398739173974087a3a983907375a1a3717031) = box27686_30_gram222_run0 :=
  box27686_30_gram222_run0_eq

def box27686_30_gram222 : Tree 12 := .close 27 0x803181b9b1a5917497a3b57381738091b3a9a9b8b7a8ba98ba81b19881a78793b193a97398739173974087a3a983907375a1a3717031
private theorem box27686_30_gram222_checked : box27686_30_gram222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram221_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram222_run (by decide +kernel)

private def box27686_30_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram221_right.bind (run row27686Orientation.signs 32 0x71b991b7b197b1a5b7a3b793b573b791b1a5b375b793b573b375917497a3b783b573b3a9a9b8b7a8b398ba815371a940b19875a381a390a38793b193a983987391735371a341a0414031a9409740914087a3a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram223_run0 : Option (Grid 12) := box27686_30_gram223_run0Rows.map Grid.ofRows
private theorem box27686_30_gram223_run0_eq : (box27686_30_gram221_right.bind (run row27686Orientation.signs 32 0x71b991b7b197b1a5b7a3b793b573b791b1a5b375b793b573b375917497a3b783b573b3a9a9b8b7a8b398ba815371a940b19875a381a390a38793b193a983987391735371a341a0414031a9409740914087a3a073907375a1a471a37143717031)) = box27686_30_gram223_run0 := by decide +kernel

private def box27686_30_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram223_run0.bind (run row27686Orientation.signs 16 0x71b991b7b197b1a5b7a3b793b573b791b1a5b375b793b573b375917497a3b783))).map Grid.toRows)
private def box27686_30_gram223_run32 : Option (Grid 12) := box27686_30_gram223_run32Rows.map Grid.ofRows
private theorem box27686_30_gram223_run32_eq : (box27686_30_gram223_run0.bind (run row27686Orientation.signs 16 0x71b991b7b197b1a5b7a3b793b573b791b1a5b375b793b573b375917497a3b783)) = box27686_30_gram223_run32 := by decide +kernel

private theorem box27686_30_gram223_run : box27686_30_gram221_right.bind (run row27686Orientation.signs 48 0x71b991b7b197b1a5b7a3b793b573b791b1a5b375b793b573b375917497a3b783b573b3a9a9b8b7a8b398ba815371a940b19875a381a390a38793b193a983987391735371a341a0414031a9409740914087a3a073907375a1a471a37143717031) = box27686_30_gram223_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x71b991b7b197b1a5b7a3b793b573b791b1a5b375b793b573b375917497a3b783b573b3a9a9b8b7a8b398ba815371a940b19875a381a390a38793b193a983987391735371a341a0414031a9409740914087a3a073907375a1a471a37143717031 box27686_30_gram223_run0_eq (box27686_30_gram223_run32_eq)

def box27686_30_gram223 : Tree 12 := .close 48 0x71b991b7b197b1a5b7a3b793b573b791b1a5b375b793b573b375917497a3b783b573b3a9a9b8b7a8b398ba815371a940b19875a381a390a38793b193a983987391735371a341a0414031a9409740914087a3a073907375a1a471a37143717031
private theorem box27686_30_gram223_checked : box27686_30_gram223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram221_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram223_run (by decide +kernel)

def box27686_30_gram221 : Tree 12 := .split 9 0xb398987387a3a341984080a38493a471a041 1 7 (-129600781605794) box27686_30_gram222 box27686_30_gram223
private theorem box27686_30_gram221_checked : box27686_30_gram221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram217_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram221_run box27686_30_gram221_left_eq box27686_30_gram221_right_eq box27686_30_gram222_checked box27686_30_gram223_checked

def box27686_30_gram217 : Tree 12 := .split 19 0x847184a787939870974087a380a3907350738091a341a0414031974091409173907343717031 1 10 (153377337276481) box27686_30_gram218 box27686_30_gram221
private theorem box27686_30_gram217_checked : box27686_30_gram217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram216_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram217_run box27686_30_gram217_left_eq box27686_30_gram217_right_eq box27686_30_gram218_checked box27686_30_gram221_checked

private def box27686_30_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram216_right.bind (run row27686Orientation.signs 8 0x907398709740807387a3907350737031))).map Grid.toRows)
private def box27686_30_gram224_run0 : Option (Grid 12) := box27686_30_gram224_run0Rows.map Grid.ofRows
private theorem box27686_30_gram224_run0_eq : (box27686_30_gram216_right.bind (run row27686Orientation.signs 8 0x907398709740807387a3907350737031)) = box27686_30_gram224_run0 := by decide +kernel

private theorem box27686_30_gram224_run : box27686_30_gram216_right.bind (run row27686Orientation.signs 8 0x907398709740807387a3907350737031) = box27686_30_gram224_run0 :=
  box27686_30_gram224_run0_eq

private def box27686_30_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram224_run0 0 0 1 10 (153377337276481) false).map Grid.toRows)
private def box27686_30_gram224_left : Option (Grid 12) := box27686_30_gram224_leftRows.map Grid.ofRows
private theorem box27686_30_gram224_left_eq : splitChild? row27686Orientation.signs box27686_30_gram224_run0 0 0 1 10 (153377337276481) false = box27686_30_gram224_left := by decide +kernel

private def box27686_30_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram224_run0 0 0 1 10 (153377337276481) true).map Grid.toRows)
private def box27686_30_gram224_right : Option (Grid 12) := box27686_30_gram224_rightRows.map Grid.ofRows
private theorem box27686_30_gram224_right_eq : splitChild? row27686Orientation.signs box27686_30_gram224_run0 0 0 1 10 (153377337276481) true = box27686_30_gram224_right := by decide +kernel

private def box27686_30_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram224_left.bind (run row27686Orientation.signs 12 0x879384a798a38793a94098a387a3a341a041a940a471a051))).map Grid.toRows)
private def box27686_30_gram225_run0 : Option (Grid 12) := box27686_30_gram225_run0Rows.map Grid.ofRows
private theorem box27686_30_gram225_run0_eq : (box27686_30_gram224_left.bind (run row27686Orientation.signs 12 0x879384a798a38793a94098a387a3a341a041a940a471a051)) = box27686_30_gram225_run0 := by decide +kernel

private theorem box27686_30_gram225_run : box27686_30_gram224_left.bind (run row27686Orientation.signs 12 0x879384a798a38793a94098a387a3a341a041a940a471a051) = box27686_30_gram225_run0 :=
  box27686_30_gram225_run0_eq

private def box27686_30_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram225_run0 0 0 1 7 (-129600781605794) false).map Grid.toRows)
private def box27686_30_gram225_left : Option (Grid 12) := box27686_30_gram225_leftRows.map Grid.ofRows
private theorem box27686_30_gram225_left_eq : splitChild? row27686Orientation.signs box27686_30_gram225_run0 0 0 1 7 (-129600781605794) false = box27686_30_gram225_left := by decide +kernel

private def box27686_30_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram225_run0 0 0 1 7 (-129600781605794) true).map Grid.toRows)
private def box27686_30_gram225_right : Option (Grid 12) := box27686_30_gram225_rightRows.map Grid.ofRows
private theorem box27686_30_gram225_right_eq : splitChild? row27686Orientation.signs box27686_30_gram225_run0 0 0 1 7 (-129600781605794) true = box27686_30_gram225_right := by decide +kernel

private def box27686_30_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram225_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b75352b6b375b265b783b573b3a9a9b8b7a8ba81b781b1988793b193987391738173a9409740b39887a387939873527390735371a341a04140313270984097408493907375a1a471847143717031))).map Grid.toRows)
private def box27686_30_gram226_run0 : Option (Grid 12) := box27686_30_gram226_run0Rows.map Grid.ofRows
private theorem box27686_30_gram226_run0_eq : (box27686_30_gram225_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b75352b6b375b265b783b573b3a9a9b8b7a8ba81b781b1988793b193987391738173a9409740b39887a387939873527390735371a341a04140313270984097408493907375a1a471847143717031)) = box27686_30_gram226_run0 := by decide +kernel

private def box27686_30_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram226_run0.bind (run row27686Orientation.signs 11 0x52b6b265b573b273b75352b6b375b265b783b573b3a9))).map Grid.toRows)
private def box27686_30_gram226_run32 : Option (Grid 12) := box27686_30_gram226_run32Rows.map Grid.ofRows
private theorem box27686_30_gram226_run32_eq : (box27686_30_gram226_run0.bind (run row27686Orientation.signs 11 0x52b6b265b573b273b75352b6b375b265b783b573b3a9)) = box27686_30_gram226_run32 := by decide +kernel

private theorem box27686_30_gram226_run : box27686_30_gram225_left.bind (run row27686Orientation.signs 43 0x52b6b265b573b273b75352b6b375b265b783b573b3a9a9b8b7a8ba81b781b1988793b193987391738173a9409740b39887a387939873527390735371a341a04140313270984097408493907375a1a471847143717031) = box27686_30_gram226_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b265b573b273b75352b6b375b265b783b573b3a9a9b8b7a8ba81b781b1988793b193987391738173a9409740b39887a387939873527390735371a341a04140313270984097408493907375a1a471847143717031 box27686_30_gram226_run0_eq (box27686_30_gram226_run32_eq)

def box27686_30_gram226 : Tree 12 := .close 43 0x52b6b265b573b273b75352b6b375b265b783b573b3a9a9b8b7a8ba81b781b1988793b193987391738173a9409740b39887a387939873527390735371a341a04140313270984097408493907375a1a471847143717031
private theorem box27686_30_gram226_checked : box27686_30_gram226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram225_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram226_run (by decide +kernel)

private def box27686_30_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram225_right.bind (run row27686Orientation.signs 20 0x97409140b398879398739073a0515031974087a35371a34140319840849375a1a471847143717031))).map Grid.toRows)
private def box27686_30_gram227_run0 : Option (Grid 12) := box27686_30_gram227_run0Rows.map Grid.ofRows
private theorem box27686_30_gram227_run0_eq : (box27686_30_gram225_right.bind (run row27686Orientation.signs 20 0x97409140b398879398739073a0515031974087a35371a34140319840849375a1a471847143717031)) = box27686_30_gram227_run0 := by decide +kernel

private theorem box27686_30_gram227_run : box27686_30_gram225_right.bind (run row27686Orientation.signs 20 0x97409140b398879398739073a0515031974087a35371a34140319840849375a1a471847143717031) = box27686_30_gram227_run0 :=
  box27686_30_gram227_run0_eq

private def box27686_30_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram227_run0 0 0 3 7 (-7520441791939) false).map Grid.toRows)
private def box27686_30_gram227_left : Option (Grid 12) := box27686_30_gram227_leftRows.map Grid.ofRows
private theorem box27686_30_gram227_left_eq : splitChild? row27686Orientation.signs box27686_30_gram227_run0 0 0 3 7 (-7520441791939) false = box27686_30_gram227_left := by decide +kernel

private def box27686_30_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram227_run0 0 0 3 7 (-7520441791939) true).map Grid.toRows)
private def box27686_30_gram227_right : Option (Grid 12) := box27686_30_gram227_rightRows.map Grid.ofRows
private theorem box27686_30_gram227_right_eq : splitChild? row27686Orientation.signs box27686_30_gram227_run0 0 0 3 7 (-7520441791939) true = box27686_30_gram227_right := by decide +kernel

private def box27686_30_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram227_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8b19887939873a2735273917381732173ba813270a9409740b19887a3b193987391738173a0739073a3717031))).map Grid.toRows)
private def box27686_30_gram228_run0 : Option (Grid 12) := box27686_30_gram228_run0Rows.map Grid.ofRows
private theorem box27686_30_gram228_run0_eq : (box27686_30_gram227_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8b19887939873a2735273917381732173ba813270a9409740b19887a3b193987391738173a0739073a3717031)) = box27686_30_gram228_run0 := by decide +kernel

private theorem box27686_30_gram228_run : box27686_30_gram227_left.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8b19887939873a2735273917381732173ba813270a9409740b19887a3b193987391738173a0739073a3717031) = box27686_30_gram228_run0 :=
  box27686_30_gram228_run0_eq

def box27686_30_gram228 : Tree 12 := .close 32 0xa152a25152b6b265b573b273b781b3a9a9b8b7a8b19887939873a2735273917381732173ba813270a9409740b19887a3b193987391738173a0739073a3717031
private theorem box27686_30_gram228_checked : box27686_30_gram228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram227_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram228_run (by decide +kernel)

private def box27686_30_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram227_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8b198879398739173ba81a9409740b198b1939873527391738173a051a3415031403132709740537143717031))).map Grid.toRows)
private def box27686_30_gram229_run0 : Option (Grid 12) := box27686_30_gram229_run0Rows.map Grid.ofRows
private theorem box27686_30_gram229_run0_eq : (box27686_30_gram227_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8b198879398739173ba81a9409740b198b1939873527391738173a051a3415031403132709740537143717031)) = box27686_30_gram229_run0 := by decide +kernel

private theorem box27686_30_gram229_run : box27686_30_gram227_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b781b3a9a9b8b7a8b198879398739173ba81a9409740b198b1939873527391738173a051a3415031403132709740537143717031) = box27686_30_gram229_run0 :=
  box27686_30_gram229_run0_eq

def box27686_30_gram229 : Tree 12 := .close 30 0x52b6b265b573b273b781b3a9a9b8b7a8b198879398739173ba81a9409740b198b1939873527391738173a051a3415031403132709740537143717031
private theorem box27686_30_gram229_checked : box27686_30_gram229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram227_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram229_run (by decide +kernel)

def box27686_30_gram227 : Tree 12 := .split 20 0x97409140b398879398739073a0515031974087a35371a34140319840849375a1a471847143717031 3 7 (-7520441791939) box27686_30_gram228 box27686_30_gram229
private theorem box27686_30_gram227_checked : box27686_30_gram227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram225_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram227_run box27686_30_gram227_left_eq box27686_30_gram227_right_eq box27686_30_gram228_checked box27686_30_gram229_checked

def box27686_30_gram225 : Tree 12 := .split 12 0x879384a798a38793a94098a387a3a341a041a940a471a051 1 7 (-129600781605794) box27686_30_gram226 box27686_30_gram227
private theorem box27686_30_gram225_checked : box27686_30_gram225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram224_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram225_run box27686_30_gram225_left_eq box27686_30_gram225_right_eq box27686_30_gram226_checked box27686_30_gram227_checked

private def box27686_30_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram224_right.bind (run row27686Orientation.signs 12 0x8793984080a384938471a04184a787a3807387a1a471a341))).map Grid.toRows)
private def box27686_30_gram230_run0 : Option (Grid 12) := box27686_30_gram230_run0Rows.map Grid.ofRows
private theorem box27686_30_gram230_run0_eq : (box27686_30_gram224_right.bind (run row27686Orientation.signs 12 0x8793984080a384938471a04184a787a3807387a1a471a341)) = box27686_30_gram230_run0 := by decide +kernel

private theorem box27686_30_gram230_run : box27686_30_gram224_right.bind (run row27686Orientation.signs 12 0x8793984080a384938471a04184a787a3807387a1a471a341) = box27686_30_gram230_run0 :=
  box27686_30_gram230_run0_eq

private def box27686_30_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram230_run0 0 0 1 7 (-129600781605794) false).map Grid.toRows)
private def box27686_30_gram230_left : Option (Grid 12) := box27686_30_gram230_leftRows.map Grid.ofRows
private theorem box27686_30_gram230_left_eq : splitChild? row27686Orientation.signs box27686_30_gram230_run0 0 0 1 7 (-129600781605794) false = box27686_30_gram230_left := by decide +kernel

private def box27686_30_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram230_run0 0 0 1 7 (-129600781605794) true).map Grid.toRows)
private def box27686_30_gram230_right : Option (Grid 12) := box27686_30_gram230_rightRows.map Grid.ofRows
private theorem box27686_30_gram230_right_eq : splitChild? row27686Orientation.signs box27686_30_gram230_run0 0 0 1 7 (-129600781605794) true = box27686_30_gram230_right := by decide +kernel

private def box27686_30_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram230_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b19391739073a05150319740b39898735273537140313270974087a3907375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram231_run0 : Option (Grid 12) := box27686_30_gram231_run0Rows.map Grid.ofRows
private theorem box27686_30_gram231_run0_eq : (box27686_30_gram230_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b19391739073a05150319740b39898735273537140313270974087a3907375a1a471a37143717031)) = box27686_30_gram231_run0 := by decide +kernel

private def box27686_30_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram231_run0.bind (run row27686Orientation.signs 3 0x52b6b265b573))).map Grid.toRows)
private def box27686_30_gram231_run32 : Option (Grid 12) := box27686_30_gram231_run32Rows.map Grid.ofRows
private theorem box27686_30_gram231_run32_eq : (box27686_30_gram231_run0.bind (run row27686Orientation.signs 3 0x52b6b265b573)) = box27686_30_gram231_run32 := by decide +kernel

private theorem box27686_30_gram231_run : box27686_30_gram230_left.bind (run row27686Orientation.signs 35 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b19391739073a05150319740b39898735273537140313270974087a3907375a1a471a37143717031) = box27686_30_gram231_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b19391739073a05150319740b39898735273537140313270974087a3907375a1a471a37143717031 box27686_30_gram231_run0_eq (box27686_30_gram231_run32_eq)

def box27686_30_gram231 : Tree 12 := .close 35 0x52b6b265b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b19391739073a05150319740b39898735273537140313270974087a3907375a1a471a37143717031
private theorem box27686_30_gram231_checked : box27686_30_gram231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram230_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram231_run (by decide +kernel)

private def box27686_30_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram230_right.bind (run row27686Orientation.signs 32 0x4173734143b9b475b375b7a3ba93b793b573b732b3a9b375b265b7a3b573ba32b732a940b3a952b6b375b265b5739073b732a94052b6b375b26597a390a3b783b5735273b78132a0b3a9a9b8b7a8b198a2738173ba81a940b1988793b19398739173817390739740b3988793987390735471a0515031974087a375a35371a3414031327075a1a47143717031))).map Grid.toRows)
private def box27686_30_gram232_run0 : Option (Grid 12) := box27686_30_gram232_run0Rows.map Grid.ofRows
private theorem box27686_30_gram232_run0_eq : (box27686_30_gram230_right.bind (run row27686Orientation.signs 32 0x4173734143b9b475b375b7a3ba93b793b573b732b3a9b375b265b7a3b573ba32b732a940b3a952b6b375b265b5739073b732a94052b6b375b26597a390a3b783b5735273b78132a0b3a9a9b8b7a8b198a2738173ba81a940b1988793b19398739173817390739740b3988793987390735471a0515031974087a375a35371a3414031327075a1a47143717031)) = box27686_30_gram232_run0 := by decide +kernel

private def box27686_30_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram232_run0.bind (run row27686Orientation.signs 32 0x4173734143b9b475b375b7a3ba93b793b573b732b3a9b375b265b7a3b573ba32b732a940b3a952b6b375b265b5739073b732a94052b6b375b26597a390a3b783b5735273b78132a0b3a9a9b8))).map Grid.toRows)
private def box27686_30_gram232_run32 : Option (Grid 12) := box27686_30_gram232_run32Rows.map Grid.ofRows
private theorem box27686_30_gram232_run32_eq : (box27686_30_gram232_run0.bind (run row27686Orientation.signs 32 0x4173734143b9b475b375b7a3ba93b793b573b732b3a9b375b265b7a3b573ba32b732a940b3a952b6b375b265b5739073b732a94052b6b375b26597a390a3b783b5735273b78132a0b3a9a9b8)) = box27686_30_gram232_run32 := by decide +kernel

private def box27686_30_gram232_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram232_run32.bind (run row27686Orientation.signs 6 0x4173734143b9b475b375b7a3))).map Grid.toRows)
private def box27686_30_gram232_run64 : Option (Grid 12) := box27686_30_gram232_run64Rows.map Grid.ofRows
private theorem box27686_30_gram232_run64_eq : (box27686_30_gram232_run32.bind (run row27686Orientation.signs 6 0x4173734143b9b475b375b7a3)) = box27686_30_gram232_run64 := by decide +kernel

private theorem box27686_30_gram232_run : box27686_30_gram230_right.bind (run row27686Orientation.signs 70 0x4173734143b9b475b375b7a3ba93b793b573b732b3a9b375b265b7a3b573ba32b732a940b3a952b6b375b265b5739073b732a94052b6b375b26597a390a3b783b5735273b78132a0b3a9a9b8b7a8b198a2738173ba81a940b1988793b19398739173817390739740b3988793987390735471a0515031974087a375a35371a3414031327075a1a47143717031) = box27686_30_gram232_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x4173734143b9b475b375b7a3ba93b793b573b732b3a9b375b265b7a3b573ba32b732a940b3a952b6b375b265b5739073b732a94052b6b375b26597a390a3b783b5735273b78132a0b3a9a9b8b7a8b198a2738173ba81a940b1988793b19398739173817390739740b3988793987390735471a0515031974087a375a35371a3414031327075a1a47143717031 box27686_30_gram232_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x4173734143b9b475b375b7a3ba93b793b573b732b3a9b375b265b7a3b573ba32b732a940b3a952b6b375b265b5739073b732a94052b6b375b26597a390a3b783b5735273b78132a0b3a9a9b8 box27686_30_gram232_run32_eq (box27686_30_gram232_run64_eq))

def box27686_30_gram232 : Tree 12 := .close 70 0x4173734143b9b475b375b7a3ba93b793b573b732b3a9b375b265b7a3b573ba32b732a940b3a952b6b375b265b5739073b732a94052b6b375b26597a390a3b783b5735273b78132a0b3a9a9b8b7a8b198a2738173ba81a940b1988793b19398739173817390739740b3988793987390735471a0515031974087a375a35371a3414031327075a1a47143717031
private theorem box27686_30_gram232_checked : box27686_30_gram232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram230_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram232_run (by decide +kernel)

def box27686_30_gram230 : Tree 12 := .split 12 0x8793984080a384938471a04184a787a3807387a1a471a341 1 7 (-129600781605794) box27686_30_gram231 box27686_30_gram232
private theorem box27686_30_gram230_checked : box27686_30_gram230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram224_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram230_run box27686_30_gram230_left_eq box27686_30_gram230_right_eq box27686_30_gram231_checked box27686_30_gram232_checked

def box27686_30_gram224 : Tree 12 := .split 8 0x907398709740807387a3907350737031 1 10 (153377337276481) box27686_30_gram225 box27686_30_gram230
private theorem box27686_30_gram224_checked : box27686_30_gram224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram216_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram224_run box27686_30_gram224_left_eq box27686_30_gram224_right_eq box27686_30_gram225_checked box27686_30_gram230_checked

def box27686_30_gram216 : Tree 12 := .split 8 0x97409741a34140319143a47143717031 3 7 (-13386241291612) box27686_30_gram217 box27686_30_gram224
private theorem box27686_30_gram216_checked : box27686_30_gram216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram204_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram216_run box27686_30_gram216_left_eq box27686_30_gram216_right_eq box27686_30_gram217_checked box27686_30_gram224_checked

def box27686_30_gram204 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139506307386800) box27686_30_gram205 box27686_30_gram216
theorem box27686_30_gram204_checked : box27686_30_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram172_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram204_run box27686_30_gram204_left_eq box27686_30_gram204_right_eq box27686_30_gram205_checked box27686_30_gram216_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
